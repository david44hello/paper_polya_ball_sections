-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.Axial

@[expose] public noncomputable section
open Drum Drum.Axial MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace FourierTransform

namespace Stacks.Reserve

variable {n : ℕ}

/-! A fixed space of supported test functions supplies a uniform reserve even
after imposing arbitrary linear orthogonality constraints. -/

/-- Compact support bounds the differentiated exponential factor uniformly
on each closed disk in the parameter. -/
private lemma entire_integral {a g : Euc n → ℂ} (ha : Continuous a)
    (hg : Continuous g) (hs : HasCompactSupport g) :
    Differentiable ℂ (fun z : ℂ => ∫ x, Complex.exp (z * a x) * g x) := by
  intro z₀
  let F (z : ℂ) (x : Euc n) := Complex.exp (z * a x) * g x
  let D (z : ℂ) (x : Euc n) := Complex.exp (z * a x) * a x * g x
  have hc (z) : Continuous (F z) := by unfold F; fun_prop
  have hd : Continuous (D z₀) := by unfold D; fun_prop
  have hi : Integrable (F z₀) :=
    (hc z₀).integrable_of_hasCompactSupport
      (hs.mul_left (f := fun x => Complex.exp (z₀ * a x)))
  have hprod : Continuous (fun q : ℂ × Euc n => Complex.exp (q.1 * a q.2) * a q.2) := by
    fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ 1).prod hs).exists_bound_of_continuousOn
    hprod.continuousOn
  have hb : ∀ᵐ x ∂volume, ∀ z ∈ Metric.closedBall z₀ 1, ‖D z x‖ ≤ C * ‖g x‖ := by
    refine ae_of_all _ fun x z hz => ?_
    by_cases hx : g x = 0
    · simp [D, hx]
    · unfold D
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hC (z, x) ⟨hz, subset_tsupport g (Function.mem_support.mpr hx)⟩) (norm_nonneg _)
  have hder (x : Euc n) (z : ℂ) : HasDerivAt (fun w => F w x) (D z x) z := by
    simpa only [one_mul] using (((hasDerivAt_id' z).mul_const (a x)).cexp.mul_const (g x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Metric.closedBall_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z => (hc z).aestronglyMeasurable) hi hd.aestronglyMeasurable
    hb ((hg.integrable_of_hasCompactSupport hs).norm.const_mul C)
    (ae_of_all _ fun x z _ => hder x z)).2.differentiableAt

/-- A continuous compactly supported function whose transform vanishes near
zero has zero transform everywhere. Continue from zero to each frequency. -/
private lemma fourier_unique {g : Euc n → ℂ} (hg : Continuous g) (hs : HasCompactSupport g)
    (hz : ∀ᶠ p in 𝓝 (0 : Euc n), 𝓕 g p = 0) (p : Euc n) : 𝓕 g p = 0 := by
  let a (x : Euc n) : ℂ := ((-2 * Real.pi * ⟪x, p⟫ : ℝ) : ℂ) * Complex.I
  let F (z : ℂ) := ∫ x, Complex.exp (z * a x) * g x
  have hd : Differentiable ℂ F := entire_integral (by unfold a; fun_prop) hg hs
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => F t) univ :=
    fun t _ => (hd.analyticAt (t : ℂ)).restrictScalars.comp (Complex.ofRealCLM.analyticAt t)
  have hline (t : ℝ) : F t = 𝓕 g (t • p) := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [a, real_inner_smul_right, Complex.ofReal_mul, smul_eq_mul]
    ring_nf
  have ht : Tendsto (fun t : ℝ => t • p) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using
      (show Continuous (fun t : ℝ => t • p) by fun_prop).tendsto 0
  have hzero : (fun t : ℝ => F t) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually hz] with t h
    exact (hline t).trans h
  have h := congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const hzero) 1
  simpa only [hline, one_smul] using h

/-- The low-frequency multiplier has trivial kernel on the supported tests. -/
private lemma half_inj {g : Euc n → ℝ} (hg : compactTest g)
    (h : (half n).op (inj g hg) = 0) : inj g hg = 0 := by
  let G := fun x => (g x : ℂ)
  have hc : Continuous G := Complex.ofRealCLM.continuous.comp hg.1.continuous
  have hs : HasCompactSupport G := hg.2.1.comp_left (g := Complex.ofRealCLM) (map_zero _)
  have hft : Continuous (𝓕 G) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (Euc n)) Real.continuous_fourierChar
      continuous_inner (inj_integrable hg)
  have hl : Continuous (low (d := n)) := by unfold low hemi rad; fun_prop
  have he : (fun p => (low p : ℂ) * 𝓕 G p) =ᵐ[volume] fun _ => 0 := by
    have hm := (half n).formula (inj g hg)
    rw [h, map_zero] at hm
    filter_upwards [hm, inj_fourier hg, Lp.coeFn_zero ℂ 2 (volume : Measure (Euc n))]
      with p hp hf h0
    rw [h0, hf] at hp
    exact hp.symm
  have heq := Measure.eq_of_ae_eq he ((Complex.continuous_ofReal.comp hl).mul hft)
    continuous_const
  have hz : ∀ᶠ p in 𝓝 (0 : Euc n), 𝓕 G p = 0 := by
    have hn : low (0 : Euc n) ≠ 0 := by simp [low, hemi, rad]
    filter_upwards [hl.continuousAt.eventually_ne hn] with p hp
    exact (mul_eq_zero.mp (congrFun heq p)).resolve_left (Complex.ofReal_ne_zero.mpr hp)
  apply hat_ext
  rw [map_zero]
  filter_upwards [inj_fourier hg, Lp.coeFn_zero ℂ 2 (volume : Measure (Euc n))]
    with p hp h0
  exact hp.trans ((fourier_unique hc hs hz p).trans h0.symm)

/-- Lift the trial space into real L². Continuity makes the lift injective. -/
private lemma trial_space (hn : 1 ≤ n) {B : Set (Euc n)} (ho : IsOpen B)
    (hB : B.Nonempty) (k : ℕ) :
    ∃ W : Submodule ℝ (RealSpace n), Module.finrank ℝ W = k + 1 ∧
      ∀ u ∈ W, ∃ (g : Euc n → ℝ) (hg : g ∈ testFunctions B),
        u = inj g (compact_of_mem hg) := by
  obtain ⟨_, V, hV, hdim, _⟩ := eigSet_nonempty hn ho hB k
  obtain ⟨L, hL⟩ := test_lift n
  let T := L.comp V.subtype
  have ht (v : V) : T v = inj v.val (compact_of_mem (hV v.property)) :=
    hL v.val (compact_of_mem (hV v.property))
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
    have hg := hV v.property
    have he := inj_coe (compact_of_mem hg)
    rw [← ht v, hv] at he
    apply Subtype.ext
    refine Measure.eq_of_ae_eq (μ := volume) ?_ hg.1.continuous continuous_const
    filter_upwards [he, Lp.coeFn_zero ℂ 2 (volume : Measure (Euc n))] with x hx h0
    exact Complex.ofReal_eq_zero.mp (hx.symm.trans h0)
  refine ⟨T.range, (LinearMap.finrank_range_of_inj hi).trans hdim, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact ⟨v.val, hV v.property, ht v⟩

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- There is a unit vector in the common kernel of fewer than dim W constraints. -/
private lemma orthogonal_unit (W : Submodule ℝ H)
    [FiniteDimensional ℝ W] {m : ℕ} (hm : m < Module.finrank ℝ W)
    (f : Fin m → H) :
    ∃ u : W, ‖u‖ = 1 ∧ ∀ j, ⟪f j, u.val⟫ = 0 := by
  let T : W →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.pi fun j => (innerSL ℝ (f j)).toLinearMap.comp W.subtype
  have hk : T.ker ≠ ⊥ := by
    intro he
    have hi : Function.Injective T := LinearMap.ker_eq_bot.mp he
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    exact hm.not_ge (by simpa using hle)
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm (𝕜 := ℝ) hne, fun j => ?_⟩
  have he : T (‖v‖⁻¹ • v) = 0 := T.ker.smul_mem _ hv
  exact congrFun he j

/-- On the unit sphere in W the squared norm has a positive minimum.
Only after fixing that bound do we impose the constraints. -/
private lemma uniform_unit (W : Submodule ℝ H) {k : ℕ} (hdim : Module.finrank ℝ W = k + 1)
    (A : H →ₗ[ℝ] H) (hinj : ∀ u ∈ W, A u = 0 → u = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, m ≤ k → ∀ f : Fin m → H,
      ∃ u ∈ W, ‖u‖ = 1 ∧ (∀ j, ⟪f j,u⟫ = 0) ∧ δ ≤ ‖A u‖^2 := by
  have : FiniteDimensional ℝ W :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  have hc : Continuous (fun u : W => ‖A u.val‖ ^ 2) :=
    (A.comp W.subtype).continuous_of_finiteDimensional.norm.pow 2
  have hp (u : W) (hu : u ∈ Metric.sphere (0 : W) 1) : 0 < ‖A u.val‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.mpr ?_) 2
    intro he
    have hu' : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    simp [hinj u.val u.property he] at hu'
  obtain ⟨δ, hδ, hbound⟩ := (isCompact_sphere (0 : W) 1).exists_forall_le' hc.continuousOn hp
  refine ⟨δ, hδ, fun m hm f => ?_⟩
  obtain ⟨u, hu, horth⟩ := orthogonal_unit W (by omega : m < Module.finrank ℝ W) f
  exact ⟨u.val, u.property, hu, horth, hbound u (mem_sphere_zero_iff_norm.mpr hu)⟩

end

/-- Reserve a fixed amount of low-frequency mass inside B, uniformly over
all families of at most k orthogonality constraints. -/
theorem spare {n : ℕ} (hn : 1 ≤ n) {B : Set (Euc n)} (ho : IsOpen B) (hB : B.Nonempty) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, m ≤ k → ∀ f : Fin m → RealSpace n,
      ∃ u : RealSpace n, ‖u‖ = 1 ∧ (∀ j, ⟪f j,u⟫ = 0) ∧ δ ≤ ‖(half n).op u‖^2 ∧
        ∀ S : Set (Euc n), ∀ hs : IsOpen S, B ⊆ S → (sectionMask S hs.measurableSet).M u = u := by
  obtain ⟨W, hdim, htest⟩ := trial_space hn ho hB k
  have hi : ∀ u ∈ W, (half n).op u = 0 → u = 0 := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := htest u hu
    exact half_inj (compact_of_mem hg)
  obtain ⟨δ, hδ, hbound⟩ := uniform_unit W hdim (half n).op hi
  refine ⟨δ, hδ, fun m hm f => ?_⟩
  obtain ⟨u, hu, hnorm, horth, hlow⟩ := hbound m hm f
  refine ⟨u, hnorm, horth, hlow, ?_⟩
  intro S hs hsub
  obtain ⟨g, hg, heq⟩ := htest u hu
  rw [heq]
  exact mask_on_test hs ⟨hg.1, hg.2.1, hg.2.2.trans hsub⟩ (compact_of_mem hg)

end Stacks.Reserve
