-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PatchTrace

@[expose] public noncomputable section

open Real Drum MeasureTheory Set Filter Topology
open Drum.Projection Drum.UpperTrial
open scoped ContDiff RealInnerProductSpace

namespace Stacks.Patch.Spectrum

variable {d : ℕ} {D : Set (Euc d)} {k r : ℝ}

private theorem resize_set (D : Set (Euc d)) (a : Euc d) (r : ℝ) :
    {u | a + r • u ∈ D} = dilateSet r⁻¹ (translateSet D (-a)) := by
  ext u
  simp [dilateSet, translateSet, add_comm]

private theorem resize_domain (h : IsFiniteVolOpen D) (a : Euc d) (hr : 0 < r) :
    IsFiniteVolOpen {u | a + r • u ∈ D} := by
  rw [resize_set]
  apply dilate_open _ (inv_pos.mpr hr)
  have hv : 0 < vol (translateSet D (-a)) := by rw [vol_translateSet]; exact h.vol_pos
  exact ⟨h.1.preimage (continuous_id.sub continuous_const), ENNReal.toReal_pos_iff.mp hv⟩

private theorem resize_eig (D : Set (Euc d)) (a : Euc d) (hr : 0 < r) (j : ℕ) :
    dirichletEig0 {u | a + r • u ∈ D} j = r ^ 2 * dirichletEig0 D j := by
  rw [resize_set, dirichletEig0_dilateSet (inv_pos.mpr hr), dirichletEig0_translateSet,
    zpow_neg, zpow_two, ← sq, inv_pow, inv_inv]

/-- The amplitude cancels the Jacobian in the real inner product. -/
private def pull (a : Euc d) (r : ℝ) (f : Euc d → ℝ) (u : Euc d) :=
  √(r ^ d) * f (a + r • u)

theorem resize_integral (a : Euc d) (hr : 0 < r) (f : Euc d → ℝ) :
    r ^ d * (∫ u, f (a + r • u)) = ∫ x, f x := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Euc d))
    (fun y => f (a + y)) (inv_pos.mpr hr).le
  rw [inv_inv, finrank_euclideanSpace_fin, smul_eq_mul, inv_pow,
    integral_add_left_eq_self] at h
  rw [h, mul_inv_cancel_left₀ (pow_pos hr d).ne']

private theorem pull_inner (a : Euc d) (hr : 0 < r) (f g : Euc d → ℝ) :
    l2Inner (pull a r f) (pull a r g) = l2Inner f g := by
  unfold l2Inner
  rw [← resize_integral a hr (fun x => f x * g x), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only [pull]
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (pow_pos hr d).le]

private theorem pull_mass (a : Euc d) (hr : 0 < r) (f : Euc d → ℝ) :
    Drum.mass (pull a r f) = Drum.mass f := by
  simpa only [Drum.mass, l2Inner, sq] using pull_inner a hr f f

private theorem precomp_mem (a : Euc d) (hr : 0 < r) (v : testFunctions D) :
    (fun u => v.val (a + r • u)) ∈ testFunctions {u | a + r • u ∈ D} := by
  let e : Euc d ≃ₜ Euc d :=
    { toFun := fun u => a + r • u
      invFun := fun x => r⁻¹ • (x - a)
      left_inv := fun u => by simp only [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
      right_inv := fun x => by simp only [smul_inv_smul₀ hr.ne']; abel
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : ContDiff ℝ ∞ (fun u : Euc d => a + r • u) := by fun_prop
  exact ⟨v.property.1.comp he, v.property.2.1.comp_homeomorph e, fun _ hu =>
    v.property.2.2 (tsupport_comp_subset_preimage v.val he.continuous hu)⟩

private def pullTest (a : Euc d) (hr : 0 < r) (v : testFunctions D) :
    testFunctions {u | a + r • u ∈ D} :=
  ⟨pull a r v.val, (testFunctions _).smul_mem (√(r ^ d)) (precomp_mem a hr v)⟩

private theorem pull_energy (a : Euc d) (hr : 0 < r) (v : testFunctions D) :
    energy (pull a r v.val) = r ^ 2 * energy v.val := by
  have hg (u : Euc d) :
      gradSq (fun w => v.val (a + r • w)) u = r ^ 2 * gradSq v.val (a + r • u) := by
    unfold gradSq pd
    rw [Finset.mul_sum, fderiv_comp_smul (f := fun y => v.val (a + y)) r, fderiv_comp_add_left]
    exact Finset.sum_congr rfl fun i _ => mul_pow r (pd i v.val (a + r • u)) 2
  change energy (√(r ^ d) • (fun u => v.val (a + r • u))) = _
  rw [energy_mul (precomp_mem a hr v), Real.sq_sqrt (pow_pos hr d).le]
  unfold energy
  simp_rw [hg]
  rw [integral_const_mul, mul_left_comm, resize_integral a hr (gradSq v.val)]

/-- Apply this to the approximants for the norm formula, and to their
pairwise differences for completeness in the weighted Fourier space. -/
private theorem pull_limit (a : Euc d) (hr : 0 < r)
    {ι : Type} {l : Filter ι} {v : ι → testFunctions D} {z : H d}
    (hv : Tendsto (fun n => liftCore D (v n)) l (𝓝 z)) :
    Tendsto (fun n => ‖liftCore _ (pullTest a hr (v n))‖ ^ 2) l
      (𝓝 (‖low z‖ ^ 2 + r ^ 2 * (‖z‖ ^ 2 - ‖low z‖ ^ 2))) := by
  have hl : Tendsto (fun n => low (liftCore D (v n))) l (𝓝 (low z)) :=
    (lowCont.tendsto _).comp hv
  have hm := hl.norm.pow 2
  refine (hm.add (((hv.norm.pow 2).sub hm).const_mul (r ^ 2))).congr'
    (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [liftMass, liftNorm, add_sub_cancel_left, liftNorm]
  change _ = Drum.mass (pull a r (v n).val) + energy (pull a r (v n).val)
  rw [pull_mass a hr, pull_energy a hr]

private theorem pull_cauchy (a : Euc d) (hr : 0 < r) {v : ℕ → testFunctions D} {z : H d}
    (hv : Tendsto (fun n => liftCore D (v n)) atTop (𝓝 z)) :
    CauchySeq (fun n => liftCore _ (pullTest a hr (v n))) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have h₁ := hv.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have h₂ := hv.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have hsub : Tendsto (fun p : ℕ × ℕ => liftCore D (v p.1 - v p.2))
      (atTop ×ˢ atTop) (𝓝 (z - z)) := by
    simpa only [map_sub, Function.comp_apply] using h₁.sub h₂
  have h := (pull_limit a hr hsub).sqrt
  have hl : low (0 : H d) = 0 := (lowL d).map_zero
  rw [sub_self, hl, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero,
    add_zero, Real.sqrt_zero] at h
  refine h.congr' (Eventually.of_forall fun p => ?_)
  have he : pullTest a hr (v p.1 - v p.2) = pullTest a hr (v p.1) - pullTest a hr (v p.2) := by
    exact Subtype.ext (funext fun _ => mul_sub _ _ _)
  dsimp only
  rw [Real.sqrt_sq (norm_nonneg _), he, map_sub, dist_eq_norm]

private theorem pull_ae (a : Euc d) (hr : 0 < r) {P : Euc d → Prop}
    (h : ∀ᵐ x, P x) : ∀ᵐ u, P (a + r • u) := by
  rw [ae_iff] at h ⊢
  simp_rw [add_comm a]
  change volume ((fun u : Euc d => r • u) ⁻¹' ((fun x => x + a) ⁻¹' {x | ¬ P x})) = 0
  rw [Measure.addHaar_preimage_smul volume hr.ne', measure_preimage_add_right, h, mul_zero]

private theorem physical_subseq {v : ℕ → testFunctions D} {F : RealSpace d}
    (h : Tendsto (fun n => physical (v n)) atTop (𝓝 F)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ᵐ x, Tendsto (fun n => (v (p n)).val x) atTop (𝓝 (F x)) := by
  obtain ⟨p, hp, he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine ⟨p, hp, ?_⟩
  filter_upwards [he, ae_all_iff.mpr (fun n => physicalAE (v (p n)))] with x hx hx'
  exact hx.congr' (Eventually.of_forall hx')

/-- A common subsequence identifies the physical limit with the prescribed
pullback. This leaves us free to keep its specified values even on a null set. -/
private theorem pull_rep (a : Euc d) (hr : 0 < r) {z : H d} {f : Euc d → ℝ}
    (h : Represents D z f) :
    ∃ y : H d, Represents {u | a + r • u ∈ D} y (pull a r f) ∧
      ‖y‖ ^ 2 = ‖low z‖ ^ 2 + r ^ 2 * (‖z‖ ^ 2 - ‖low z‖ ^ 2) := by
  obtain ⟨v, F, he, hv, hF⟩ := h
  let w := fun n => pullTest a hr (v n)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (pull_cauchy a hr hv)
  have hc : CauchySeq (fun n => physical (w n)) := by
    rw [Metric.cauchySeq_iff]
    simpa only [physicalDist, Function.comp_apply, w] using
      Metric.cauchySeq_iff.mp (((lowCont.tendsto _).comp hy).cauchySeq)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, ⟨w, G, ?_, hy, hG⟩, tendsto_nhds_unique (hy.norm.pow 2) (pull_limit a hr hv)⟩
  obtain ⟨p, hp, h₁⟩ := physical_subseq hF
  obtain ⟨q, hq, h₂⟩ := physical_subseq (v := fun n => w (p n)) (hG.comp hp.tendsto_atTop)
  filter_upwards [h₂, pull_ae a hr h₁, pull_ae a hr he] with u hu hx hf
  change G u = √(r ^ d) * f (a + r • u)
  rw [← hf]
  exact tendsto_nhds_unique hu ((hx.comp hq.tendsto_atTop).const_mul (√(r ^ d)))

/-- Scale all modes at once, retaining the formula pointwise for
every index so that spectral tests can be transported as well. -/
theorem resize_full (S : Stacks.Patch.Spectrum D k) (a : Euc d) (hr : 0 < r) :
    ∃ T : Stacks.Patch.Spectrum {u | a + r • u ∈ D} (k*r),
      (∀ j, dirichletEig0 {u | a + r • u ∈ D} j = r ^ 2 * dirichletEig0 D j) ∧
      ∀ j u, T.φ j u = √(r ^ d) * S.φ j (a + r • u) := by
  choose b hb hn using fun j => pull_rep a hr (S.basis.rep j)
  have hm : RealModes {u | a + r • u ∈ D} b (fun j => pull a r (S.φ j)) := by
    refine ⟨⟨fun j => (hb j).mem, ?_, ?_, ?_⟩, hb, ?_⟩
    · intro j
      rw [← (hb j).mass_eq, pull_mass a hr, (S.basis.rep j).mass_eq, S.basis.unit]
    · intro j
      rw [hn, S.basis.unit, resize_eig D a hr]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by linarith only [S.basis.bound j]) (sq_nonneg _))
    · intro i j hij
      rw [← (hb i).inner (hb j), pull_inner a hr, (S.basis.rep i).inner (S.basis.rep j)]
      exact S.basis.orth i j hij
    · intro j u hu
      change √(r ^ d) * S.φ j (a + r • u) = 0
      rw [S.basis.off j _ hu, mul_zero]
  let T : Stacks.Patch.Spectrum {u | a + r • u ∈ D} (k*r) :=
    ⟨S.dim, resize_domain S.domain a hr, b, fun j => pull a r (S.φ j), hm⟩
  exact ⟨T,resize_eig D a hr,fun _ _ => rfl⟩

/-- Rescale the entire real Dirichlet family. Both eigenvalues and the
squared cutoff scale by the same positive factor, including at equality. -/
theorem resize {d : ℕ} {D : Set (Euc d)} {k r : ℝ} (S : Stacks.Patch.Spectrum D k)
    (a : Euc d) (hr : 0 < r) :
    ∃ T : Stacks.Patch.Spectrum {u | a + r • u ∈ D} (k*r), ∀ u, T.ρ u = r^d * S.ρ (a + r • u) := by
  obtain ⟨T,he,hφ⟩ := S.resize_full a hr
  have ha : T.active = S.active := by
    ext j
    rw [T.mem_active, S.mem_active, he, mul_pow, mul_comm (k ^ 2),
      mul_le_mul_iff_right₀ (sq_pos_of_pos hr)]
  refine ⟨T, fun u => ?_⟩
  rw [ρ, ρ, ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hφ,mul_pow, Real.sq_sqrt (pow_pos hr d).le]

end Stacks.Patch.Spectrum
