-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.WeakWave
public import Drum.Analysis

@[expose] public noncomputable section

/-!
The residual is the part of the test supported in a shrinking slab about the plane.
Subtracting it makes the test locally zero along the boundary, so we can restrict to
the domain and apply `weak`. The residual tends to zero in mass and energy, which
controls its Laplacian pairing by `weak_bound`.
-/

open Drum MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Stacks.FreeWave

variable {d : ℕ} {U : Set (Euc d)} {k : ℝ}

namespace Wall

variable {f g : Euc d → ℝ}

private theorem pd_mem (hf : f ∈ testFunctions univ) (i : Fin d) :
    pd i f ∈ testFunctions univ :=
  ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hf.2.1.fderiv_apply ℝ _, subset_univ _⟩

private theorem lap_mem (hf : f ∈ testFunctions univ) : lap f ∈ testFunctions univ := by
  rw [show lap f = ∑ i, pd i (pd i f) by ext x; simp [lap]]
  exact (testFunctions univ).sum_mem fun i _ => pd_mem (pd_mem hf i) i

private theorem pd_sub (hf : f ∈ testFunctions univ) (hg : g ∈ testFunctions univ)
    (i : Fin d) : pd i (f - g) = pd i f - pd i g := by
  funext x
  unfold pd
  rw [fderiv_sub (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x)]
  rfl

private theorem lap_sub (hf : f ∈ testFunctions univ) (hg : g ∈ testFunctions univ)
    (x : Euc d) : lap (f - g) x = lap f x - lap g x := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_sub hf hg, pd_sub (pd_mem hf i) (pd_mem hg i)]
  rfl

private theorem lap_local {x : Euc d} (h : f =ᶠ[𝓝 x] g) : lap f x = lap g x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h' : pd i f =ᶠ[𝓝 x] pd i g := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L : Euc d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hy
  change fderiv ℝ (pd i f) x (EuclideanSpace.single i 1) = _
  rw [h'.fderiv_eq]
  rfl

/-- A global test that vanishes locally at each boundary point can be restricted to U. -/
private theorem weak_away (S : Patch.Spectrum U k) (j : ℕ) (hf : f ∈ testFunctions univ)
    (ha : ∀ x ∈ frontier U, f =ᶠ[𝓝 x] 0) :
    (∫ x, S.φ j x * lap f x) = -dirichletEig0 U j * (∫ x, S.φ j x * f x) := by
  have hin (x) (hx : x ∈ U) : U.indicator f =ᶠ[𝓝 x] f := by
    filter_upwards [S.domain.1.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hout (x) (hx : x ∉ U) : U.indicator f =ᶠ[𝓝 x] 0 := by
    by_cases h : x ∈ closure U
    · filter_upwards [ha x ⟨h, fun hi => hx (interior_subset hi)⟩] with y hy
      by_cases h' : y ∈ U
      · exact (indicator_of_mem h' _).trans hy
      · exact indicator_of_notMem h' _
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact indicator_of_notMem (fun h' => hy (subset_closure h')) _
  have hi : U.indicator f ∈ testFunctions U := by
    refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_), ?_, fun x hx => by
      by_contra hn
      exact notMem_tsupport_iff_eventuallyEq.mpr (hout x hn) hx⟩
    · by_cases hx : x ∈ U
      · exact hf.1.contDiffAt.congr_of_eventuallyEq (hin x hx)
      · exact contDiffAt_const.congr_of_eventuallyEq (hout x hx)
    · refine IsCompact.of_isClosed_subset hf.2.1 (isClosed_tsupport _) ?_
      apply closure_mono
      rw [support_indicator]
      exact inter_subset_right
  have hl : (fun x => S.φ j x * lap (U.indicator f) x) = fun x => S.φ j x * lap f x := by
    funext x
    by_cases hx : x ∈ U
    · rw [lap_local (hin x hx)]
    · simp [S.basis.off j x hx]
  have hr : (fun x => S.φ j x * U.indicator f x) = fun x => S.φ j x * f x := by
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
    · simp [S.basis.off j x hx]
  simpa only [hl, hr] using weak S j hi

variable {e : Euc d} {b : ℝ}

private def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

private def coord (e : Euc d) (b : ℝ) (n : ℕ) (x : Euc d) : ℝ :=
  n * (⟪e, x⟫ - b)

private def residual (e : Euc d) (b : ℝ) (f : Euc d → ℝ) (n : ℕ) :=
  (bump ∘ coord e b n) * f

private theorem coord_smooth (e : Euc d) (b : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (coord e b n) :=
  contDiff_const.mul ((innerSL ℝ e).contDiff.sub contDiff_const)

private theorem residual_mem (hf : f ∈ testFunctions univ) (e : Euc d) (b : ℝ) (n : ℕ) :
    residual e b f n ∈ testFunctions univ :=
  ⟨(bump.contDiff.comp (coord_smooth e b n)).mul hf.1, hf.2.1.mul_left, subset_univ _⟩

private theorem away (hw : ∀ x ∈ frontier U, x ∈ tsupport f → ⟪e,x⟫ = b)
    (n : ℕ) (x : Euc d) (hx : x ∈ frontier U) :
    f - residual e b f n =ᶠ[𝓝 x] 0 := by
  by_cases h : x ∈ tsupport f
  · have hball : coord e b n x ∈ Metric.ball 0 bump.rIn := by
      rw [coord, hw x hx h, sub_self, mul_zero]
      exact Metric.mem_ball_self bump.rIn_pos
    filter_upwards [(bump.eventuallyEq_one_of_mem_ball hball).comp_tendsto
      (coord_smooth e b n).continuous.continuousAt] with y hy
    change bump (coord e b n y) = 1 at hy
    simp [residual, hy]
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [residual, hy]

private theorem off_slab {n : ℕ} {x : Euc d} (hx : 2 < |coord e b n x|) :
    residual e b f n =ᶠ[𝓝 x] 0 := by
  filter_upwards [((coord_smooth e b n).continuous.abs.continuousAt).eventually
    (lt_mem_nhds hx)] with y hy
  have h : bump (coord e b n y) = 0 := bump.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]
    exact le_of_lt hy)
  simp [residual, h]

/-- A unit normal defines a proper affine subspace, hence a null set. -/
private theorem plane_ae (he : ‖e‖ = 1) (b : ℝ) : ∀ᵐ x, ⟪e,x⟫ ≠ b := by
  let P : AffineSubspace ℝ (Euc d) := ⟨{x | ⟪e,x⟫ = b}, by
    intro c x y z hx hy hz
    change ⟪e, c • (x - y) + z⟫ = b
    change ⟪e,x⟫ = b at hx
    change ⟪e,y⟫ = b at hy
    change ⟪e,z⟫ = b at hz
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, hx, hy, hz]
    ring⟩
  have hp : P ≠ ⊤ := by
    intro h
    have hmem : (b + 1) • e ∈ P := by rw [h]; exact AffineSubspace.mem_top ℝ _ _
    change ⟪e, (b + 1) • e⟫ = b at hmem
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he] at hmem
    linarith
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact Measure.addHaar_affineSubspace (volume : Measure (Euc d)) P hp

private theorem residual_ae (he : ‖e‖ = 1) (b : ℝ) (f : Euc d → ℝ) :
    ∀ᵐ x, ∀ᶠ n in atTop, x ∉ tsupport (residual e b f n) := by
  filter_upwards [plane_ae he b] with x hx
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * |⟪e,x⟫ - b|) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr (sub_ne_zero.mpr hx))
  filter_upwards [ht.eventually (eventually_gt_atTop 2)] with n hn
  apply notMem_tsupport_iff_eventuallyEq.mpr
  apply off_slab
  simpa only [coord, abs_mul, Nat.abs_cast] using hn

/-- Projection onto the plane converts the derivative bound into a bound by distance. -/
private theorem linear_decay (hf : f ∈ testFunctions univ) (he : ‖e‖ = 1)
    (hz : ∀ x, ⟪e,x⟫ = b → f x = 0) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    (x : Euc d) : |f x| ≤ L * |⟪e,x⟫ - b| := by
  let y := x - (⟪e,x⟫ - b) • e
  have hy : ⟪e,y⟫ = b := by
    unfold y
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => hf.1.differentiable (by simp) z) (fun z _ => hL z) (mem_univ y) (mem_univ x)
  rw [hz y hy, sub_zero, Real.norm_eq_abs, show x - y = (⟪e,x⟫ - b) • e from
    sub_sub_cancel _ _, norm_smul, he, mul_one, Real.norm_eq_abs] at h
  exact h

private theorem pd_residual (hf : f ∈ testFunctions univ) (e : Euc d) (b : ℝ)
    (n : ℕ) (x : Euc d) (i : Fin d) :
    pd i (residual e b f n) x =
      bump (coord e b n x) * pd i f x +
        f x * (deriv bump (coord e b n x) * (n * ⟪e, EuclideanSpace.single i 1⟫)) := by
  have hd : HasFDerivAt (coord e b n) ((n : ℝ) • innerSL ℝ e) x :=
    ((innerSL ℝ e).hasFDerivAt.sub_const b).const_mul (n : ℝ)
  have h := (bump.contDiff (n := ⊤)).differentiable (by simp) (coord e b n x)
  have hb := h.hasDerivAt.comp_hasFDerivAt x hd
  unfold residual pd
  rw [fderiv_mul hb.differentiableAt (hf.1.differentiable (by simp) x), hb.fderiv]
  rfl

/-- The factor n in the derivative of the bump is cancelled by the linear decay of f. -/
private theorem uniform_pd (hf : f ∈ testFunctions univ) (he : ‖e‖ = 1)
    (hz : ∀ x, ⟪e,x⟫ = b → f x = 0) :
    ∃ C : ℝ, ∀ n x i, |pd i (residual e b f n) x| ≤ C := by
  obtain ⟨L, hL⟩ := (hf.2.1.fderiv ℝ).exists_bound_of_continuous
    (hf.1.continuous_fderiv (by simp))
  obtain ⟨M, hM⟩ := bump.hasCompactSupport.deriv.exists_bound_of_continuous
    ((bump.contDiff (n := ⊤)).continuous_deriv (by simp))
  have hL0 := (norm_nonneg _).trans (hL 0)
  have hM0 := (norm_nonneg _).trans (hM 0)
  refine ⟨L + L * 2 * M, fun n x i => ?_⟩
  by_cases hs : 2 < |coord e b n x|
  · have ho : x ∉ tsupport (residual e b f n) :=
      notMem_tsupport_iff_eventuallyEq.mpr (off_slab hs)
    unfold pd
    rw [fderiv_of_notMem_tsupport ℝ ho]
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity
  have hi : ‖(EuclideanSpace.single i 1 : Euc d)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hp : |pd i f x| ≤ L := by
    have h := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i 1)
    rw [hi, mul_one, Real.norm_eq_abs] at h
    exact h.trans (hL x)
  have hu : |⟪e, EuclideanSpace.single i 1⟫| ≤ 1 := by
    simpa only [he, hi, mul_one] using abs_real_inner_le_norm e (EuclideanSpace.single i 1)
  have hx : |f x| * (n : ℝ) ≤ L * 2 := by
    calc
      _ ≤ L * |⟪e,x⟫ - b| * n :=
        mul_le_mul_of_nonneg_right (linear_decay hf he hz hL x) (by positivity)
      _ = L * |coord e b n x| := by rw [coord, abs_mul, Nat.abs_cast]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hs) hL0
  rw [pd_residual hf]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg bump.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) bump.le_one).trans hp
  · have hm : |deriv bump (coord e b n x)| ≤ M := hM _
    simp only [abs_mul, Nat.abs_cast]
    calc
      _ = |f x| * (n : ℝ) * |deriv bump (coord e b n x)| *
          |⟪e, EuclideanSpace.single i 1⟫| := by ring
      _ ≤ L * 2 * M * 1 := by gcongr
      _ = _ := mul_one _

/-- Uniform bounds on a fixed compact set suffice for each squared term. -/
private theorem mass_limit {K : Set (Euc d)} (hK : IsCompact K) {u : ℕ → Euc d → ℝ}
    (hc : ∀ n, Continuous (u n)) (hs : ∀ n, tsupport (u n) ⊆ K)
    (ha : ∀ᵐ x, ∀ᶠ n in atTop, x ∉ tsupport (u n))
    {C : ℝ} (hC : ∀ n x, |u n x| ≤ C) :
    Tendsto (fun n => mass (u n)) atTop (𝓝 0) := by
  have hi : Integrable (K.indicator (fun _ => C^2)) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun n x => u n x ^ 2) (f := fun _ => (0 : ℝ)) _
    (fun n => ((hc n).pow 2).aestronglyMeasurable) hi
    (fun n => Eventually.of_forall fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr ((hC n x).trans (le_abs_self _))
      · have hz : u n x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs n h))
        simp [hx, hz])
    (by
      filter_upwards [ha] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      simp [image_eq_zero_of_notMem_tsupport hn])
  simpa only [integral_zero, mass] using ht

private theorem residual_mass (hf : f ∈ testFunctions univ) (he : ‖e‖ = 1) (b : ℝ) :
    Tendsto (fun n => mass (residual e b f n)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf.2.1.exists_bound_of_continuous hf.1.continuous
  refine mass_limit hf.2.1 (fun n => (residual_mem hf e b n).1.continuous)
    (fun _ => tsupport_mul_subset_right) (residual_ae he b f) (C := C) ?_
  intro n x
  rw [residual, Pi.mul_apply, Function.comp_apply, abs_mul, abs_of_nonneg bump.nonneg]
  exact (mul_le_of_le_one_left (abs_nonneg _) bump.le_one).trans (hC x)

private theorem residual_energy (hf : f ∈ testFunctions univ) (he : ‖e‖ = 1)
    (hz : ∀ x, ⟪e,x⟫ = b → f x = 0) :
    Tendsto (fun n => energy (residual e b f n)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := uniform_pd hf he hz
  have hp (n : ℕ) (i : Fin d) := pd_mem (residual_mem hf e b n) i
  have hs (n : ℕ) (i : Fin d) :
      tsupport (pd i (residual e b f n)) ⊆ tsupport (residual e b f n) :=
    tsupport_fderiv_apply_subset ℝ _
  have ht (i : Fin d) : Tendsto (fun n => mass (pd i (residual e b f n))) atTop (𝓝 0) := by
    refine mass_limit hf.2.1 (fun n => (hp n i).1.continuous)
      (fun n => (hs n i).trans tsupport_mul_subset_right) ?_ (fun n x => hC n x i)
    filter_upwards [residual_ae he b f] with x hx
    filter_upwards [hx] with n hn
    exact fun h => hn (hs n i h)
  have hsum := tendsto_finsetSum Finset.univ fun i _ => ht i
  simp only [Finset.sum_const_zero] at hsum
  apply hsum.congr'
  refine Eventually.of_forall fun n => ?_
  unfold energy gradSq mass
  exact (integral_finsetSum _ fun i _ =>
    ((hp n i).1.continuous.memLp_of_hasCompactSupport (hp n i).2.1 (p := 2)
      (μ := volume)).integrable_sq).symm

variable (S : Patch.Spectrum U k) (j : ℕ)

private theorem pair_integrable (hf : f ∈ testFunctions univ) :
    Integrable (fun x => S.φ j x * f x) :=
  (S.basis.rep j).lp.integrable_mul
    (hf.1.continuous.memLp_of_hasCompactSupport hf.2.1 (p := 2))

private theorem pair_limit (hf : f ∈ testFunctions univ) (he : ‖e‖ = 1) (b : ℝ) :
    Tendsto (fun n => ∫ x, S.φ j x * residual e b f n x) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun n x => S.φ j x * residual e b f n x) (f := fun _ => (0 : ℝ)) _
    (fun n => (pair_integrable S j (residual_mem hf e b n)).aestronglyMeasurable)
    (pair_integrable S j hf).norm
    (fun n => Eventually.of_forall fun x => by
      simp only [residual, Pi.mul_apply, Function.comp_apply, norm_mul,
        Real.norm_of_nonneg bump.nonneg]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) bump.le_one) (norm_nonneg _))
    (by
      filter_upwards [residual_ae he b f] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      simp [image_eq_zero_of_notMem_tsupport hn])
  simpa only [integral_zero] using ht

private theorem lap_limit (hf : f ∈ testFunctions univ) (he : ‖e‖ = 1)
    (hz : ∀ x, ⟪e,x⟫ = b → f x = 0) :
    Tendsto (fun n => ∫ x, S.φ j x * lap (residual e b f n) x) atTop (𝓝 0) := by
  have hm := residual_mass hf he b
  have ht := (((hm.add (residual_energy hf he hz)).sqrt).const_mul
    (Real.sqrt (1 + dirichletEig0 U j))).add hm.sqrt
  simp only [zero_add, Real.sqrt_zero, mul_zero] at ht
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => abs_nonneg _) (fun n => weak_bound S j (residual_mem hf e b n))

private theorem weak_sub (hf : f ∈ testFunctions univ) (hg : g ∈ testFunctions univ)
    (ha : ∀ x ∈ frontier U, f - g =ᶠ[𝓝 x] 0) :
    (∫ x, S.φ j x * lap f x) - (∫ x, S.φ j x * lap g x) =
      -dirichletEig0 U j * ((∫ x, S.φ j x * f x) - (∫ x, S.φ j x * g x)) := by
  have h := weak_away S j ((testFunctions univ).sub_mem hf hg) ha
  simp only [lap_sub hf hg, Pi.sub_apply, mul_sub] at h
  rw [integral_sub (pair_integrable S j (lap_mem hf)) (pair_integrable S j (lap_mem hg)),
    integral_sub (pair_integrable S j hf) (pair_integrable S j hg)] at h
  exact h

end Wall

open Wall in
/-- The weak eigenvalue equation extends to a test vanishing on a plane containing
the portion of the boundary met by its support. -/
theorem weak_wall {d : ℕ} {U : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum U k)
    (j : ℕ) {f : Euc d → ℝ} (hf : f ∈ testFunctions univ) {e : Euc d} {b : ℝ}
    (he : ‖e‖ = 1) (hz : ∀ x, ⟪e,x⟫ = b → f x = 0)
    (hw : ∀ x ∈ frontier U, x ∈ tsupport f → ⟪e,x⟫ = b) :
    (∫ x, S.φ j x * lap f x) = -dirichletEig0 U j * (∫ x, S.φ j x * f x) := by
  have hl := (lap_limit S j hf he hz).const_sub (∫ x, S.φ j x * lap f x)
  have hr := ((pair_limit S j hf he b).const_sub (∫ x, S.φ j x * f x)).const_mul
    (-dirichletEig0 U j)
  rw [sub_zero] at hl hr
  exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall fun n =>
    weak_sub S j hf (residual_mem hf e b n) (away hw n))) hr

end Stacks.FreeWave
