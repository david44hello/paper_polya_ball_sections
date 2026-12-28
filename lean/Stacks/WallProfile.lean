-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SlabsCoordinates
public import Stacks.WallWeight
public import Stacks.PatchUniform

@[expose] public noncomputable section

namespace Stacks.WallCos

open Real Drum MeasureTheory Set Filter Topology Stacks.Slabs Stacks.Patch
open scoped ContDiff

/-- Tangential integral of the squared patch at signed height `t-a`. -/
def normal {d : ℕ} (ψ : Euc (d+1) → ℝ) (F : Chart d) (a t : ℝ) :=
  ∫ x : Euc d, (ψ (Slabs.join F (x,t-a)))^2

/-! Restrict the squared patch profile to an affine line. Keeping the base point
and direction as parameters gives bounds independent of the choice of chart. -/

private theorem smooth_partial {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : X → ℝ → ℝ} (h : ContDiff ℝ ∞ (Function.uncurry H)) (n : ℕ) :
    ContDiff ℝ ∞ (fun z : X × ℝ => iteratedDeriv n (H z.1) z.2) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]; exact h
  | succ n ih =>
    let G : X × ℝ → ℝ → ℝ := fun z => iteratedDeriv n (H z.1)
    have hg : ContDiff ℝ ∞ (Function.uncurry G) :=
      ih.comp (f := fun z : (X × ℝ) × ℝ => (z.1.1, z.2)) (by fun_prop)
    simp only [iteratedDeriv_succ]
    exact (hg.fderiv (contDiff_snd (n := ∞)) (by simp)).clm_apply
      (contDiff_const (c := (1 : ℝ)))

variable {d m : ℕ}

private abbrev LineData (d m : ℕ) := Params (d+1) m × Euc (d+1) × Euc (d+1)

private def along (q : LineData d m) (s : ℝ) :=
  (profile q.1 (q.2.1 + s • q.2.2))^2

private theorem smooth_along :
    ContDiff ℝ ∞ (Function.uncurry (along (d := d) (m := m))) := by
  exact (smooth_profile.comp
    (f := fun z : LineData d m × ℝ => (z.1.1, z.1.2.1 + z.2 • z.1.2.2)) (by fun_prop)).pow 2

private def data (p : Params (d+1) m) (F : Chart d) (x : Euc d) : LineData d m :=
  (p, Slabs.join F (x,0), Slabs.join F (0,1))

private theorem data_bound {p : Params (d+1) m} (hp : ‖p‖ ≤ 15)
    (F : Chart d) {x : Euc d} (hx : ‖x‖ ≤ 5) : ‖data p F x‖ ≤ 15 := by
  have hy : ‖Slabs.join F (x,0)‖ ≤ 15 := by
    nlinarith [join_norm_sq F x 0, norm_nonneg x]
  have he : ‖Slabs.join F (0,1)‖ ≤ 15 := by
    have h := join_norm_sq F 0 1
    rw [norm_zero] at h
    nlinarith
  simp [data, Prod.norm_def, hp, hy, he]

private theorem along_data (p : Params (d+1) m) (F : Chart d) (x : Euc d) (s : ℝ) :
    along (data p F x) s = (profile p (Slabs.join F (x,s)))^2 := by
  have he : Slabs.join F (x,0) + s • Slabs.join F (0,1) = Slabs.join F (x,s) := by
    rw [Slabs.join, Slabs.join, Slabs.join, ← map_smul, ← map_add,
      ← WithLp.toLp_smul, ← WithLp.toLp_add]
    simp
  exact congrArg (fun y => (profile p y)^2) he

private theorem along_ne_zero {p : Params (d+1) m} {F : Chart d} {x : Euc d} {s : ℝ}
    (h : along (data p F x) s ≠ 0) : ‖x‖ ≤ 5 ∧ |s| ≤ 5 := by
  have hy : ‖Slabs.join F (x,s)‖ < 5 := by
    by_contra! hle
    have hz : basic (d+1) (Slabs.join F (x,s)) = 0 := by
      apply ContDiffBump.zero_of_le_dist
      rw [dist_zero_right]
      change 9 / 2 ≤ _
      linarith
    exact h (by rw [along_data, profile, hz, zero_div]; norm_num)
  have hs := join_norm_sq F x s
  constructor
  · nlinarith [sq_nonneg s, norm_nonneg (Slabs.join F (x,s))]
  · nlinarith [sq_abs s, sq_nonneg ‖x‖, norm_nonneg (Slabs.join F (x,s))]

private def sliceDeriv (p : Params (d+1) m) (F : Chart d) (n : ℕ) (s : ℝ) (x : Euc d) :=
  iteratedDeriv n (along (data p F x)) s

private theorem sliceDeriv_continuous (p : Params (d+1) m) (F : Chart d) (n : ℕ) (s : ℝ) :
    Continuous (sliceDeriv p F n s) := by
  have hc : Continuous (fun x : Euc d => (data p F x, s)) := by
    have hj := join_continuous F
    unfold data
    fun_prop
  have hh := (smooth_partial (smooth_along (d := d) (m := m)) n).continuous.comp hc
  exact hh

private theorem sliceDeriv_hasDerivAt (p : Params (d+1) m) (F : Chart d) (n : ℕ)
    (s : ℝ) (x : Euc d) :
    HasDerivAt (fun u => sliceDeriv p F n u x) (sliceDeriv p F (n+1) s x) s := by
  have hc : ContDiff ℝ ∞ (along (data p F x)) :=
    smooth_along.comp (f := fun u : ℝ => (data p F x, u)) (by fun_prop)
  unfold sliceDeriv
  rw [iteratedDeriv_succ]
  exact (hc.differentiable_iteratedDeriv n (by simp) s).hasDerivAt

private theorem sliceDeriv_off (p : Params (d+1) m) (F : Chart d) (n : ℕ) {s : ℝ}
    (hs : ¬ |s| ≤ 5) (x : Euc d) : sliceDeriv p F n s x = 0 := by
  have ht : tsupport (iteratedDeriv n (along (data p F x))) ⊆ {u | |u| ≤ 5} := by
    induction n with
    | zero =>
      rw [iteratedDeriv_zero]
      exact closure_minimal (fun _ hu => (along_ne_zero hu).2)
        (isClosed_le continuous_abs continuous_const)
    | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
  unfold sliceDeriv
  exact image_eq_zero_of_notMem_tsupport (fun h => hs (ht h))

private theorem sliceDeriv_bound (d m n : ℕ) :
    ∃ C : ℝ, ∀ p : Params (d+1) m, ‖p‖ ≤ 15 → ∀ (F : Chart d) (s : ℝ)
      (x : Euc d), ‖x‖ ≤ 5 → ‖sliceDeriv p F n s x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : LineData d m × ℝ) 15).exists_bound_of_continuousOn
    (smooth_partial smooth_along n).continuous.continuousOn
  refine ⟨max C 0, fun p hp F s x hx => ?_⟩
  by_cases hs : |s| ≤ 5
  · refine (hC (data p F x, s) ?_).trans (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨data_bound hp F hx, by rw [Real.norm_eq_abs]; linarith⟩
  · rw [sliceDeriv_off p F n hs x, norm_zero]
    exact le_max_right _ _

/-! All the slice integrals can be taken over the same finite measure ball. -/

private def sliceIntegral (p : Params (d+1) m) (F : Chart d) (n : ℕ) (s : ℝ) :=
  ∫ x in Metric.closedBall (0 : Euc d) 5, sliceDeriv p F n s x

private theorem sliceIntegral_deriv {p : Params (d+1) m} (hp : ‖p‖ ≤ 15)
    (F : Chart d) (n : ℕ) (s : ℝ) :
    HasDerivAt (sliceIntegral p F n) (sliceIntegral p F (n+1) s) s := by
  obtain ⟨C,hC⟩ := sliceDeriv_bound d m (n+1)
  have hk := isCompact_closedBall (0 : Euc d) 5
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Metric.closedBall (0 : Euc d) 5))
    (F := sliceDeriv p F n) (F' := sliceDeriv p F (n+1)) (bound := fun _ => C)
    (univ_mem : univ ∈ 𝓝 s)
    (.of_forall fun u => (sliceDeriv_continuous p F n u).aestronglyMeasurable)
    ((sliceDeriv_continuous p F n s).continuousOn.integrableOn_compact hk)
    (sliceDeriv_continuous p F (n+1) s).aestronglyMeasurable ?_
    (integrableOn_const hk.measure_lt_top.ne)
    (.of_forall fun x u _ => sliceDeriv_hasDerivAt p F n u x)).2
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx u _
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact hC p hp F u x hx

private theorem normal_eq (p : Params (d+1) m) (F : Chart d) (a : ℝ) :
    normal (profile p) F a = fun t => sliceIntegral p F 0 (t-a) := by
  funext t
  have he (x : Euc d) : sliceDeriv p F 0 (t-a) x =
      (profile p (Slabs.join F (x,t-a)))^2 := by
    rw [sliceDeriv, iteratedDeriv_zero, along_data]
  unfold normal sliceIntegral
  simp_rw [← he]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [sliceDeriv, iteratedDeriv_zero]
  by_contra h
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact hx (along_ne_zero h).1

private theorem normal_iterated {p : Params (d+1) m} (hp : ‖p‖ ≤ 15)
    (F : Chart d) (a : ℝ) (n : ℕ) :
    iteratedDeriv n (normal (profile p) F a) = fun t => sliceIntegral p F n (t-a) := by
  have he : iteratedDeriv n (sliceIntegral p F 0) = sliceIntegral p F n := by
    induction n with
    | zero => rw [iteratedDeriv_zero]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun s => (sliceIntegral_deriv hp F n s).deriv
  rw [normal_eq, iteratedDeriv_comp_sub_const, he]

private theorem normal_smooth {p : Params (d+1) m} (hp : ‖p‖ ≤ 15)
    (F : Chart d) (a : ℝ) : ContDiff ℝ ∞ (normal (profile p) F a) := by
  have hd (n : ℕ) : Differentiable ℝ (iteratedDeriv n (normal (profile p) F a)) := by
    rw [normal_iterated hp]
    have hd' : Differentiable ℝ (sliceIntegral p F n) :=
      fun s => (sliceIntegral_deriv hp F n s).differentiableAt
    exact hd'.comp (differentiable_id.sub (differentiable_const a))
  exact contDiff_iff_iteratedDeriv.mpr ⟨fun n _ => (hd n).continuous, fun n _ => hd n⟩

private theorem normal_off {p : Params (d+1) m} (hp : ‖p‖ ≤ 15)
    (F : Chart d) (a : ℝ) (n : ℕ) (t : ℝ) (ht : t ∉ Icc (a-5) (a+5)) :
    iteratedDeriv n (normal (profile p) F a) t = 0 := by
  have hs : ¬ |t-a| ≤ 5 := by
    rw [abs_le]
    rintro ⟨h₁,h₂⟩
    exact ht ⟨by linarith, by linarith⟩
  rw [normal_iterated hp]
  simp [sliceIntegral, sliceDeriv_off p F n hs]

private theorem normal_compact {p : Params (d+1) m} (hp : ‖p‖ ≤ 15)
    (F : Chart d) (a : ℝ) : HasCompactSupport (normal (profile p) F a) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := a-5) (b := a+5))
  intro t ht
  by_contra h
  exact ht (by simpa only [iteratedDeriv_zero] using normal_off hp F a 0 t h)

/-- Translating the profile moves its support interval but preserves its length. -/
private theorem normal_bounds (d m n : ℕ) :
    ∃ C : ℝ, ∀ p : Params (d+1) m, ‖p‖ ≤ 15 → ∀ (F : Chart d) (a : ℝ),
      let g := iteratedDeriv n (normal (profile p) F a)
      (∀ t, |g t| ≤ C) ∧ (∫ t, |g t|) ≤ C * 10 := by
  obtain ⟨B,hB⟩ := sliceDeriv_bound d m n
  let C := B * volume.real (Metric.closedBall (0 : Euc d) 5)
  refine ⟨C, fun p hp F a => ?_⟩
  let g := iteratedDeriv n (normal (profile p) F a)
  have hb (t : ℝ) : |g t| ≤ C := by
    unfold g
    rw [← Real.norm_eq_abs, normal_iterated hp]
    refine norm_setIntegral_le_of_norm_le_const
      (isCompact_closedBall (0 : Euc d) 5).measure_lt_top ?_
    intro x hx
    exact hB p hp F (t-a) x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  refine ⟨hb, ?_⟩
  have he (t : ℝ) (ht : t ∉ Icc (a-5) (a+5)) : |g t| = 0 := by
    rw [show g t = 0 from normal_off hp F a n t ht, abs_zero]
  change (∫ t, |g t|) ≤ C * 10
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he,
    ← Real.norm_of_nonneg (integral_nonneg (fun t => abs_nonneg (g t)))]
  have hv : volume.real (Icc (a-5) (a+5)) = 10 := by
    rw [volume_real_Icc, show a+5-(a-5) = 10 by ring, max_eq_left (by norm_num)]
  rw [← hv]
  exact norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
    (fun t _ => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hb t)

private theorem normal_cost (d m : ℕ) :
    ∃ C : ℝ, ∀ p : Params (d+1) m, ‖p‖ ≤ 15 → ∀ (F : Chart d) (a : ℝ),
      cost (normal (profile p) F a) ≤ C := by
  obtain ⟨B,hB⟩ := normal_bounds d m 0
  obtain ⟨D,hD⟩ := normal_bounds d m 1
  obtain ⟨E,hE⟩ := normal_bounds d m 2
  refine ⟨B*10 + (D + E*10)/4, fun p hp F a => ?_⟩
  have h₀ := (hB p hp F a).2
  have h₁ := (hD p hp F a).1 0
  have h₂ := (hE p hp F a).2
  rw [iteratedDeriv_zero] at h₀
  rw [iteratedDeriv_one] at h₁
  rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h₂
  exact add_le_add h₀ (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num))

/-- The cost of each normalized patch profile is bounded in terms of the
tangential dimension alone, uniformly over charts and translations. -/
theorem normal_uniform (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Set (Euc (d+1))) (r : Euc (d+1) → ℝ) (N : Net K r), Slow K r →
    ∀ (i : Fin N.n) (F : Chart d) (a : ℝ), let W := normal (N.ψ i ∘ N.point i) F a
    ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ cost W ≤ C := by
  choose C hC using normal_cost d
  obtain ⟨R,hR⟩ := ((Set.finite_Iic (34^(d+1))).image C).bddAbove
  refine ⟨max R 0, le_max_right _ _, fun K r N h i F a => ?_⟩
  obtain ⟨m,hm,p,hp,he⟩ := N.representation (Nat.succ_pos d) h i
  rw [he]
  exact ⟨normal_smooth hp F a, normal_compact hp F a,
    (hC m p hp F a).trans ((hR (mem_image_of_mem C hm)).trans (le_max_left _ _))⟩

end Stacks.WallCos
