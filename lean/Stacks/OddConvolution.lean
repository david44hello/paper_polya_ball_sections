-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.OddKernel
public import Stacks.OddEndpoint

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


open scoped Convolution

def heaviside (t : ℝ) := step t 0

/-- The threefold causal convolution in Lemma 4.1. -/
def g (L : ℕ) : ℝ → ℝ := phi L 1 ⋆ (heaviside ⋆ phi L (-1))

/-- Form of the convolution with derivatives split between the outer kernels. -/
def splitIntegral (L : ℕ) (s u : ℝ) (a b : ℕ) (T : ℝ) : ℝ :=
  ∫ r, jet L s a r * primitive (jet L u b) (T - r)

variable {L a b : ℕ} {T B t : ℝ}

theorem step_mul (f : ℝ → ℝ) (x : ℝ) :
    (fun y => step x y * f y) = (Iio x).indicator f := by
  funext y
  simp [step, Set.indicator, ite_mul]

theorem integrate_step (f : ℝ → ℝ) (ht : 0 ≤ t) (hB : t ≤ B) :
    (∫ y in Ioo 0 B, step t y * f y) = primitive f t := by
  have he : Ioo 0 B ∩ Iio t = Ioo 0 t := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hB⟩, h.2⟩⟩
  rw [step_mul, setIntegral_indicator measurableSet_Iio, he, primitive,
    intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]

theorem heaviside_jet (L b : ℕ) (u : ℝ) :
    (heaviside ⋆ jet L u b) = primitive (jet L u b) := by
  funext t
  rw [MeasureTheory.convolution_lsmul_swap]
  change (∫ y, heaviside (t - y) * jet L u b y) = _
  have he (y : ℝ) : heaviside (t - y) = step t y := by
    simp [heaviside, step, sub_pos]
  simp_rw [he]
  have hz (y : ℝ) (hy : y ∉ Ioo 0 t) : step t y * jet L u b y = 0 := by
    by_cases h : y < t
    · rw [jet_nonpos _ _ _ (le_of_not_gt fun hp => hy ⟨hp, h⟩), mul_zero]
    · simp [step, h]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  rcases le_total 0 t with ht | ht
  · exact integrate_step _ ht le_rfl
  · rw [primitive_jet_nonpos _ _ _ ht, Ioo_eq_empty_of_le ht]
    simp

theorem g_eq (L : ℕ) : g L = splitIntegral L 1 (-1) 0 0 := by
  rw [g, ← jet_zero L 1, ← jet_zero L (-1), heaviside_jet]
  rfl

theorem split_cutoff (L a b : ℕ) (s u : ℝ) (h : T ≤ B) :
    splitIntegral L s u a b T =
      ∫ r in Ioo 0 B, jet L s a r * primitive (jet L u b) (T - r) := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr
  by_cases hr' : 0 < r
  · have htr : T - r ≤ 0 := sub_nonpos.mpr (h.trans (le_of_not_gt fun h' => hr ⟨hr', h'⟩))
    rw [primitive_jet_nonpos _ _ _ htr, mul_zero]
  · rw [jet_nonpos _ _ _ (le_of_not_gt hr'), zero_mul]

theorem split_triangle (L a b : ℕ) (s u T : ℝ) :
    splitIntegral L s u a b T =
    ∫ r in Ioo 0 T, ∫ y in Ioo 0 T,
      if r + y < T then jet L s a r * jet L u b y else 0 := by
  rw [split_cutoff L a b s u le_rfl]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [← integrate_step _ (sub_nonneg.mpr hr.2.le) (sub_le_self T hr.1.le),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [step, lt_sub_iff_add_lt', mul_ite, ite_mul]

/-- Swapping the two outer factors only uses Fubini on a bounded triangle. -/
theorem split_comm (ha : a < L) (hb : b < L) (s u : ℝ) (hT : 0 < T) :
    splitIntegral L s u a b T = splitIntegral L u s b a T := by
  let F (r y : ℝ) := if r + y < T then jet L s a r * jet L u b y else 0
  let μ := volume.restrict (Ioo 0 T)
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hm : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 < T} :=
      measurableSet_lt (by fun_prop) measurable_const
    exact ((jet_integrableOn ha s hT).integrable.mul_prod
      (jet_integrableOn hb u hT).integrable).indicator hm
  rw [split_triangle, integral_integral_swap hi, split_triangle]
  simp only [F, add_comm, mul_comm, μ]

theorem translated_integrable (ha : a < L) (s : ℝ) (hB : 0 < B)
    {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    IntegrableOn (fun r => jet L s a r * f (x - r)) (Ioo 0 B) :=
  (jet_integrableOn ha s hB).mul_continuousOn_of_subset
    (g' := fun r => f (x - r)) (by fun_prop) measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self

/-- A uniform integrable bound on a fixed integration interval. -/
theorem translated_bound (ha : a < L) (s : ℝ) (hB : 0 < B)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioo 0 B) ∧
      ∀ r ∈ Ioo 0 B, ∀ x ∈ Ioo 0 B, ‖jet L s a r * f (x - r)‖ ≤ bound r := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨fun r => ‖jet L s a r‖ * C, (jet_integrableOn ha s hB).norm.mul_const C,
    fun r hr x hx => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _ ⟨by linarith [hr.2, hx.1], by linarith [hr.1, hx.2]⟩)
    (norm_nonneg _)

theorem continuousAt_split (ha : a < L) (hb : b < L) (s u : ℝ) (hT : 0 < T) :
    ContinuousAt (splitIntegral L s u a b) T := by
  let B := T + 1
  have hB : 0 < B := by unfold B; linarith
  have hT' : T ∈ Ioo 0 B := ⟨hT, by unfold B; linarith⟩
  have hc := continuous_primitive_jet hb u
  obtain ⟨bound, hi, h⟩ := translated_bound ha s hB hc
  have hcont : ContinuousOn (fun x => ∫ r in Ioo 0 B,
      jet L s a r * primitive (jet L u b) (x - r)) (Ioo 0 B) := by
    apply continuousOn_of_dominated (bound := bound)
    · exact fun x _ => (translated_integrable ha s hB hc x).aestronglyMeasurable
    · exact fun x hx => (ae_restrict_mem measurableSet_Ioo).mono fun r hr => h r hr x hx
    · exact hi
    · exact Eventually.of_forall fun r => (continuous_const.mul
        (hc.comp (continuous_id.sub continuous_const))).continuousOn
  exact (hcont.congr (fun x hx => split_cutoff L a b s u hx.2.le)).continuousAt
    (isOpen_Ioo.mem_nhds hT')

/-- Differentiate the primitive under a fixed cutoff; the next primitive
is exactly its derivative, including at the moving boundary. -/
theorem hasDerivAt_split_right (ha : a < L) (hb : b + 1 < L) (s u : ℝ) (hT : 0 < T) :
    HasDerivAt (splitIntegral L s u a b) (splitIntegral L s u a (b + 1) T) T := by
  let B := T + 1
  have hB : 0 < B := by unfold B; linarith
  have hT' : T ∈ Ioo 0 B := ⟨hT, by unfold B; linarith⟩
  have hc := continuous_primitive_jet (by omega : b < L) u
  obtain ⟨bound, hi, h⟩ := translated_bound ha s hB (continuous_jet hb u)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo 0 B)) (bound := bound)
    (F := fun x r => jet L s a r * primitive (jet L u b) (x - r))
    (F' := fun x r => jet L s a r * jet L u b (x - r))
    (isOpen_Ioo.mem_nhds hT')
    (Eventually.of_forall fun x => (translated_integrable ha s hB hc x).aestronglyMeasurable)
    (translated_integrable ha s hB hc T)
    (translated_integrable ha s hB (continuous_jet hb u) T).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => h r hr) hi
    (Eventually.of_forall fun r x _ => ((hasDerivAt_primitive_jet hb u
      (x - r)).comp_sub_const x r).const_mul _)
  rw [split_cutoff L a (b + 1) s u hT'.2.le, primitive_jet_succ hb]
  exact hd.2.congr_of_eventuallyEq ((eventually_lt_nhds hT'.2).mono
    fun _ hx => split_cutoff L a b s u hx.le)

theorem hasDerivAt_split_left (ha : a + 1 < L) (hb : b < L) (s u : ℝ) (hT : 0 < T) :
    HasDerivAt (splitIntegral L s u a b) (splitIntegral L s u (a + 1) b T) T := by
  rw [split_comm ha hb s u hT]
  exact (hasDerivAt_split_right hb ha u s hT).congr_of_eventuallyEq
    ((eventually_gt_nhds hT).mono fun _ hx => split_comm (by omega : a < L) hb s u hx)

theorem iteratedDeriv_g_left (ha : a < L) (hT : 0 < T) :
    iteratedDeriv a (g L) T = splitIntegral L 1 (-1) a 0 T := by
  induction a generalizing T with
  | zero => simp [g_eq]
  | succ a ih =>
    have he : iteratedDeriv a (g L) =ᶠ[𝓝 T] splitIntegral L 1 (-1) a 0 :=
      (eventually_gt_nhds hT).mono fun _ hx => ih (by omega) hx
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (hasDerivAt_split_left ha (by omega) _ _ hT).deriv

theorem iteratedDeriv_g (ha : a < L) (hb : b < L) (hT : 0 < T) :
    iteratedDeriv (a + b) (g L) T = splitIntegral L 1 (-1) a b T := by
  induction b generalizing T with
  | zero => exact iteratedDeriv_g_left ha hT
  | succ b ih =>
    have he : iteratedDeriv (a + b) (g L) =ᶠ[𝓝 T] splitIntegral L 1 (-1) a b :=
      (eventually_gt_nhds hT).mono fun _ hx => ih (by omega) hx
    rw [← Nat.add_assoc, iteratedDeriv_succ, he.deriv_eq]
    exact (hasDerivAt_split_right ha hb _ _ hT).deriv

theorem continuousAt_iteratedDeriv_g (ha : a < L) (hb : b < L) (hT : 0 < T) :
    ContinuousAt (iteratedDeriv (a + b) (g L)) T :=
  (continuousAt_split ha hb 1 (-1) hT).congr
    ((eventually_gt_nhds hT).mono fun _ hx => (iteratedDeriv_g ha hb hx).symm)

/-- Absolute convergence of the inner causal convolution at every point. -/
theorem heaviside_convolution_exists (hb : b < L) (u : ℝ) :
    ConvolutionExists heaviside (jet L u b) (ContinuousLinearMap.lsmul ℝ ℝ) := by
  intro t
  rw [convolutionExistsAt_iff_integrable_swap]
  change Integrable (fun y => heaviside (t - y) * jet L u b y)
  have he (y : ℝ) : heaviside (t - y) = step t y := by simp [heaviside, step, sub_pos]
  simp_rw [he]
  have hi : IntegrableOn (jet L u b) (Ioo 0 t) := by
    rcases lt_or_ge 0 t with ht | ht
    · exact jet_integrableOn hb u ht
    · rw [Ioo_eq_empty_of_le ht]
      exact integrableOn_empty
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Ioo 0 t)
  · rw [step_mul]
    exact hi.indicator measurableSet_Iio
  · intro y hy
    by_cases h : y < t
    · rw [jet_nonpos _ _ _ (le_of_not_gt fun hp => hy ⟨hp, h⟩), mul_zero]
    · simp [step, h]

/-- Absolute convergence of the outer causal convolution at every point,
also for the full range of derivative orders in the determinant. -/
theorem split_convolution_exists (ha : a < L) (hb : b < L) (s u : ℝ) :
    ConvolutionExists (jet L s a) (heaviside ⋆ jet L u b) (ContinuousLinearMap.lsmul ℝ ℝ) := by
  rw [heaviside_jet]
  intro t
  change Integrable (fun r => jet L s a r * primitive (jet L u b) (t - r))
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Ioo 0 t)
  · rcases lt_or_ge 0 t with ht | ht
    · exact translated_integrable ha s ht (continuous_primitive_jet hb u) t
    · rw [Ioo_eq_empty_of_le ht]
      exact integrableOn_empty
  · intro r hr
    by_cases h : r < t
    · rw [jet_nonpos _ _ _ (le_of_not_gt fun hp => hr ⟨hp, h⟩), zero_mul]
    · rw [primitive_jet_nonpos _ _ _ (sub_nonpos.mpr (le_of_not_gt h)), mul_zero]

theorem g_convolutions_exist (hL : 1 ≤ L) :
    ConvolutionExists heaviside (phi L (-1)) (ContinuousLinearMap.lsmul ℝ ℝ) ∧
    ConvolutionExists (phi L 1) (heaviside ⋆ phi L (-1)) (ContinuousLinearMap.lsmul ℝ ℝ) := by
  rw [← jet_zero L 1, ← jet_zero L (-1)]
  exact ⟨heaviside_convolution_exists hL _, split_convolution_exists hL hL _ _⟩

end Stacks.Odd

end
