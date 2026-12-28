-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketMiss

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}

open Band

theorem test_echo_int (hv : v ∈ testFunctions univ) (hf : Edges.Test f a) (hr : Rapid f) :
    Integrable (fun t => weight f t * echo S v t) :=
  (time_data hf hr).2.1.mul_bdd (c := ∫ x, v x ^ 2) (echo_measurable S v).aestronglyMeasurable
    (.of_forall fun t => by rw [Real.norm_eq_abs];exact echo_bound S hv t)

theorem test_free_int (hv : v ∈ testFunctions univ) (hf : Edges.Test f a) (hr : Rapid f) :
    Integrable (fun t => weight f t * freeEcho v t) :=
  (time_data hf hr).2.1.mul_bdd (c := ∫ x, v x ^ 2) (free_echo_cont hv).aestronglyMeasurable
    (.of_forall fun t => by rw [Real.norm_eq_abs];exact free_echo_bound hv t)

def delta (v : Euc d → ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  weight f t * (echo S v t - freeEcho v t)

theorem delta_time (hv : v ∈ testFunctions univ) (hf : Edges.Test f a) (hr : Rapid f) :
    Integrable (delta S v f) ∧
    (∫ t, delta S v f t) = form S v f - freeForm v f := by
  unfold delta
  simp only [mul_sub]
  have hi := test_echo_int S hv hf hr
  have hj := test_free_int hv hf hr
  exact ⟨hi.sub hj,by rw [integral_sub hi hj,form_time S hv hf hr,free_form_time hv hf hr]⟩

def majorant (f : ℝ → ℝ) (a C : ℝ) :=
  (Icc (-a) a).indicator (fun _ => (2 * ∫ s, |f s|) * (C+C))

theorem int_majorant (f : ℝ → ℝ) (a C : ℝ) : Integrable (majorant f a C) :=
  (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc

theorem bound_delta (hv : v ∈ testFunctions univ) (hf : Profile f a)
    (q t C : ℝ) (hc : (∫ x, v x ^ 2) ≤ C) :
    ‖delta S v (edges f q) t‖ ≤ majorant f a C t := by
  rw [delta,majorant]
  by_cases ht : |t| ≤ a
  · rw [indicator_of_mem (show t ∈ Icc (-a) a from abs_le.mp ht),
      Real.norm_eq_abs,abs_mul]
    refine mul_le_mul (hf.time_bound q t) ((abs_sub _ _).trans ?_) (abs_nonneg _)
      (mul_nonneg zero_le_two (integral_nonneg fun _ => abs_nonneg _))
    exact add_le_add ((echo_bound S hv _).trans hc) ((free_echo_bound hv _).trans hc)
  rw [indicator_of_notMem (show t ∉ Icc (-a) a from mt abs_le.mpr ht),
    (time_data (hf.test q) (hf.edge_rapid q)).2.2 t (lt_of_not_ge ht),zero_mul,norm_zero]

theorem limit_delta (hf : Profile f a) {D : ℕ → Set (Euc d)} {q : ℕ → ℝ}
    (S : ∀ j, Patch.Spectrum (D j) (q j)) {u : ℕ → Euc d → ℝ}
    (hu : ∀ j, u j ∈ testFunctions univ)
    {C : ℝ} (hc : ∀ j, (∫ x, u j x ^ 2) ≤ C)
    (he : ∀ᵐ t : ℝ, |t| ≤ a → Tendsto (fun j => echo (S j) (u j) t - freeEcho (u j) t)
      atTop (𝓝 0)) :
    Tendsto (fun j => form (S j) (u j) (edges f (q j)) - freeForm (u j) (edges f (q j)))
      atTop (𝓝 0) := by
  have hm (j) := delta_time (S j) (hu j) (hf.test (q j)) (hf.edge_rapid (q j))
  simp_rw [← fun j => (hm j).2]
  rw [← integral_zero ℝ ℝ (μ := volume)]
  apply tendsto_integral_of_dominated_convergence _ (fun j => (hm j).1.1)
    (int_majorant f a C) (fun j => .of_forall fun t => bound_delta (S j) (hu j) hf _ _ _ (hc j))
  filter_upwards [he] with t ht
  rcases le_or_gt |t| a with h|h
  · have hl := ((ht h).abs).const_mul (2 * ∫ s, |f s|)
    rw [abs_zero,mul_zero] at hl
    apply squeeze_zero_norm _ hl
    intro j
    rw [delta,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hf.time_bound _ _) (abs_nonneg _)
  apply tendsto_const_nhds.congr'
  refine .of_forall fun j => ?_
  simp only [delta,(time_data (hf.test (q j)) (hf.edge_rapid (q j))).2.2 t h,zero_mul]

end Stacks.Packets
