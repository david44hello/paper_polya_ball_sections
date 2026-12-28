-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketFrame
public import Stacks.EdgeTime
public import Stacks.ModeTail

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}

def response (v : Euc d → ℝ) (f : ℝ → ℝ) (p : Euc d) :=
  ∑' j, f (root D j) * intensity S v p j

def form (v : Euc d → ℝ) (f : ℝ → ℝ) :=
  ∑' j, f (root D j) * project S v j ^ 2

include S in
theorem scalar_sum (hf : Edges.Test f a) (hr : Rapid f) :
    Summable (fun j => f (root D j)) := by
  have h := LocalCount.summable_mode S zero_lt_one (hf.decay hr)
  simp only [one_mul] at h
  apply Summable.of_norm_bounded h
  intro j
  rw [root,Real.norm_eq_abs]
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

theorem response_frame (hv : v ∈ testFunctions univ) (hf : Edges.Test f a) (hr : Rapid f) :
    Integrable (response S v f) ∧
    (∫ p, response S v f p) = ∑' j, f (root D j) * S.atom v j :=
  frame S hv (scalar_sum S hf hr)

theorem response_trace (hv : v ∈ testFunctions univ) (hb : ∀ x, v x^2 ≤ 1)
    (hf : Edges.Test f a) (hr : Rapid f) :
    (∫ p, response S v f p) = ∫ s, f s ∂S.frequencies v 1 := by
  have hi := S.spectral_integrable hv.1.continuous hb
    (LocalCount.summable_mode S zero_lt_one (hf.decay hr)) hf.even
  rw [Patch.Spectrum.frequencies] at hi ⊢
  rw [integral_sum_measure hi,(response_frame S hv hf hr).2]
  simp only [S.pair_test v _ _ hf.even,one_mul]

theorem form_sum (hv : v ∈ testFunctions univ) (hf : Edges.Test f a) (hr : Rapid f) :
    Summable (fun j => f (root D j) * project S v j ^ 2) := by
  obtain ⟨C,hC⟩ := hf.decay hr 0
  simp only [pow_zero,one_mul] at hC
  have h := finite_energy S (show MemLp v 2 from hv.1.continuous.memLp_of_hasCompactSupport hv.2.1)
  apply Summable.of_norm_bounded (h.mul_left C)
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (project S v j))]
  exact mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _)

theorem response_eq (hv : v ∈ testFunctions univ) (hf : Edges.Test f a) (hr : Rapid f)
    (p : Euc d) :
    response S v f p = form S (pulse v p 0) f + form S (pulse v p (π/2)) f := by
  simp only [response,intensity,mul_add,form]
  exact (form_sum S (pulse_test hv p 0) hf hr).tsum_add (form_sum S (pulse_test hv p (π/2)) hf hr)

theorem response_le (hv : v ∈ testFunctions univ) (hf : Edges.Test f a) (hr : Rapid f)
    {g : ℝ → ℝ} {b : ℝ} (hg : Edges.Test g b) (hs : Rapid g)
    (h : ∀ s, |f s| ≤ 2 * g s) (p : Euc d) :
    |response S v f p| ≤ 2 * response S v g p := by
  have H {m : ℝ → ℝ} {t : ℝ} (hm : Edges.Test m t) (hu : Rapid m) :
      Summable (fun j => m (root D j) * intensity S v p j) := by
    simp only [intensity,mul_add]
    exact (form_sum S (pulse_test hv p 0) hm hu).add (form_sum S (pulse_test hv p (π/2)) hm hu)
  rw [response,response,← tsum_mul_left]
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (H hf hr).norm).trans
    (Summable.tsum_le_tsum (fun j => ?_) (H hf hr).norm ((H hg hs).mul_left 2))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (intensity_nonneg S v p j),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (intensity_nonneg _ _ _ _)

end Stacks.Packets
