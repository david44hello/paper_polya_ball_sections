-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketOffset

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}

theorem edge_power (hf : Profile f a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q x : ℝ, 0 ≤ q → 0 ≤ x →
      (1+|x-q|)^n * |edges f q x| ≤ C := by
  obtain ⟨B,hB⟩ := hf.decay n
  have hp := (mul_nonneg (show 0 ≤ (1+|(0:ℝ)|)^n by positivity)
    (abs_nonneg _)).trans (hB 0)
  refine ⟨B+B,add_nonneg hp hp,fun q x hq hx => ?_⟩
  have hl : |x-q| ≤ |-x-q| := by
    rw [abs_of_nonpos (show -x-q ≤ 0 by linarith)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (mul_le_mul_of_nonneg_left (abs_add_le (f (x-q)) (f (-x-q)))
    (by positivity : 0 ≤ (1+|x-q|)^n)).trans ?_
  rw [mul_add]
  exact add_le_add (hB _) ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+|x-q| ≤ 1+|-x-q|) n)
    (abs_nonneg _)).trans (hB _))

theorem shift_cost (hf : Profile f a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q s : ℝ, 0 ≤ q → 0 ≤ q+s → ∀ w : Euc d, ‖w‖ = 1 →
      ∀ ξ : Euc d, (1+|s|)^n * |edges f q (shifted q s w ξ)| ≤ C * (1+FreeWave.freq ξ)^n := by
  obtain ⟨C,hC,hb⟩ := edge_power hf n
  refine ⟨C,hC,fun q s hq hs w hw ξ => ?_⟩
  have hp : 0 ≤ FreeWave.freq ξ := by unfold FreeWave.freq;positivity
  have hh : 0 ≤ shifted q s w ξ := by unfold shifted FreeWave.freq;positivity
  have he : 1+|s| ≤ (1+|shifted q s w ξ-q|)*(1+FreeWave.freq ξ) := by
    nlinarith only [offset_bound hs hw ξ,mul_nonneg (abs_nonneg (shifted q s w ξ-q)) hp]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he n)
    (abs_nonneg _)).trans ?_
  rw [mul_pow,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hb q _ hq hh) (by positivity)

theorem weighted_mass (hv : v ∈ testFunctions univ) (n : ℕ) :
    Integrable (fun ξ => (1+FreeWave.freq ξ)^n * ‖FreeWave.start v ξ‖^2) := by
  have hi := start_moments hv
  let g := FreeWave.start v
  have hc : Continuous g := hi.cont
  have hx : Integrable (fun ξ => FreeWave.freq ξ^n * ‖g ξ‖^2) := by
    let C := ∫ x, ‖toC v x‖
    refine ((dominate_int hi n).mul_const C).mono' (by unfold FreeWave.freq;fun_prop)
      (.of_forall fun ξ => ?_)
    have h : ‖g ξ‖ ≤ C := Real.norm_fourier_le_integral_norm _ _
    have hh : 0 ≤ FreeWave.freq ξ := by unfold FreeWave.freq;positivity
    dsimp only [dominate]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ FreeWave.freq ξ^n * ‖g ξ‖^2),
      sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  refine (((start_sq hv).add hx).const_mul ((2:ℝ)^(n-1))).mono'
    (by have hg := hi.cont;unfold FreeWave.freq;fun_prop) (.of_forall fun ξ => ?_)
  have hh : 0 ≤ FreeWave.freq ξ := by unfold FreeWave.freq;positivity
  have h := add_pow_le zero_le_one hh n
  rw [one_pow] at h
  dsimp only [Pi.add_apply,g]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1+FreeWave.freq ξ)^n * ‖FreeWave.start v ξ‖^2)]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)

end Stacks.Packets
