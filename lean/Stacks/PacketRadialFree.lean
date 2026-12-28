-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketCost

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}

def radialFree (v : Euc d → ℝ) (f : ℝ → ℝ) (q : ℝ) (w : Euc d) (s : ℝ) :=
  freeResponse v (edges f q) (centerFreq q s • w)

def radialTarget (v : Euc d → ℝ) (f : ℝ → ℝ) (w : Euc d) (s : ℝ) :=
  ∫ ξ, f (s + 2*π*⟪ξ,w⟫) * ‖FreeWave.start v ξ‖^2

theorem radial_free_eq (hv : v ∈ testFunctions univ) (hf : Profile f a) (q : ℝ)
    (w : Euc d) (s : ℝ) :
    radialFree v f q w s = ∫ ξ, edges f q (shifted q s w ξ) * ‖FreeWave.start v ξ‖^2 :=
  free_response hv (hf.test _) (hf.edge_rapid _) _

theorem radial_cost (hv : v ∈ testFunctions univ) (hf : Profile f a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q s : ℝ, 0 ≤ q → 0 ≤ q+s → ∀ w : Euc d, ‖w‖ = 1 →
      (1+|s|)^n * |radialFree v f q w s| ≤ C := by
  obtain ⟨C,hC,hb⟩ := shift_cost (d := d) hf n
  let H ξ := C * ((1+FreeWave.freq ξ)^n * ‖FreeWave.start v ξ‖^2)
  have hi : Integrable H := (weighted_mass hv n).const_mul C
  refine ⟨∫ ξ, H ξ,integral_nonneg (fun ξ => by unfold H FreeWave.freq;positivity),
    fun q s hq hs w hw => ?_⟩
  rw [radial_free_eq hv hf,← abs_of_nonneg (show 0 ≤ (1+|s|)^n by positivity),
    ← abs_mul,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (.of_forall fun ξ => ?_)
  dsimp only [H]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+|s|)^n),
    abs_mul,abs_of_nonneg (sq_nonneg ‖FreeWave.start v ξ‖),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb q s hq hs w hw ξ) (sq_nonneg _)

theorem radial_limit (hv : v ∈ testFunctions univ) (hf : Profile f a) {Q : ℕ → ℝ}
    (hQ : Tendsto Q atTop atTop) (hw : ‖w‖ = 1) (s : ℝ) :
    Tendsto (fun j => radialFree v f (Q j) w s) atTop (𝓝 (radialTarget v f w s)) := by
  simp_rw [radial_free_eq hv hf]
  obtain ⟨C,hC⟩ := hf.decay 0
  simp only [pow_zero,one_mul] at hC
  have hc := hf.cont
  have hu := (start_moments hv).cont
  refine tendsto_integral_of_dominated_convergence _
    (fun j => by unfold edges shifted FreeWave.freq;fun_prop)
    ((start_sq hv).const_mul (C+C)) (fun j => .of_forall fun ξ => ?_)
    (.of_forall fun ξ => (edges_limit hf hQ s hw ξ).mul_const _)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖FreeWave.start v ξ‖)]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hC _) (hC _)))
    (sq_nonneg _)

end Stacks.Packets
