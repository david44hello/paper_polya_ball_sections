-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketRadialFree

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}

theorem radial_target (hv : v ∈ testFunctions univ) (hf : Profile f a) (w : Euc d) :
    Integrable (radialTarget v f w) ∧
    (∫ s, radialTarget v f w s) = (∫ x, v x ^ 2) * ∫ s, f s := by
  let F := fun ξ s => f (s + 2*π*⟪ξ,w⟫) * ‖FreeWave.start v ξ‖^2
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [integrable_prod_iff]
    · refine ⟨.of_forall fun ξ => (hf.integrable.comp_add_right (2*π*⟪ξ,w⟫)).mul_const (‖FreeWave.start v ξ‖^2),?_⟩
      simp only [Function.uncurry,F,norm_mul,Real.norm_of_nonneg (sq_nonneg _),
        integral_mul_const,integral_add_right_eq_self (fun s => ‖f s‖)]
      exact (start_sq hv).const_mul _
    have hc := hf.cont
    have hm := (start_moments hv).cont
    unfold Function.uncurry F
    fun_prop
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ s, ∫ ξ, F ξ s) = _
  rw [← integral_integral_swap (f := F) hi]
  simp only [F,integral_mul_const,integral_add_right_eq_self f,integral_const_mul,
    FreeWave.start,(plancherel_core (input_int hv) (toC_memLp hv)).2]
  simp only [toC,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]

def radialWeight (n : ℕ) (q s : ℝ) :=
  if 0 < q+s then ((q+s)/q)^n else 0

theorem radial_nonneg (n : ℕ) (hq : 0 < q) (s : ℝ) : 0 ≤ radialWeight n q s := by
  unfold radialWeight
  split <;> positivity

theorem weight_tendsto (n : ℕ) {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) (s : ℝ) :
    Tendsto (fun j => radialWeight n (Q j) s) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := s)).div_atTop hQ |>.const_add 1).pow n
  rw [add_zero,one_pow] at h
  refine h.congr' ?_
  filter_upwards [hQ.eventually_gt_atTop 0,hQ.eventually_gt_atTop (-s)] with j hj hk
  rw [radialWeight,ite_eq_left (by linarith : 0 < Q j + s),add_div,div_self hj.ne']

theorem weight_cost (n : ℕ) (hq : 1 ≤ q) (hs : 0 < q+s) :
    radialWeight n q s * (1+s^2) ≤ (1+|s|)^(n+2) := by
  have hp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rw [radialWeight,ite_eq_left hs,pow_add]
  have he : (q+s)/q ≤ 1+|s| := by
    rw [div_le_iff₀ hp]
    linarith [le_abs_self s,mul_le_mul_of_nonneg_left hq (abs_nonneg s)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) he _)
    (by nlinarith [sq_abs s,abs_nonneg s]) (by positivity) (by positivity)

end Stacks.Packets
