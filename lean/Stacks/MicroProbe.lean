-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroPair

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

theorem phase_diff (x p q : Euc d) :
    ‖phase x (-p) - phase x (-q)‖ ≤ 2*π*dist p q*‖x‖ := by
  let B := 2*π*⟪q-p,x⟫
  have he : phase x (-p) - phase x (-q) =
      phase x (-q) * (Complex.exp (Complex.I * B) - 1) := by
    rw [mul_sub,mul_one,phase,phase,← Complex.exp_add]
    congr 2
    unfold B
    rw [inner_neg_left,inner_neg_left,inner_sub_left]
    push_cast
    ring
  rw [he,norm_mul,phase_unit,one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := B)).trans ?_
  unfold B
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
    dist_comm p q,dist_eq_norm,mul_assoc (2*π)]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)

theorem probe_diff (hv : v ∈ testFunctions univ) {g : Euc d → ℂ} (hg : MemLp g 2)
    {M : ℝ} (hm : 0 ≤ M) (hs : tsupport v ⊆ closedBall 0 M) (p q : Euc d) :
    ‖probe v g p - probe v g q‖ ≤
      2 * π * M * (mass v + (∫ x, ‖g x‖^2)) * dist p q := by
  let G := fun x => (v x : ℂ) * g x
  have hi : Integrable G := ((lp_test hv).ofReal (K := ℂ)).integrable_mul hg
  have hu (p) : Integrable (fun x => phase x (-p) * G x) := hi.bdd_mul (c := 1)
    (by unfold phase;fun_prop) (.of_forall fun x => (phase_unit x _).le)
  have he (p) : probe v g p = ∫ x, phase x (-p) * G x := by
    rw [probe,Real.fourier_eq']
    exact integral_congr_ae (.of_forall fun x => by
      simp [phase,G,inner_neg_left,real_inner_comm x p,smul_eq_mul])
  have hj := (lp_test hv).integrable_sq
  have hk : Integrable (fun x => ‖g x‖^2) := (memLp_two_iff_integrable_sq_norm
    hg.aestronglyMeasurable).mp hg
  have hh : Integrable (fun x => v x^2 + ‖g x‖^2) := hj.add hk
  rw [he,he,← integral_sub (hu p) (hu q),mass,← integral_add hj hk,← integral_const_mul,
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hh.const_mul _).mul_const _) (.of_forall fun x => ?_)
  dsimp only [G]
  rw [← sub_mul,norm_mul,norm_mul,Complex.norm_real]
  by_cases hx : v x = 0
  · simp only [hx,norm_zero,zero_mul,mul_zero];positivity
  have hl := (mem_closedBall_zero_iff.mp (hs (subset_tsupport v hx)))
  have hx' : ‖v x‖ * ‖g x‖ ≤ v x^2 + ‖g x‖^2 := by
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|v x|-‖g x‖),sq_abs (v x),sq_nonneg (v x),sq_nonneg ‖g x‖]
  refine (mul_le_mul ((phase_diff x p q).trans (mul_le_mul_of_nonneg_left hl
    (by positivity))) hx' (by positivity) (by positivity)).trans_eq ?_
  ring

end Stacks.Micro
