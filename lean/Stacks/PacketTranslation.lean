-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketCarrier
public import Stacks.FreeSpeed
public import Drum.Proofs.Spectrum

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {g : Euc d → ℂ}

def spread (g : Euc d → ℂ) (t : ℝ) (w x : Euc d) :=
  evolve g t x - (𝓕⁻ g (x+t • w) + 𝓕⁻ g (x-t • w))/2

theorem phases (x ξ w : Euc d) (t : ℝ) :
    FreeWave.phase (x + t • w) ξ + FreeWave.phase (x - t • w) ξ =
      2 * FreeWave.phase x ξ * (Real.cos (2*π*t*⟪ξ,w⟫) : ℂ) := by
  unfold FreeWave.phase
  rw [inner_add_right,inner_sub_right,real_inner_smul_right,mul_add,mul_sub,← mul_assoc _ t,
    Complex.ofReal_cos,Complex.cos,Complex.ofReal_add,Complex.ofReal_sub,add_mul,sub_mul,
    Complex.exp_add,sub_eq_add_neg,Complex.exp_add]
  ring

theorem spread_eq (hg : Integrable g) (t : ℝ) (w : Euc d) :
    spread g t w = 𝓕⁻ (fun ξ => (residual t w ξ : ℂ) * g ξ) := by
  funext x
  have h₁ := FreeWave.integrable hg (x+t • w)
  have h₂ := FreeWave.integrable hg (x-t • w)
  have hi : Integrable (fun ξ => (Real.cos (2*π*t*‖ξ‖) : ℂ) * g ξ) :=
    hg.bdd_mul (c := 1) (by fun_prop) (.of_forall fun _ => by
      rw [Complex.norm_real,Real.norm_eq_abs];exact Real.abs_cos_le_one _)
  have hs : Integrable (fun ξ => (phase (x+t • w) ξ * g ξ + phase (x-t • w) ξ * g ξ) / 2) :=
    (h₁.add h₂).div_const _
  rw [spread,evolve,FreeWave.inverse,FreeWave.inverse,FreeWave.inverse,FreeWave.inverse,
    ← integral_add h₁ h₂,← integral_div,← integral_sub (FreeWave.integrable hi x)
      hs]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [residual,Complex.ofReal_sub]
  rw [← add_mul,phases]
  ring

theorem inverse_norm (hg : Integrable g) (hi : Integrable (fun ξ => ‖g ξ‖^2)) :
    Integrable (fun x => ‖𝓕⁻ g x‖^2) ∧ (∫ x, ‖𝓕⁻ g x‖^2) = ∫ ξ, ‖g ξ‖^2 := by
  have h := plancherel_core hg.comp_neg
    ((memLp_two_iff_integrable_sq_norm hg.comp_neg.1).mpr hi.comp_neg)
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact ⟨h.1,h.2.trans (integral_neg_eq_self (fun ξ => ‖g ξ‖^2) volume)⟩

theorem spread_norm (hg : Integrable g) (hi : Integrable (fun ξ => ‖g ξ‖^2))
    (t : ℝ) (w : Euc d) :
    Integrable (fun x => ‖spread g t w x‖^2) ∧
    (∫ x, ‖spread g t w x‖^2) = ∫ ξ, residual t w ξ ^ 2 * ‖g ξ‖^2 := by
  have hc : Continuous (residual t w) := by unfold residual;fun_prop
  have hf : Integrable (fun ξ => (residual t w ξ : ℂ)*g ξ) := by
    apply hg.bdd_mul (c := 2) (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
    refine .of_forall fun ξ => ?_
    rw [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _)).trans_eq (by norm_num))
  have he (ξ) : ‖(residual t w ξ : ℂ)*g ξ‖^2 = residual t w ξ ^ 2 * ‖g ξ‖^2 := by
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hj : Integrable (fun ξ => ‖(residual t w ξ : ℂ)*g ξ‖^2) := by
    simp_rw [he]
    refine hi.bdd_mul (c := 4) (hc.pow 2).aestronglyMeasurable (.of_forall fun ξ => ?_)
    change ‖residual t w ξ ^ 2‖ ≤ 4
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact residual_bound _ _ _
  rw [spread_eq hg]
  simpa only [he] using inverse_norm hf hj

theorem translation {R : ℕ → ℝ} {w : ℕ → Euc d}
    (hR : Tendsto R atTop atTop) (hw : ∀ j, ‖w j‖ = 1)
    (t : ℝ) (hg : Integrable g) (hi : Integrable (fun ξ => ‖g ξ‖^2)) :
    Tendsto (fun j => ∫ x, ‖spread (fun ξ => g (ξ - R j • w j)) t (w j) x‖^2)
      atTop (𝓝 0) := by
  apply (carrier_limit hR hw t hi).congr'
  refine .of_forall fun j => ?_
  dsimp only
  rw [(spread_norm (hg.comp_sub_right _) (hi.comp_sub_right _) t _).2,
    ← integral_add_right_eq_self (fun ξ => residual t (w j) ξ ^ 2 *
      ‖g (ξ - R j • w j)‖^2) (R j • w j)]
  simp only [add_sub_cancel_right]

end Stacks.Packets
