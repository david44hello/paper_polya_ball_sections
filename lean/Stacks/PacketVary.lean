-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketTranslation

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {g : Euc d → ℂ}

theorem spread_shift (hg : Integrable g) (hi : Integrable (fun ξ => ‖g ξ‖^2))
    (t : ℝ) (w u : Euc d) :
    (∫ x, ‖spread (fun ξ => g (ξ-u)) t w x‖^2) =
      ∫ ξ, residual t w (ξ+u)^2 * ‖g ξ‖^2 := by
  rw [(spread_norm (hg.comp_sub_right u) (hi.comp_sub_right u) t w).2,
    ← integral_add_right_eq_self (fun ξ => residual t w ξ ^ 2 * ‖g (ξ-u)‖^2) u]
  simp only [add_sub_cancel_right]

theorem carrier_int {g : Euc d → ℂ} (hi : Integrable (fun ξ => ‖g ξ‖^2))
    (t : ℝ) (w u : Euc d) :
    Integrable (fun ξ => residual t w (ξ+u)^2 * ‖g ξ‖^2) := by
  have hc : Continuous (fun ξ => residual t w (ξ+u)^2) := by unfold residual;fun_prop
  apply hi.bdd_mul (c := 4) hc.aestronglyMeasurable
  refine .of_forall fun ξ => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact residual_bound _ _ _

theorem varying {R : ℕ → ℝ} {w : ℕ → Euc d} (hR : Tendsto R atTop atTop)
    (hw : ∀ j, ‖w j‖ = 1) (t : ℝ)
    {G : ℕ → Euc d → ℂ} (hG : ∀ j, Integrable (G j))
    (hi : ∀ j, Integrable (fun ξ => ‖G j ξ‖^2))
    (hg : Integrable (fun ξ => ‖g ξ‖^2))
    (hd : ∀ j, Integrable (fun ξ => ‖G j ξ - g ξ‖^2))
    (ht : Tendsto (fun j => ∫ ξ, ‖G j ξ - g ξ‖^2) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ‖spread (fun ξ => G j (ξ - R j • w j)) t (w j) x‖^2)
      atTop (𝓝 0) := by
  have hh := ((carrier_limit hR hw t hg).const_mul 2).add (ht.const_mul 8)
  simp only [mul_zero,add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · exact fun j => integral_nonneg fun _ => sq_nonneg _
  intro j
  have hj := (carrier_int hg t (w j) (R j • w j)).const_mul 2
  dsimp only
  rw [spread_shift (hG j) (hi j),← integral_const_mul,← integral_const_mul,
    ← integral_add hj ((hd j).const_mul 8)]
  apply integral_mono (carrier_int (hi j) t (w j) _) (hj.add ((hd j).const_mul 8))
  intro ξ
  let A := residual t (w j) (ξ+R j • w j)
  have h : ‖G j ξ‖^2 ≤ 2 * (‖g ξ‖^2 + ‖G j ξ - g ξ‖^2) := by
    have hle : ‖G j ξ‖ ≤ ‖G j ξ - g ξ‖ + ‖g ξ‖ := norm_le_norm_sub_add _ _
    have h₀ := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith only [h₀,sq_nonneg (‖G j ξ - g ξ‖ - ‖g ξ‖)]
  have hm : A^2 ≤ 4 := residual_bound _ _ _
  change A^2 * ‖G j ξ‖^2 ≤ 2 * (A^2 * ‖g ξ‖^2) + 8 * ‖G j ξ - g ξ‖^2
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg A),
    mul_le_mul_of_nonneg_right hm (sq_nonneg ‖G j ξ - g ξ‖)]

end Stacks.Packets
