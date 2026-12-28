-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketWall

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Edges Stacks.Patch.Spectrum Stacks.Packets Metric Stacks.Edges.Band
open scoped RealInnerProductSpace
namespace Stacks.Polytope.Sample
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} (Q : Sample P k R) (i : Fin Q.net.n)
open Window

namespace Window
variable {Q i} (A : Q.Window i)

theorem envelope_integral (B : Edges.Band) {b q : ℝ} (hb : 0 < b) (hq : 0 < q) (hl : 1 ≤ b*q) :
    (∫ ξ : Euc (d+1), 2 * |B.K.envelope b q ‖ξ‖|) ≤ price B (d+1) b * q^d := by
  have hr := B.rapid_envelope hq hb hl
  have ha : 0 ≤ (2:ℝ) := by norm_num
  have hm := model_bound (H := fun _ : Euc (d+1) => 2) (Nat.succ_pos _) continuous_const
    (fun _ => (abs_of_nonneg ha).le) hr (B.K.envelope_nonneg _ _)
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (B.envelope_power hq hb hl (d+1-1)).2 (show 0 ≤ ((d+1:ℕ):ℝ) * unitBallVol (d+1) from
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)) ha
  simp only [abs_of_nonneg (B.K.envelope_nonneg _ _ _)]
  refine (hm.trans hh).trans_eq ?_
  unfold price
  rw [Nat.add_sub_cancel]
  ring

def ceiling (B : Edges.Band) (d : ℕ) (b : ℝ) :=
  2 * (price B (d+1) b / (2*π)^(d+1))

theorem ceiling_nonneg (B : Edges.Band) (d : ℕ) {b : ℝ} (hb : 0 < b) : 0 ≤ ceiling B d b :=
  mul_nonneg zero_le_two (div_nonneg (price_nonneg _ _ hb) (by positivity))

include A in
theorem uniform_diagonal (B : Edges.Band) {f : ℝ → ℝ} {a b : ℝ} (hb : 0 < b)
    (he : B.R*b = duration d) (hl : 1 ≤ b*q Q i)
    (H : Guard f a (B.guardProfile b) (B.R*b)) :
    ∀ᵐ x, ‖x‖ ≤ 41/8 → |normalized (Q.localSpec i) f (q Q i) x| ≤ ceiling B d b := by
  have hp := q_pos Q i
  have ht := B.envelope_test hb (q Q i)
  rw [he] at ht
  have hn := A.table_near ht (B.rapid_envelope hp hb hl)
  filter_upwards [guard_dominated (Q.localSpec i) H hp,hn] with x hx hy hu
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [normalized,← B.envelope_eq,Nat.add_sub_cancel,div_le_iff₀ (pow_pos hp _)]
  refine (hy hu).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (envelope_integral B hb hp hl) (by positivity)

end Window
end Stacks.Polytope.Sample
