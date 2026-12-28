-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WindowUniform
public import Stacks.PolyWindows

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Stretch
variable {d : ℕ} {σ L G C : ℝ} {U B : Set (Euc d)} {f : Euc d → ℝ} {a z : Euc d}

theorem Collar.floor (H : Collar U f B L) (hs : 0 < σ) (hl : 20 * σ * (1+L) ≤ 1)
    (ha : a ∈ closure U) (hz : z ∈ frontier U)
    (hd : dist z a ≤ 6 * σ * gauge f a) :
    gauge f a / 4 ≤ ‖fderiv ℝ f z‖ := by
  have hL := H.nonneg
  have hp := gauge_pos H.defines ha
  have ht := (H.variation a ha z (H.includes hz.1)).trans (mul_le_mul
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hL)) hd dist_nonneg (by positivity))
  rw [Slabs.zero_on_frontier H.defines hz,zero_sub,abs_neg,abs_of_nonneg (side H.defines ha)] at ht
  have h₁ : L * (6*σ*gauge f a) ≤ 3/10 * gauge f a := by
    linarith [mul_le_mul_of_nonneg_right (show 6 * σ * L ≤ 3/10 by linarith) hp.le]
  have h₂ : 6 * σ ≤ 3/10 := by linarith [mul_nonneg hs.le hL]
  have h₃ : gauge f a + L * (6*σ*gauge f a) ≤ 13/10 * gauge f a := by linarith
  have h₄ := ht.trans (mul_le_mul h₃ (mul_le_mul_of_nonneg_right h₂ hp.le)
    (by positivity) (by positivity))
  have h₅ : 3/4 * gauge f a ≤ ‖fderiv ℝ f a‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [gauge_sq H.defines ha,h₄,sq_nonneg (gauge f a)]
  have he := (H.lip _ (H.includes hz.1) _ (H.includes ha)).trans
    ((mul_le_mul_of_nonneg_left hd H.nonneg).trans h₁)
  rw [norm_sub_rev] at he
  linarith [norm_sub_norm_le (fderiv ℝ f a) (fderiv ℝ f z)]

namespace Grid
variable {x : Test d} (Q : Grid x L G C σ)

def point (i : Fin Q.frame.net.n) (z : Euc d) := Q.frame.net.c i + Q.frame.radius i • z

theorem side (i : Fin Q.frame.net.n) (z : Euc d) :
    Q.point i z ∈ x.D ↔ 0 < Q.scaled i z := by
  have he := (x.pull_defines Q.data.collar.defines).2.1
  rw [Q.scaled_eq]
  dsimp only
  rw [mul_pos_iff_of_pos_left (inv_pos.mpr (sq_pos_of_pos (Q.frame.radius_pos i)))]
  exact Set.ext_iff.mp he _

theorem gradient_bound (i : Fin Q.frame.net.n) {z : Euc d} (hz : ‖z‖ ≤ 6*σ)
    (hw : Q.point i z ∈ frontier x.D) :
    1/4 ≤ ‖fderiv ℝ (Q.scaled i) z‖ := by
  have hr := Q.frame.radius_pos i
  rw [Q.derivative,le_div_iff₀ hr]
  have h := (x.pull_collar Q.data.collar).floor Q.size.pos Q.size.small
    (Q.frame.net.mem i) hw
  rw [← Q.radius_eq] at h
  have h' : dist (Q.point i z) (Q.frame.net.c i) ≤ 6 * σ * Q.frame.radius i := by
    rw [point,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hz hr.le
  exact le_trans (by linarith : (1:ℝ)/4 * Q.frame.radius i ≤ Q.frame.radius i / 4) (h h')

end Grid
end Stacks.Stretch
