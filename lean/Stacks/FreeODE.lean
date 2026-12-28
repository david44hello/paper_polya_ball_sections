-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FreeTime

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

private theorem constant {a : ℝ} {u : ℝ → ℝ}
    (h : ∀ t, |t| < a → HasDerivAt u 0 t)
    {t : ℝ} (ht : |t| < a) : u t = u 0 := by
  have ha := (abs_nonneg _).trans_lt ht
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-a) a).isPreconnected
    (fun t h' => (h t (abs_lt.mpr h')).differentiableAt.differentiableWithinAt)
    (fun t h' => (h t (abs_lt.mpr h')).deriv) (abs_lt.mp ht) ⟨neg_lt_zero.mpr ha,ha⟩

theorem oscillator {a β : ℝ} {u v : ℝ → ℝ} (hv : v 0 = 0)
    (h₁ : ∀ t, |t| < a → HasDerivAt u (v t) t)
    (h₂ : ∀ t, |t| < a → HasDerivAt v (-β^2 * u t) t)
    {t : ℝ} (ht : |t| < a) :
    u t = Real.cos (β*t) * u 0 := by
  let y := fun s => u s - Real.cos (β*s) * u 0
  let z := fun s => v s + Real.sin (β*s) * β * u 0
  have hy (s) (hs : |s| < a) : HasDerivAt y (z s) s := by
    have h := (h₁ s hs).sub ((((hasDerivAt_id' s).const_mul β).cos).mul_const (u 0))
    convert h using 1
    unfold z;ring
  have hz (s) (hs : |s| < a) : HasDerivAt z (-β^2 * y s) s := by
    have h := (h₂ s hs).add (((((hasDerivAt_id' s).const_mul β).sin).mul_const β).mul_const (u 0))
    convert h using 1
    unfold y;ring
  let E := fun s => (β*y s)^2 + (z s)^2
  have hE (s) (hs : |s| < a) : HasDerivAt E 0 s := by
    have h := (((hy s hs).const_mul β).pow 2).add ((hz s hs).pow 2)
    convert h using 1
    ring
  have zero (s) (hs : |s| < a) : z s = 0 := by
    have hm := constant hE hs
    have he : E 0 = 0 := by simp [E,y,z,hv]
    rw [he] at hm
    exact sq_eq_zero_iff.mp (le_antisymm (by unfold E at hm; linarith [sq_nonneg (β*y s)])
      (sq_nonneg _))
  have h (s) (hs : |s| < a) : HasDerivAt y 0 s := by rw [← zero s hs];exact hy s hs
  have he := constant h ht
  have hy₀ : y 0 = 0 := by simp [y]
  exact sub_eq_zero.mp (he.trans hy₀)

end Stacks.FreeWave
