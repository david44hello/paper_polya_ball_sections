-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeTests

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

namespace Stacks.Edges

open scoped ENNReal

def density (w : ℝ → ℝ) := volume.withDensity (fun s => ENNReal.ofReal (w s))

def Surround (w : ℝ → ℝ) (b k A : ℝ) (n : ℕ) : Prop :=
  ∀ s : ℝ, w s ≤ A * (1+|b*(s-k)|)^n ∧ w s ≤ A * (1+|b*(-s-k)|)^n

variable {b k A : ℝ} {w : ℝ → ℝ} {n : ℕ}

theorem dist_edge (hk : 0 < k) (hb : 0 < b) (hl : 1 ≤ b*k) (s : ℝ) :
    |s| ≤ k*(1+|b*(s-k)|) := by
  have ha := mul_le_mul_of_nonneg_right hl (abs_nonneg (s-k))
  have h := abs_sub_le s k 0
  rw [sub_zero,sub_zero,abs_of_pos hk] at h
  rw [abs_mul,abs_of_pos hb]
  linarith only [ha,h]

theorem surround (hk : 0 < k) (hb : 0 < b) (hl : 1 ≤ b*k) (ha : 0 ≤ A)
    (h : ∀ s, w s ≤ A * |s|^n) : Surround w b k (A*k^n) n := by
  have he (s : ℝ) : A * |s|^n ≤ A*k^n * (1+|b*(s-k)|)^n := by
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (dist_edge hk hb hl _) _) ha
  intro s
  exact ⟨(h s).trans (he s),(h s).trans (by simpa only [abs_neg] using he (-s))⟩

namespace Band
variable (B : Band)

def weight (n : ℕ) := ∫ s, B.major n s

theorem weight_nonneg (n : ℕ) : 0 ≤ B.weight n := integral_nonneg (B.major_nonneg _)

theorem envelope_weight (hb : 0 < b) (hw : Measurable w) (hp : ∀ s, 0 ≤ w s)
    (hc : Surround w b k A n) :
    Integrable (B.K.envelope b k) (density w) ∧
    (∫ s, B.K.envelope b k s ∂density w) ≤ 2 * (A / b) * B.weight n := by
  let g := fun s => A * B.major n (b*(s-k))
  have hg : Integrable g :=
    (((B.major_integrable n).comp_smul hb.ne').comp_sub_right k).const_mul _
  have he : (∫ s, g s) = A / b * B.weight n := by
    unfold g weight
    rw [integral_const_mul,integral_sub_right_eq_self (fun x => B.major n (b*x)),
      Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hb),smul_eq_mul,div_eq_mul_inv,mul_assoc]
  have he' : (∫ s, g s + g (-s)) = 2 * (A / b) * B.weight n := by
    rw [integral_add hg hg.comp_neg,integral_neg_eq_self,he]
    ring
  have hh (s) : w s * B.K.envelope b k s ≤ g s + g (-s) := by
    simp only [Kernel.envelope,g,major,mul_add,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (hc s).1 (B.K.guard_nonneg _))
      (mul_le_mul_of_nonneg_right (hc s).2 (B.K.guard_nonneg _))
  have hi : Integrable (fun s => w s * B.K.envelope b k s) := by
    refine (hg.add hg.comp_neg).mono' (hw.mul (B.envelope_test hb k).cont.measurable
      |>.aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp s) (B.K.envelope_nonneg _ _ _))]
    exact hh _
  have ht : ∀ᵐ s : ℝ, ENNReal.ofReal (w s) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  unfold density
  rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal ht,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal ht]
  simp only [smul_eq_mul,fun s => ENNReal.toReal_ofReal (hp s)]
  exact ⟨hi,(integral_mono hi (hg.add hg.comp_neg) hh).trans_eq he'⟩

end Band
end Stacks.Edges
