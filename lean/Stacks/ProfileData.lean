-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.ProfileCore
public import Stacks.ProfileWeight
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal ComplexConjugate FourierTransform
namespace Stacks.Radial
open Stationary
variable {R : ℝ} {s m : ℕ} {F G : ℂ → ℂ}


structure Data (R : ℝ) (s : ℕ) (F G : ℂ → ℂ) : Prop where
  entireF : Differentiable ℂ F
  entireG : Differentiable ℂ G
  realF : ∀ r : ℝ, (F r).im = 0
  realG : ∀ r : ℝ, (G r).im = 0
  growth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
    ‖F (z^2)‖ ≤ C * Real.exp (R * |z.im|) ∧ ‖G (z^2)‖ ≤ C * Real.exp (R * |z.im|)
  finite : IntegrableOn (energy s F G) (Ioi 0)

variable (h : Data R s F G)

theorem growth (hr : 0 < R) (h : Data R s F G) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ,
      ‖combinedProfile F G w‖ ≤ C * (1 + ‖w‖) * Real.exp (R * |w.re|) := by
  obtain ⟨C,hc,hg⟩ := h.growth
  refine ⟨C,hc,fun w => ?_⟩
  let z := (1-w^2)^((2:ℕ)⁻¹:ℂ)
  have he : z^2 = 1-w^2 := Complex.cpow_nat_inv_pow _ two_ne_zero
  have hh := abs_im_le_abs_re_of_sq_eq_one_sub_sq he
  have ht : C * Real.exp (R * |z.im|) ≤ C * Real.exp (R * |w.re|) := by gcongr
  rw [combinedProfile,← he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add ((hg z).2.trans ht)
    (mul_le_mul_of_nonneg_left ((hg z).1.trans ht) (norm_nonneg w))).trans_eq ?_
  ring

theorem weighted (h : Data R s F G) :
    Integrable (fun x : ℝ => (1+|x|)^s * ‖value F G x‖^2) := by
  let f := fun x : ℝ => (1+|x|)^s * ‖value F G x‖^2
  have hc : Continuous f := by
    have he := (differentiable_combinedProfile h.entireF h.entireG).continuous
    unfold f value
    fun_prop
  have hpos : IntegrableOn f (Ioi 1) := by
    refine ((change_height h.finite).const_mul ((2:ℝ)^s*4)).mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ f x by unfold f; positivity)]
    exact comparison s F G hx
  have hneg : IntegrableOn f (Iio (-1)) := by
    have hb := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Ioi 1)
    have hpre : ((fun x : ℝ => -x) ⁻¹' Ioi (1:ℝ)) = Iio (-1) := by
      ext x; simp
    have he : f ∘ Neg.neg = f := by
      funext x
      simp [f,symmetry h.realF h.realG]
    rw [hpre,he] at hb
    exact hb.mpr hpos
  have hu : Iio (-1:ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 = univ := by
    ext x; simp only [mem_union,mem_Icc,mem_Iio,mem_Ioi,mem_univ,iff_true]; grind
  apply integrableOn_univ.mp
  rw [← hu]
  exact (hneg.union hc.continuousOn.integrableOn_Icc).union hpos

def boundary (P : ℂ → ℂ) (k : ℝ) := P ((-2 * Real.pi * k : ℝ) * Complex.I)

theorem hermitian (h : Data R s F G) (k : ℝ) :
    boundary (combinedProfile F G) (-k) = conj (boundary (combinedProfile F G) k) := by
  change value F G (-2*π*(-k)) = conj (value F G (-2*π*k))
  rw [mul_neg,symmetry h.realF h.realG]

theorem weighted_boundary (h : Data R s F G) :
    Integrable (fun k : ℝ => (1+|k|)^s * ‖boundary (combinedProfile F G) k‖^2) := by
  have hc := (differentiable_combinedProfile h.entireF h.entireG).continuous
  refine ((weighted h).comp_smul (show (-2*π:ℝ) ≠ 0 by have := pi_pos; positivity)).mono' ?_ ?_
  · unfold boundary
    fun_prop
  refine ae_of_all _ fun k => ?_
  rw [Real.norm_of_nonneg (by positivity),smul_eq_mul]
  change (1+|k|)^s * ‖value F G (-2*π*k)‖^2 ≤ _
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (sq_nonneg _)
  rw [abs_mul,abs_of_neg (show -2*π < 0 by have := pi_pos; linarith)]
  linarith only [le_mul_of_one_le_left (abs_nonneg k)
    (show 1 ≤ -(-2 * π) by linarith [pi_gt_three])]

end Stacks.Radial
