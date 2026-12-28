-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.AbelPowers

@[expose] public section

noncomputable section
namespace Stacks.Abel

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Powers

variable {s a q β γ : ℝ}

def branch (a q y : ℝ) := (1-y^a)^q

def radius (β γ y : ℝ) := (1-|y|^β)^γ

theorem branch_mem (ha : 0 < a) (hq : 0 < q) (hs : s ∈ Ioo (0 : ℝ) 1) :
    branch a q s ∈ Ioo (0 : ℝ) 1 := by
  have hp := complement_pos ha hs
  exact ⟨Real.rpow_pos_of_pos hp _,
    Real.rpow_lt_one hp.le (sub_lt_self _ (Real.rpow_pos_of_pos hs.1 _)) hq⟩

theorem branch_inverse (ha : 0 < a) (hq : 0 < q) (hs : s ∈ Ioo (0 : ℝ) 1) :
    branch q⁻¹ a⁻¹ (branch a q s) = s := by
  unfold branch
  rw [Real.rpow_rpow_inv (complement_pos ha hs).le hq.ne', sub_sub_cancel,
    Real.rpow_rpow_inv hs.1.le ha.ne']

theorem branch_antitone (ha : 0 < a) (hq : 0 < q) :
    AntitoneOn (branch a q) (Ioo 0 1) := by
  intro x hx y hy hxy
  exact Real.rpow_le_rpow (complement_pos ha hy).le
    (sub_le_sub_left (Real.rpow_le_rpow hx.1.le hxy ha.le) _) hq.le

theorem branch_deriv (ha : 0 < a) (hs : s ∈ Ioo (0 : ℝ) 1) (q : ℝ) :
    HasDerivAt (branch a q) (-jacobian a q s) s := by
  have h := (hasDerivAt_id' s).rpow_const (p := a) (.inl hs.1.ne')
  convert (h.const_sub 1).rpow_const (p := q) (.inl (complement_pos ha hs).ne') using 1
  · rfl
  unfold jacobian
  ring

theorem radius_sq (hβ : 0 < β) (γ : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (radius β γ s)^2 = branch β (2*γ) s := by
  unfold radius branch
  rw [abs_of_pos hs.1, ← Real.rpow_mul_natCast (complement_pos hβ hs).le, Nat.cast_ofNat,
    mul_comm γ]

/-- Invert the radius squared on the positive half of the height range. -/
theorem preimage_eq (hβ : 0 < β) (hγ : 0 < γ) (A : Set ℝ) :
    (fun y => (radius β γ y)^2) ⁻¹' A ∩ Ioo 0 1 =
      branch (2*γ)⁻¹ β⁻¹ '' (A ∩ Ioo 0 1) := by
  have ht : 0 < 2*γ := by positivity
  ext y
  constructor
  · rintro ⟨hy, hy'⟩
    rw [mem_preimage, radius_sq hβ γ hy'] at hy
    exact ⟨_, ⟨hy, branch_mem hβ ht hy'⟩, branch_inverse hβ ht hy'⟩
  · rintro ⟨s, ⟨hs, hs'⟩, rfl⟩
    have hy := branch_mem (inv_pos.mpr ht) (inv_pos.mpr hβ) hs'
    refine ⟨?_, hy⟩
    have he := branch_inverse (inv_pos.mpr ht) (inv_pos.mpr hβ) hs'
    rw [inv_inv, inv_inv] at he
    rw [mem_preimage, radius_sq hβ γ hy, he]
    exact hs

theorem one_side (hβ : 0 < β) (hγ : 0 < γ) {A : Set ℝ} (hA : MeasurableSet A) :
    volume ((fun y => (radius β γ y)^2) ⁻¹' A ∩ Ioo 0 1) =
      ∫⁻ s in A ∩ Ioo 0 1, ENNReal.ofReal (jacobian (2*γ)⁻¹ β⁻¹ s) := by
  have ht : 0 < (2*γ)⁻¹ := by positivity
  have h := lintegral_deriv_eq_volume_image_of_antitoneOn (hA.inter measurableSet_Ioo)
    (f' := fun s => -jacobian (2*γ)⁻¹ β⁻¹ s)
    (fun s hs => (branch_deriv ht hs.2 β⁻¹).hasDerivWithinAt)
    ((branch_antitone ht (inv_pos.mpr hβ)).mono inter_subset_right)
  rw [preimage_eq hβ hγ A, ← h]
  simp only [neg_neg]

theorem even_volume {f : ℝ → ℝ} (hm : Measurable f) (he : ∀ y, f (-y) = f y)
    {A : Set ℝ} (hA : MeasurableSet A) :
    volume (f ⁻¹' A ∩ Ioo (-1) 1) =
      volume (f ⁻¹' A ∩ Ioo 0 1) + volume (f ⁻¹' A ∩ Ioo 0 1) := by
  let U := f ⁻¹' A ∩ Ioo 0 1
  let W := (fun x : ℝ => (-1 : ℝ) • x) ⁻¹' U
  have hw : volume W = volume U := by
    unfold W
    rw [Measure.addHaar_preimage_smul _ (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have hw' : W = f ⁻¹' A ∩ Ioo (-1) 0 := by
    ext x
    simp [W, U, he, neg_lt]
  have hd : Disjoint W U := by
    rw [hw']
    exact disjoint_left.mpr fun _ h₁ h₂ => h₁.2.2.not_ge h₂.2.1.le
  have hae : f ⁻¹' A ∩ Ioo (-1) 1 =ᵐ[volume] W ∪ U := by
    rw [hw']
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
    simp only [U, mem_inter_iff, mem_union, mem_Ioo, mem_preimage]
    rcases lt_or_gt_of_ne hx with hx | hx <;> grind
  rw [measure_congr hae, measure_union hd ((hm hA).inter measurableSet_Ioo), hw]

/-- The distributional identity includes the full interval of heights.
The omitted midpoint has measure zero. -/
theorem map_radius (hβ : 0 < β) (hγ : 0 < γ) :
    (volume.restrict (Ioo (-1 : ℝ) 1)).map (fun y => (radius β γ y)^2) =
      (volume.restrict (Ioo 0 1)).withDensity
        (fun s => ENNReal.ofReal (density (2*γ)⁻¹ β⁻¹ s)) := by
  have hm : Measurable (fun y => (radius β γ y)^2) := by unfold radius; fun_prop
  have he (y : ℝ) : (radius β γ (-y))^2 = (radius β γ y)^2 := by simp [radius]
  ext A hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), even_volume hm he hA,
    one_side hβ hγ hA, withDensity_apply _ hA, Measure.restrict_restrict hA]
  rw [← lintegral_add_left (f := fun s => ENNReal.ofReal (jacobian (2*γ)⁻¹ β⁻¹ s))
    (by unfold jacobian; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hA.inter measurableSet_Ioo)] with s hs
  have hp := (jacobian_pos (show 0 < (2*γ)⁻¹ by positivity) (inv_pos.mpr hβ) hs.2).le
  simp only [density, two_mul (jacobian _ _ _), ENNReal.ofReal_add hp hp]

/-- The power-profile criterion in the remark after Proposition A6.1.
This verifies the radius law, independently of any smoothness of the domain. -/
theorem law (hβ : 1 ≤ β) (hβ' : β ≤ 2) (hγ : 1/3 ≤ γ) :
    Law (volume.restrict (Ioo (-1 : ℝ) 1)) (radius β γ) (density (2*γ)⁻¹ β⁻¹) := by
  have hb : 0 < β := by linarith
  have hc : 0 < γ := by linarith
  have ht : 0 < (2*γ)⁻¹ := by positivity
  have ht' : (2*γ)⁻¹ ≤ 3/2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hq : 1/2 ≤ β⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hb hβ'
  refine Law.of_map (by unfold radius; fun_prop) ?_
    (by unfold density jacobian; fun_prop) ?_ (map_radius hb hc)
    (weighted_antitone ht ht' hq) (Eventually.of_forall fun _ => rfl)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one (abs_nonneg y)
      (abs_lt.mpr hy) hb)) γ
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (mul_pos two_pos (jacobian_pos ht (inv_pos.mpr hb) hs)).le

end Powers

end Stacks.Abel
end
