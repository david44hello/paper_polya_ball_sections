-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.AbelKernel

@[expose] public section

noncomputable section
namespace Stacks.Abel

open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {g w : ℝ → ℝ} {a b z t : ℝ}

def restored (g : ℝ → ℝ) (s : ℝ) := g s * √s / √(1-s)

theorem restored_ae (he : ∀ᵐ s ∂volume.restrict (Ioo 0 1), √((1-s)/s) * w s = g s) :
    w =ᵐ[volume.restrict (Ioo 0 1)] restored g := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, he] with s hs h
  have hp := Real.sqrt_pos.mpr hs.1
  have hq := Real.sqrt_pos.mpr (sub_pos.mpr hs.2)
  rw [restored, ← h, Real.sqrt_div' _ hs.1.le]
  field_simp

theorem Density.restore (hw : Density w) :
    ∃ g : ℝ → ℝ, AntitoneOn g (Ioo 0 1) ∧ (∀ s, 0 ≤ g s) ∧
      w =ᵐ[volume.restrict (Ioo 0 1)] restored g := by
  obtain ⟨f, hf, he⟩ := hw.rep
  refine ⟨fun s => max (f s) 0, fun x hx y hy h => max_le_max (hf hx hy h) le_rfl,
    fun s => le_max_right _ _, ?_⟩
  apply restored_ae
  filter_upwards [he, hw.nonneg] with s h hn
  exact h.trans (max_eq_left (h ▸ mul_nonneg (Real.sqrt_nonneg _) hn)).symm

theorem shifted_mem (hz : z ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1-z)*t+z ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · exact add_pos (mul_pos (sub_pos.mpr hz.2) ht.1) hz.1
  · linarith [mul_lt_mul_of_pos_left ht.2 (sub_pos.mpr hz.2)]

/-- The affine substitution maps the moving support to a fixed interval. -/
def shifted (w : ℝ → ℝ) (z t : ℝ) := (1-z) * kernel w ((1-z)*t+z) z

theorem rate_shift (w : ℝ → ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
    rate w z = ∫ t in Ioo (0 : ℝ) 1, shifted w z t := by
  have he : (∫ s in Ioo z 1, kernel w s z) = rate w z := by
    symm
    unfold rate
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo_left hz.1.le)
    intro s hs
    have hs' : s ≤ z := le_of_not_gt fun h => hs.2 ⟨h, hs.1.2⟩
    simp [kernel, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hs')]
  rw [← he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.2.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  unfold shifted
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_add (fun s => kernel w s z), mul_zero,
    zero_add, mul_one, sub_add_cancel]

theorem shifted_integrable (hz : z ∈ Ioo (0 : ℝ) 1)
    (hi : IntegrableOn (fun s => kernel w s z) (Ioo 0 1)) :
    IntegrableOn (shifted w z) (Ioo 0 1) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hz.2.le).mpr
    (hi.mono_set (Ioo_subset_Ioo_left hz.1.le))
  have ha := (h.comp_add_right z).comp_mul_left (c := 1-z)
  rw [sub_self, zero_div, div_self (sub_pos.mpr hz.2).ne'] at ha
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (ha.const_mul _)

theorem shifted_restored (g : ℝ → ℝ) (hz : z ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    shifted (restored g) z t = g ((1-z)*t+z) / (2 * √(1-t) * √t) := by
  have hp := Real.sqrt_pos.mpr (shifted_mem hz ht).1
  have hq := sub_pos.mpr hz.2
  have hr := Real.sqrt_pos.mpr hq
  have hu := Real.sqrt_pos.mpr ht.1
  have hv := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  unfold shifted kernel restored
  rw [add_sub_cancel_right, show 1 - ((1-z)*t+z) = (1-z)*(1-t) by ring,
    Real.sqrt_mul hq.le, Real.sqrt_mul hq.le]
  field_simp
  rw [Real.sq_sqrt hq.le, mul_comm]

theorem rate_zero (w : ℝ → ℝ) (hz : 1 ≤ z) : rate w z = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  simp [kernel, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (hs.2.le.trans hz))]

/-- At a strictly positive argument, monotonicity bounds the numerator
by its leftmost value. The two inverse square roots separately dominate
the endpoint singularities. -/
theorem shifted_finite (hg : AntitoneOn g (Ioo 0 1)) (hn : ∀ s, 0 ≤ g s)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (shifted (restored g) z) (Ioo 0 1) := by
  let f := fun t => g ((1-z)*t+z) / (2 * √(1-t) * √t)
  have hi := (inv_sqrt_primitive 1).1
  have hj := hi.symm.comp_sub_left 1
  rw [sub_self, sub_zero] at hj
  have hb : IntegrableOn (fun t => g z * ((√t)⁻¹ + (√(1-t))⁻¹)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((hi.add hj).const_mul _)
  suffices hf : IntegrableOn f (Ioo 0 1) from
    hf.congr_fun (fun _ ht => (shifted_restored g hz ht).symm) measurableSet_Ioo
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioo] at hb ⊢
  have hg' : Antitone (fun t : Ioo (0 : ℝ) 1 => g ((1-z)*t.val+z)) := by
    intro t u htu
    exact hg (shifted_mem hz t.2) (shifted_mem hz u.2)
      (add_le_add (mul_le_mul_of_nonneg_left (show t.val ≤ u.val from htu)
        (sub_pos.mpr hz.2).le) le_rfl)
  apply hb.norm.mono'
  · exact (hg'.measurable.div (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    change ‖f t.val‖ ≤ ‖g z * ((√t.val)⁻¹ + (√(1-t.val))⁻¹)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f t.val from
      div_nonneg (hn _) (by positivity))]
    apply le_trans _ (le_abs_self _)
    have hp := Real.sqrt_pos.mpr t.2.1
    have hq := Real.sqrt_pos.mpr (sub_pos.mpr t.2.2)
    unfold f
    apply (div_le_div_of_nonneg_right
      (hg hz (shifted_mem hz t.2) (le_add_of_nonneg_left
        (mul_pos (sub_pos.mpr hz.2) t.2.1).le)) (by positivity)).trans
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (hn _)
    have hr : 1 ≤ √t.val + √(1-t.val) := by
      rw [← sq_le_sq₀ zero_le_one (by positivity)]
      nlinarith [Real.sq_sqrt t.2.1.le, Real.sq_sqrt (sub_pos.mpr t.2.2).le, mul_pos hp hq]
    field_simp
    linarith

theorem rate_le (hg : AntitoneOn g (Ioo 0 1)) (hn : ∀ s, 0 ≤ g s)
    (ha : 0 < a) (hab : a ≤ b) :
    rate (restored g) b ≤ rate (restored g) a := by
  rcases le_or_gt 1 b with hb | hb
  · rw [rate_zero _ hb]
    exact integral_nonneg fun s =>
      kernel_nonneg (w := restored g) (s := s)
        (div_nonneg (mul_nonneg (hn s) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) _
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hab.trans_lt hb⟩
  have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hab, hb⟩
  rw [rate_shift _ ha', rate_shift _ hb']
  apply integral_mono_ae (shifted_finite hg hn hb') (shifted_finite hg hn ha')
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [shifted_restored _ hb' ht, shifted_restored _ ha' ht]
    exact div_le_div_of_nonneg_right
      (hg (shifted_mem ha' ht) (shifted_mem hb' ht) (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_pos.mpr ht.2).le])) (by positivity)

/-- The negative derivative has a nonincreasing representative on the
open ray. The kernel at zero need not be integrable. -/
theorem Density.rate_antitone (hw : Density w) : AntitoneOn (rate w) (Ioi 0) := by
  obtain ⟨g, hg, hn, he⟩ := hw.restore
  have eq : rate w = rate (restored g) := by
    funext z
    apply integral_congr_ae
    filter_upwards [he] with s hs
    simp only [kernel, hs]
  rw [eq]
  exact fun _ ha _ _ hab => rate_le hg hn ha hab

/-- Convexity on the closed ray, with the actual value at zero and the
zero extension from one onwards. -/
theorem Density.convex (hw : Density w) : ConvexOn ℝ (Ici 0) (H w) := by
  apply convexOn_of_slope_mono_adjacent (convex_Ici _)
  intro a b c ha _ hab hbc
  change 0 ≤ a at ha
  have hb := ha.trans hab.le
  have hl := kernel_integrable hw.int hw.nonneg ha hab.le
  have hr := kernel_integrable hw.int hw.nonneg hb hbc.le
  have h₁ : IntegrableOn (rate w) (Ioo a b) := hl.integral_prod_right
  have h₂ : IntegrableOn (rate w) (Ioo b c) := hr.integral_prod_right
  let M := (H w b - H w c) / (c-b)
  have hm : ∀ᵐ u ∂volume.restrict (Ioo a b), M ≤ rate w u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    unfold M
    rw [div_le_iff₀ (sub_pos.mpr hbc), H_sub hw.int hw.nonneg hb hbc.le]
    have hc : IntegrableOn (fun _ => rate w u) (Ioo b c) :=
      integrableOn_const (by finiteness)
    have he : (∫ v in Ioo b c, rate w v) ≤
        ∫ _ in Ioo b c, rate w u := by
      apply integral_mono_ae h₂ hc
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      exact hw.rate_antitone (ha.trans_lt hu.1) (hb.trans_lt hv.1) (hu.2.trans hv.1).le
    rwa [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_pos.mpr hbc).le,
      smul_eq_mul, mul_comm] at he
  have hc : IntegrableOn (fun _ => M) (Ioo a b) := integrableOn_const (by finiteness)
  have he : M ≤ (H w a - H w b) / (b-a) := by
    rw [le_div_iff₀ (sub_pos.mpr hab), H_sub hw.int hw.nonneg ha hab.le, mul_comm]
    have h := integral_mono_ae hc h₁ hm
    rwa [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_pos.mpr hab).le,
      smul_eq_mul] at h
  unfold M at he
  simpa only [← neg_div, neg_sub] using neg_le_neg he

end Stacks.Abel
end
