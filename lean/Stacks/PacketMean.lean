-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketInside
public import Stacks.PacketBumps

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
namespace Stacks.Packets
variable {d : ℕ} {V : ℕ → Euc d → ℝ} {r : ℕ → ℝ} {h ψ : ℕ → Euc d → ℝ} {B K R : ℝ}

theorem focus_exists (d : ℕ) : ∃ r V, @Focus d r V := by
  obtain ⟨r,V,hp,hs,ht,hh,hn⟩ := bumps d
  exact ⟨r,V,hp,hs,ht,hh,hn⟩

theorem Focus.average_le (H : Focus r V) {u : Euc d → ℝ} (hu : ∀ᵐ x, |u x| ≤ B)
    (n : ℕ) (c : Euc d) : |average (V n) u c| ≤ B := by
  have hv := spot_test c (H.test n)
  have hi : MemLp (spot c (V n)) 2 := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  rw [average,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.integrable_sq.mul_const B) ?_).trans_eq ?_
  · filter_upwards [hu] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  rw [integral_mul_const,H.mass,one_mul]

def LocalZero (V : ℕ → Euc d → ℝ) (h : ℕ → Euc d → ℝ) (R : ℝ) :=
  ∀ᵐ c ∂volume.restrict (closedBall (0 : Euc d) R),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ j in atTop, |average (V n) (h j) c| ≤ ε

theorem LocalZero.global (H : LocalZero V h R) (hV : Focus r V)
    (hb : ∀ᶠ j in atTop, Integrable (h j) ∧ ∀ᵐ x, |h j x| ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      (∫ c in closedBall (0 : Euc d) R, |average (V n) (h j) c|) ≤ ε := by
  let μ := (volume : Measure (Euc d)).restrict (closedBall 0 R)
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact isBounded_closedBall.measure_lt_top⟩
  refine double_limit (μ := μ) (F := fun n j => average (V n) (h j)) ?_ (A := B) ?_ H
  · refine .of_forall fun n => ⟨B,?_⟩
    filter_upwards [hb] with j hj
    exact ⟨(spatial_aestronglyMeasurable (hV.test n) hj.1).restrict,
      .of_forall (hV.average_le hj.2 n)⟩
  exact .of_forall fun n => .of_forall fun c => hb.mono fun j hj => hV.average_le hj.2 n c

theorem bound_average (hV : Focus r V) {u χ : Euc d → ℝ} (hi : Integrable u)
    (hc : tsupport χ ⊆ closedBall 0 R) (hb : ∀ c, |χ c| ≤ 1) (n : ℕ) :
    |∫ c, χ c * average (V n) u c| ≤ ∫ c in closedBall (0 : Euc d) R, |average (V n) u c| := by
  have hv := hV.test n
  obtain ⟨C,hC⟩ := hv.2.1.exists_bound_of_continuous hv.1.continuous
  have he : ∀ c, |average (V n) u c| ≤ C^2 * ∫ x, |u x| := by
    intro c
    rw [average,← Real.norm_eq_abs,← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.abs.const_mul _) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_pow,sq_abs]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simpa only [spot,Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (hC (x-c)) 2
  have hm : IntegrableOn (fun c => |average (V n) u c|) (closedBall (0 : Euc d) R) := by
    refine (integrableOn_const (C := C^2 * ∫ x, |u x|) (isCompact_closedBall _ _).measure_lt_top.ne).mono'
      (spatial_aestronglyMeasurable hv hi).aemeasurable.abs.aestronglyMeasurable.restrict (.of_forall fun c => ?_)
    rw [Real.norm_eq_abs,abs_abs]
    exact he c
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : Euc d) R)
    (f := fun c => χ c * average (V n) u c)
    (fun c h => by rw [image_eq_zero_of_notMem_tsupport (fun x => h (hc x)),zero_mul]),
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hm (.of_forall fun c => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb c)

end Stacks.Packets
