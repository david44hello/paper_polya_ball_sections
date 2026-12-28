-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeProfiles
public import Stacks.WaveTest

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Real Stacks.FreeWave
open scoped FourierTransform

namespace Stacks.Edges.Profile
variable {F : ℝ → ℝ} {R : ℝ}
open Band

theorem integrable (h : Profile F R) : Integrable F := by simpa using h.rapid 0

theorem test (h : Profile F R) (q : ℝ) : Test (edges F q) R := by
  have hi := h.integrable.comp_sub_right q
  have hl : Limited (fun s => F (-s-q)) R := by
    simpa using h.limited.left_edge zero_lt_one q
  have hc : Continuous (fun s => F (s-q)) := h.cont.comp (continuous_id.sub continuous_const)
  refine ⟨hc.add (hc.comp continuous_neg),fun x => ?_,hi.add hi.comp_neg,
    (h.limited.translate q).add hl hi hi.comp_neg⟩
  simp [edges,add_comm]

theorem translated (h : Profile F R) (q : ℝ) : Rapid (fun s => F (s-q)) := by
  intro n
  have hi := ((h.rapid n).abs.add (h.integrable.abs.const_mul (|q|^n))).const_mul ((2:ℝ)^(n-1))
  have hc : Continuous (fun s => |s|^n * F (s-q)) :=
    (continuous_abs.pow _).mul (h.cont.comp (continuous_id.sub continuous_const))
  refine (hi.comp_sub_right q).mono' hc.aestronglyMeasurable (.of_forall fun x => ?_)
  have hl : |x| ≤ |x-q| + |q| := by simpa using abs_add_le (x-q) q
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_pow,abs_abs]
  exact (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (abs_nonneg _) hl n).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) n)) (abs_nonneg _)).trans_eq (by ring)

theorem edge_rapid (h : Profile F R) (q : ℝ) : Rapid (edges F q) := by
  intro n
  have hi := h.translated q n
  unfold edges
  simp_rw [mul_add]
  exact hi.add (by simpa only [abs_neg] using hi.comp_neg)

/-- The time window and the bound on the cosine amplitude are both
independent of the location of the two edges. -/
theorem time_bound (h : Profile F R) (q t : ℝ) :
    |weight (edges F q) t| ≤ 2 * ∫ s, |F s| := by
  apply (Complex.abs_re_le_norm _).trans
  refine (Real.norm_fourier_le_integral_norm (fun x => (edges F q x : ℂ)) t).trans ?_
  have hi := h.integrable.comp_sub_right q
  have hb : Integrable (fun x => |F (x-q)| + |F (-x-q)|) := hi.abs.add hi.comp_neg.abs
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hb
    (.of_forall fun x => ?_)).trans_eq ?_
  · dsimp only
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_add_le _ _
  rw [integral_add hi.abs hi.comp_neg.abs,integral_neg_eq_self (fun x => |F (x-q)|),
    integral_sub_right_eq_self (fun x => |F x|),two_mul]

theorem inversion (h : Profile F R) (q s : ℝ) :
    (∫ t, weight (edges F q) t * Real.cos (2*π*t*s)) = edges F q s :=
  reconstruct (h.test q) (h.edge_rapid q) s

end Stacks.Edges.Profile
