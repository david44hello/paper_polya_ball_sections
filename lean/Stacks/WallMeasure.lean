-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallJoined
public import Stacks.EdgeModel

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.WallCos Stacks.Edges
open scoped ContDiff ENNReal
namespace Stacks.Polytope.Sample.Window
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} {Q : Sample P k R} {i : Fin Q.net.n}
  (A : Q.Window i)

def q (Q : Sample P k R) (i : Fin Q.net.n) := k * Q.radius i

def measured (Q : Sample P k R) (i : Fin Q.net.n) :=
  Q.spec.frequencies (Q.net.ψ i) (Q.radius i)

def reference := radial (weight A.F A.V A.W)

theorem q_pos (Q : Sample P k R) (i : Fin Q.net.n) : 0 < q Q i :=
  mul_pos Q.H.k_pos (Q.radius_pos i)

theorem measured_finite (Q : Sample P k R) (i : Fin Q.net.n) :
    measured Q i (Icc (-(q Q i)) (q Q i)) ≠ ⊤ := by
  rw [measured,q,Q.spec.frequency_mass _ Q.H.k_pos.le (Q.radius_pos i)]
  exact (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top).ne

theorem regular : ContDiff ℝ ∞ A.W ∧ HasCompactSupport A.W := by
  obtain ⟨_,_,h⟩ := normal_uniform d
  have ht := h _ _ Q.net Q.H.slow i A.F A.a
  exact ⟨ht.1,ht.2.1⟩

theorem plane : Continuous (weight A.F A.V A.W) ∧ ∀ ξ, 0 ≤ weight A.F A.V A.W ξ := by
  obtain ⟨hw,hs⟩ := A.regular
  refine ⟨weight_continuous _ _ hw.continuous hs,fun ξ => div_nonneg (sub_nonneg.mpr ?_)
    (by positivity)⟩
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hw.continuous.integrable_of_hasCompactSupport hs).integrableOn
    (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (A.W_nonneg t)]
  exact mul_le_of_le_one_right (A.W_nonneg t) (Real.abs_cos_le_one _)

theorem reference_finite : A.reference (Icc (-(q Q i)) (q Q i)) ≠ ⊤ := by
  rw [reference,radial_count A.plane.1 A.plane.2 (q_pos _ _)]
  exact ENNReal.ofReal_ne_top

def difference :=
  ((measured Q i).real (Icc (-(q Q i)) (q Q i)) -
    A.reference.real (Icc (-(q Q i)) (q Q i))) / (q Q i)^d

theorem corrected :
    |Q.patches.error i / (q Q i)^d - A.difference| ≤ penalty d * cost A.W / q Q i := by
  obtain ⟨hw,hs⟩ := A.regular
  have hd : 1 ≤ d := by have := Q.H.x.hd; omega
  have hr := reflection hd A.F (q_pos Q i) A.V hw hs
  have hm : (measured Q i).real (Icc (-(q Q i)) (q Q i)) =
      ∫ z, Q.net.ψ i z^2 ∂Q.spec.diagonal := by
    rw [measured,q,Q.spec.frequency_trace _ Q.H.k_pos.le (Q.radius_pos i)
      (Q.net.smooth i).continuous (Q.net.bound i),LocalCount.diagonal]
  have he : Q.patches.error i = (∫ z, Q.net.ψ i z^2 ∂Q.spec.diagonal) -
      Stretch.c (d+1) * (q Q i)^(d+1) * A.V + Stretch.c d / 4 * (q Q i)^d * A.W 0 := by
    change (∫ z, Q.net.ψ i z^2 ∂Q.spec.diagonal) - Stretch.c (d+1) * k^(d+1) *
      (∫ z in P.region, Q.net.ψ i z^2) + Stretch.c d / 4 * k^d *
      (∫ z, Q.net.ψ i z^2 ∂Q.μ) = _
    rw [A.bulk,A.surface hw.continuous,V,q,mul_pow,mul_pow]
    ring
  have hp := pow_pos (q_pos Q i) d
  rw [difference,hm,reference,radial_value A.plane.1 A.plane.2 (q_pos _ _),
    ← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,he]
  exact (le_of_eq (congrArg abs (by ring))).trans hr

end Stacks.Polytope.Sample.Window
