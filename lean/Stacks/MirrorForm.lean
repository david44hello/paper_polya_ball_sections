-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MirrorKernel

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Slabs Stacks.WallCos Stacks.Edges
open scoped ENNReal RealInnerProductSpace
namespace Stacks.Polytope.Sample.Window
variable {d M : ℕ} {P : Body (d+1) M} {k R : ℝ} {Q : Sample P k R} {i : Fin Q.net.n}
  (A : Q.Window i)

variable {T : ℝ} {f : ℝ → ℝ}

/-- One time interval works for every facet and inradius. -/
def duration (d : ℕ) := 1 / (16 * π * Real.sqrt (d+1))

theorem duration_pos (d : ℕ) : 0 < duration d := by unfold duration; positivity

theorem test_form {v : Euc (d+1) → ℝ} (hv : v ∈ testFunctions P.region)
    (hs : tsupport v ⊆ Metric.ball (Q.net.c i) (21/4*Q.radius i))
    (hf : Edges.Test f (duration d)) (hr : Rapid f) :
    (∑' j : ℕ, f (Q.radius i * Real.sqrt (dirichletEig0 P.region j)) *
      (l2Inner (Q.spec.φ j) v)^2) =
      ∫ p : Euc (d+1) × Euc (d+1), v p.1 * v p.2 *
        kernel (Q.radius i) A.depth A.ordinate f p := by
  let r := Q.radius i
  have hp : 0 < r := Q.radius_pos i
  let a := (r/4) / Real.sqrt (d+1)
  have ha : Real.sqrt (↑(d+1 : ℕ)) * a ≤ r/4 := by
    unfold a
    rw [Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
  have ht : 2*π*r*duration d < a := by
    unfold duration a
    field_simp
    linarith
  have hw := Body.solution Q.spec A.j hp (Q.net.mem i) A.wall ha hv hs
  have he := FreeWave.form_identity Q.spec (P.odd_test A.j hv) hv
    (P.odd_inside A.j hv) hw hp hf hr ht
  let K := kernel r A.depth A.ordinate f
  let g := fun p : Euc (d+1) × Euc (d+1) => v p.1 * v p.2 * K p
  have hc : Continuous K := kernel_cont Q.spec.dim A.depth_cont A.ordinate_cont _ hf.cont hr
  have hi : Integrable g := by
    have h := hv.1.continuous
    have compact : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hv.2.1.isCompact.prod hv.2.1.isCompact) ?_
      intro p h'
      have hn : v p.1 * v p.2 * K p ≠ 0 := h'
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hn)),
        subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn))⟩
    exact ((h.comp continuous_fst).mul (h.comp continuous_snd) |>.mul hc).integrable_of_hasCompactSupport
      compact
  refine he.trans ?_
  change _ = ∫ p, g p ∂volume.prod volume
  rw [integral_prod g hi]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change v x * FreeWave.filterWave _ _ (Q.radius i) x = _
  rw [A.filtered_value hv hf hr,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => (mul_assoc _ _ _).symm)

end Stacks.Polytope.Sample.Window
