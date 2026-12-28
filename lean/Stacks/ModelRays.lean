-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.CylinderRay
public import Stacks.EllRay

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Billiard Stacks.Polytope
namespace Stacks.Stretch

variable {d : ℕ} {U : Domain d} {T : Bounded.Op d} {a : Euc d} {f : Euc d → ℝ}

/-- For singular limits one null set of directions works for every
base point. For nonsingular limits the exceptional positions may depend
on direction, and the time of the nth reflection diverges. -/
def NoReturn (U : Domain d) (f : Euc d → ℝ) (T : Bounded.Op d) (a : Euc d) :=
  ((∃ w ≠ (0 : Euc d), T w = 0) ∧
    ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere,
      ∀ (x : Euc d) (t : ℝ), 0 < t → ¬ Travels T a f x ω.val t x) ∨
  ∃ A : Billiard.Shape d, A.toContinuousLinearMap = T ∧ U = ball d ∧
    ∀ ω : Direction d, ∀ᵐ x : Euc d ∂volume, x ∈ window T a U →
      (∀ (n : ℕ) (t : ℝ), 0 < t → ¬ Ray A (a + T x,ω.val) n t (a + T x,ω.val)) ∧
      Tendsto (fun N => ∑ n ∈ Finset.range N, Billiard.time A
        (site A ω.val (a + T x) (n+1))) atTop atTop

theorem Model.no_return (h : Model U f T a) (hd : 2 ≤ d) : NoReturn U f T a := by
  rcases h.kind with ⟨w,hw,he⟩|⟨hi,rfl⟩
  · exact .inl ⟨⟨w,hw,he⟩,cylinder a f he hw⟩
  let A := (LinearMap.linearEquivOfInjective T.toLinearMap hi rfl).toContinuousLinearEquiv
  refine .inr ⟨A,rfl,rfl,fun ω => ?_⟩
  have hv : ω.val ≠ 0 := Metric.ne_of_mem_sphere ω.property one_ne_zero
  filter_upwards [no_phase A hd a hv] with x hx hm
  have hh : a + T x ∈ Metric.ball (0 : Euc d) 1 := hm
  exact ⟨hx hh,no_accumulation A hv (by simpa using hh)⟩

end Stacks.Stretch
