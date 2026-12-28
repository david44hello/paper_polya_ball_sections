-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.GeneralWindow
public import Stacks.SmoothSides

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Stacks.Polytope Metric
open scoped ContDiff
namespace Stacks.Short
variable {d : ℕ} {D : Set (Euc d)} {U : ℕ → Set (Euc d)} {q : ℕ → ℝ}
    {σ : ℝ} {P : ℕ → Problem d σ}

/-- Convergence of defining functions at every order, together with
exclusion of extra boundary pieces on both sides. The limiting domain
need not have finite volume. -/
structure LocalWalls (U : ℕ → Set (Euc d)) (D : Set (Euc d)) where
  smooth : ∀ j, Stretch.Smooth (U j)
  op : IsOpen D
  F : ℕ → Euc d → ℝ
  f : Euc d → ℝ
  charts : ∀ j, ContDiff ℝ ∞ (F j)
  member : ∀ j x, x ∈ U j ↔ 0 < F j x
  limit : Stretch.Defines D f
  jets : ∀ (x : ℕ → Euc d) (c : Euc d), Tendsto x atTop (𝓝 c) →
    ∀ n, Jets.Through n x c F f
  sides : ∀ c, c ∉ frontier D →
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ∀ x ∈ closedBall c r, x ∈ U j ↔ c ∈ D

namespace Convergence

variable (H : Convergence P) (y : Euc d) {b : ℝ}

theorem frontier_iff (hb : 0 < b) (x : Euc d) :
    x ∈ frontier (H.region y b) ↔ H.a + H.T (y+b • x) ∈ frontier H.V := by
  let g (u : Euc d) := H.a + H.T (y+b • u)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  refine ⟨fun hx => hg.continuous.frontier_preimage_subset _ hx,fun hx => ?_⟩
  have h₀ : H.f (g x) = 0 := Slabs.zero_on_frontier H.defines hx
  have h₁ (u) : u ∈ H.region y b ↔ 0 < H.f (g u) := by
    change g u ∈ H.V ↔ _
    rw [H.defines.2.1]
    rfl
  refine ⟨?_,fun h => h₀.not_gt ((h₁ x).mp (interior_subset h))⟩
  by_contra hh
  have hm : IsLocalMax (H.f ∘ g) x := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hh] with u hu
    change H.f (g u) ≤ H.f (g x)
    rw [h₀]
    exact le_of_not_gt fun h => hu (subset_closure ((h₁ u).mpr h))
  exact H.regular y hb hx (hm.hasFDerivAt_eq_zero
    ((H.defines.1.comp hg).differentiable (by simp) x).hasFDerivAt)

theorem local_walls {φ : ℕ → ℕ} (hφ : StrictMono φ) (hb : 0 < b)
    (hy : Tendsto (H.offset ∘ φ) atTop (𝓝 y)) (hr : Tendsto (H.ratio ∘ φ) atTop (𝓝 b))
    (hs : ∀ j, Stretch.Smooth (P j).domainInUnits) :
    Nonempty (LocalWalls (fun j => (P (φ j)).domainInUnits) (H.region y b)) := by
  let G := fun j u => H.view (φ j) (H.offset (φ j) + H.ratio (φ j) • u)
  let g := fun u => H.a + H.T (y+b • u)
  have hG j : ContDiff ℝ ∞ (G j) := (H.charts _).comp (by fun_prop)
  have hg : ContDiff ℝ ∞ g := by unfold g;fun_prop
  refine ⟨⟨fun j => hs (φ j),H.region_open y b,fun j => H.f ∘ G j,H.f ∘ g,
    fun j => H.defines.1.comp (hG j),?_,⟨H.defines.1.comp hg,?_,?_⟩,?_,?_⟩⟩
  · intro j u
    rw [← H.view_mem_iff,H.defines.2.1]
    rfl
  · ext u
    change g u ∈ H.V ↔ _
    rw [H.defines.2.1]
    rfl
  · intro u hu
    exact H.regular y hb ((H.frontier_iff y hb u).mp hu)
  · intro x c hx n
    have hi : Jets.Through n x c G g := H.recentered_jets hφ hy hr hx n
    exact (Jets.Through.fixed hi.value H.defines.1).comp hi hG hg
      (fun _ _ => H.defines.1.contDiffAt) (fun _ => H.defines.1.contDiffAt)
  intro c hc
  exact H.local_sides hφ hb hy hr c (mt (H.frontier_iff y hb c).mpr hc)

end Convergence
end Stacks.Short
