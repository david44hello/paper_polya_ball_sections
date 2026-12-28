-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketTest
public import Stacks.PacketAverage

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Edges Stacks.Packets Metric Stacks.Edges.Band
open scoped RealInnerProductSpace
namespace Stacks.Polytope.Sample
open Window
variable {d M : ℕ} {P : ℕ → Body (d+1) M} {k R : ℕ → ℝ}
    {Q : ∀ j, Sample (P j) (k j) (R j)} {i : ∀ j, Fin (Q j).net.n}
    (A : ∀ j, (Q j).Window (i j)) {f : ℝ → ℝ} {a b : ℝ}

theorem uniform_tests (hd : 1 ≤ d) (Q : ∀ j, Sample (P j) (k j) (R j))
    (i : ∀ j, Fin (Q j).net.n) : Tests (fun j => (Q j).factorTest (i j)) 5 := by
  refine ⟨fun j => ((Q j).test_smooth (i j)).continuous.pow 2,
    fun j => (Q j).factor_le _,fun j => (Q j).factor_support _,?_⟩
  obtain ⟨C,hC⟩ := uniform (d+1) M (by omega) 1
  refine ⟨2 * max C 0,by positivity,fun j =>
    (Q j).test_lip (i j) (le_max_right _ _) (fun z hz => ?_)⟩
  exact (hC _ _ _ (Q j) (i j) z hz).trans (le_max_left _ _)

theorem mass_limit (hd : 1 ≤ d) (H : Paths (fun j => (Q j).table (i j)))
    (hQ : Tendsto (fun j => q (Q j) (i j)) atTop atTop)
    (B : Edges.Band) (hb : 0 < b) (he : B.R*b = duration d)
    (hg : Guard f a (B.guardProfile b) (B.R*b)) (hf : Shortenable f a) :
    Tendsto (fun j => (∫ s, edges f (q (Q j) (i j)) s ∂measured (Q j) (i j)) /
      (q (Q j) (i j))^d - (A j).V * coefficient (d+1) f) atTop (𝓝 0) := by
  have h := H.bulk (fun j => (Q j).localSpec (i j)) hf hQ (uniform_tests hd Q i)
    (ceiling_nonneg B d hb) ((hQ.const_mul_atTop hb).eventually (eventually_ge_atTop 1)
      |>.mono fun j hj => (A j).uniform_diagonal B hb he hj hg)
  refine h.congr' (.of_forall fun j => ?_)
  dsimp only
  rw [(A j).table_bulk,← (Q j).table_trace (i j) hf.profile]
  rfl

end Stacks.Polytope.Sample
