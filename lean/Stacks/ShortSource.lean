-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.OpenCut
public import Stacks.ChartGraph
public import Stacks.ShortChart

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology
open Drum Metric
open scoped ContDiff

namespace Stacks.Short
variable {d : ℕ}

/-- Fixed-radius scalar Dirichlet specialization of the integrated
one-term estimate of Ivrii, Theorem 8.2.1(i). The full principal phase
integral uses energy one. The upper spectral endpoint is strict. -/
def LocalDirichlet (d : ℕ) : Prop :=
  2 ≤ d → ∀ (a : Euc d) (r : ℝ), 0 < r →
    ∀ (D : ℕ → Set (Euc d)) (q : ℕ → ℝ)
      (S : ∀ j, Patch.Spectrum (D j) (q j)) (η : ℕ → Euc d → ℝ),
    (∀ j, Stretch.Smooth (D j)) →
    (∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, Graph (D j) a r n C) →
    (∀ j, ContDiff ℝ ∞ (η j)) → (∀ j x, η j x ^ 2 ≤ 1) →
    (∀ j, tsupport (η j) ⊆ ball a (r/2)) → Controlled η univ →
    ∃ K C : ℝ, ∀ᶠ j in atTop, ∀ t : ℝ, K ≤ t →
      |sumTrace (S j) (η j) (openBand (S j) t) - t^d * principal (D j) (η j)| ≤
        C * t^(d-1)

theorem of_local (hd : 2 ≤ d) (h : LocalDirichlet d) (hi : InverseControl d) :
    SingleChart d := by
  intro a r m hr hm D q S f η hD hp ht hf hs ho hc hη hb hsup hu
  have hg (n : ℕ) : ∃ C : ℝ, ∀ᶠ j in atTop, Graph (D j) a (r/5) n C := by
    obtain ⟨C,hC⟩ := prepare_charts hi hr hm hf hs ho hc n
    exact ⟨C,hC.mono fun _ => graph_of_prepared hr⟩
  have hsmall (j) : tsupport (η j) ⊆ ball a (r/5/2) := by
    rw [show r/5/2 = r/10 by ring]
    exact hsup j
  obtain ⟨K,C,hC⟩ := h hd a (r/5) (by positivity) D q S η hD hg hη hb hsmall hu
  refine ⟨C,?_⟩
  filter_upwards [hC,ht.eventually (eventually_ge_atTop K)] with j hj hk
  exact closed_endpoint (S j) (hη j).continuous (hb j) (hp j) hk hj

end Stacks.Short
