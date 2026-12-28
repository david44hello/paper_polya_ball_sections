-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroRegion
public import Stacks.MicroSlide

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Short Stacks.Jets Metric
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D K : Set (Euc d)} {U : ℕ → Set (Euc d)}

def Close (F : ℕ → Euc d → Euc d) :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Euc d,
    ‖iteratedFDeriv ℝ n (fun z => F j z - z) x‖ ≤ ε

variable (H : LocalWalls U D) (G : Euc d × ℝ → Euc d)

theorem slide_smooth (hg : ContDiff ℝ ∞ G) (j : ℕ) : ContDiff ℝ ∞ (slide H G j) :=
  hg.comp (adjustment_smooth H j)

theorem slide_close (hg : ContDiff ℝ ∞ G) (h₀ : ∀ x, G (x,0) = x)
    (hc : HasCompactSupport (fun p => G p - p.1)) : Close (slide H G) := by
  let K := Prod.fst '' tsupport (fun p => G p - p.1)
  have hk : IsCompact K := hc.isCompact.image continuous_fst
  let F := fun j z => slide H G j z - z
  have hh (j : ℕ) : tsupport (F j) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    exact ⟨adjustment H j x,subset_tsupport _ hx,rfl⟩
  intro n ε hε
  have he : ∀ᶠ j in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ n (F j) x‖ ≤ ε := by
    refine all_on_compact hk ?_
    intro x c _ hx
    have ht := ((slide_jets H G hg h₀ hx n) n le_rfl).sub
      (Through.fixed hx (contDiff_id (𝕜 := ℝ)) n le_rfl)
    rw [sub_self] at ht
    have hu := ht.norm
    rw [norm_zero] at hu
    filter_upwards [hu.eventually_le_const hε] with j hj
    change ‖iteratedFDeriv ℝ n (slide H G j - id) (x j)‖ ≤ ε
    rw [iteratedFDeriv_sub ((slide_smooth H G hg j).of_le (by simp)) contDiff_id]
    exact hj
  filter_upwards [he] with j hj x
  by_cases hx : x ∈ K
  · exact hj _ hx
  have hz : x ∉ tsupport (iteratedFDeriv ℝ n (F j)) :=
    fun hm => hx (hh j (tsupport_iteratedFDeriv_subset n hm))
  change ‖iteratedFDeriv ℝ n (F j) x‖ ≤ ε
  rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
  exact hε.le

theorem Close.displacement {F : ℕ → Euc d → Euc d} (h : Close F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x, dist (F j x) x ≤ ε := by
  filter_upwards [h 0 ε hε] with j hj x
  specialize hj x
  rw [norm_iteratedFDeriv_zero] at hj
  rw [dist_eq_norm]
  exact hj

end Stacks.Micro
