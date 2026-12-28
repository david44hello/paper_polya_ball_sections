-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroNormal
public import Stacks.MicroModels

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Short Stacks.Jets Metric
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D K : Set (Euc d)} {U : ℕ → Set (Euc d)}

theorem all_on_compact {p : ℕ → Euc d → Prop} (hk : IsCompact K)
    (h : ∀ (x : ℕ → Euc d) (c : Euc d), c ∈ K → Tendsto x atTop (𝓝 c) →
      ∀ᶠ j in atTop, p j (x j)) :
    ∀ᶠ j in atTop, ∀ x ∈ K, p j x := by
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hbad
  choose y hy hf using hbad
  obtain ⟨c,hc,ψ,hψ,ht⟩ := hk.tendsto_subseq hy
  obtain ⟨x,hx,he⟩ := Short.Convergence.extend_subseq (hφ.comp hψ) ht
  obtain ⟨i,hi⟩ := ((hφ.comp hψ).tendsto_atTop.eventually (h x c hc hx)).exists
  rw [he] at hi
  exact hf (ψ i) hi

variable (H : LocalWalls U D) (G : Euc d × ℝ → Euc d)

def adjustment (j : ℕ) (x : Euc d) := (x,H.F j x - H.f x)

theorem adjustment_smooth (j : ℕ) : ContDiff ℝ ∞ (adjustment H j) :=
  contDiff_id.prodMk ((H.charts j).sub H.limit.1)

theorem adjustment_jets {x : ℕ → Euc d} {c : Euc d} (hx : Tendsto x atTop (𝓝 c)) (n : ℕ) :
    Through n x c (adjustment H) (fun z => (z,(0:ℝ))) := by
  have hi := Through.fixed (k := n) hx (contDiff_id (𝕜 := ℝ))
  have ht : Through n x c (fun j z => H.F j z - H.f z) (fun _ => (0:ℝ)) := by
    intro i hi
    have he := (H.jets x c hx n i hi).sub (Through.fixed hx H.limit.1 i hi)
    have eq (j) : iteratedFDeriv ℝ i (fun z => H.F j z-H.f z) (x j) =
        iteratedFDeriv ℝ i (H.F j) (x j) - iteratedFDeriv ℝ i H.f (x j) := by
      change iteratedFDeriv ℝ i (H.F j - H.f) (x j) = _
      rw [iteratedFDeriv_sub ((H.charts j).of_le (by simp)) (H.limit.1.of_le (by simp))]
      rfl
    simp only [eq,show (fun _ : Euc d => (0:ℝ)) = 0 from rfl,iteratedFDeriv_zero,Pi.zero_apply]
    simpa only [sub_self] using he
  exact hi.pair ht (fun _ => contDiff_id) contDiff_id
    (fun j => (H.charts j).sub H.limit.1) contDiff_const

def slide (j : ℕ) := G ∘ adjustment H j

theorem slide_jets (hg : ContDiff ℝ ∞ G) (h₀ : ∀ x, G (x,0) = x)
    {x : ℕ → Euc d} {c : Euc d} (hx : Tendsto x atTop (𝓝 c)) (n : ℕ) :
    Through n x c (slide H G) id := by
  have ha := adjustment_jets H hx n
  have h := (Through.fixed (k := n) ha.value hg).comp (z := x) (a := c)
    (f := adjustment H) (g := fun z => (z,(0:ℝ))) ha (adjustment_smooth H)
    (contDiff_id.prodMk contDiff_const) (fun _ _ => hg.contDiffAt) (fun _ => hg.contDiffAt)
  rw [show G ∘ (fun z => (z,(0:ℝ))) = id from funext h₀] at h
  exact h

end Stacks.Micro
