-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchExceptional

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open Classical

namespace Stacks.Stretch
variable {d : ℕ} {x : ℕ → Test d} {U : Domain d}

namespace Atlas
variable (A : Atlas x U)

/-- Local discrepancy per unit of the scaled boundary weight. -/
def relative (j : ℕ) (i : Fin (A.P j).n) :=
  (A.grid j).frame.localError i / ((x j).k * (A.grid j).frame.radius i)^(d-1)

theorem ratio (j : ℕ) (i : Fin (A.P j).n) :
    (A.P j).term i / (A.P j).cost i = A.relative j i :=
  (A.grid j).frame.relative i

def Rough : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, ∀ i, |A.relative j i| ≤ R

/-- One regular point in an inner ball is enough. The subsequence criterion
requires no estimates uniform in the discarded neighborhood. -/
def LocalLimit (Z : Set (Euc d)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ φ : ℕ → ℕ, StrictMono φ →
    ∀ i : (n : ℕ) → Fin (A.P (φ n)).n, (∀ n, δ ≤ (A.P (φ n)).scale (i n)) →
    ∀ z : ℕ → Euc d, (∀ n, z n ∈ A.core (φ n) (i n)) →
    ∀ a ∈ closure U, a ∉ Z → Tendsto (fun n => A.back (φ n) (z n)) atTop (𝓝 a) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => A.relative (φ (ψ n)) (i (ψ n))) atTop (𝓝 0)

theorem estimates (h : A.Rough) {Z : Set (Euc d)} (hz : volume Z = 0)
    (hw : A.LocalLimit Z) : Nonempty (PatchEstimates A.P) := by
  obtain ⟨R,hR,hr⟩ := h
  obtain ⟨O,hO,ho⟩ := A.avoid hz
  let C := max R (max A.costConstant (A.costConstant * A.G))
  have hrC : R ≤ C := le_max_left _ _
  have hcC : A.costConstant ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have htC : A.costConstant * A.G ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨C,hR.trans_le hrC,?_,Eventually.of_forall fun j => (A.total j).trans htC,
    fun τ => A.discarded (O τ),?_,?_,?_⟩⟩
  · filter_upwards [hr] with j hj
    intro i
    have hle := (hj i).trans hrC
    rw [← A.ratio,abs_div,abs_of_pos ((A.P j).cost_pos i),div_le_iff₀ ((A.P j).cost_pos i)] at hle
    exact hle
  · intro δ hd
    exact Eventually.of_forall fun j => (A.small δ hd j).trans (mul_le_mul_of_nonneg_right hcC hd.le)
  · intro δ ε hd he
    obtain ⟨τ,hτ,H⟩ := ho δ ε hd he
    exact ⟨τ,hτ,Eventually.of_forall H⟩
  intro δ τ hd ht φ hφ i hi
  have good (n : ℕ) : ∃ z ∈ A.core (φ n) (i n), A.back (φ n) z ∉ O τ := by
    have hh := (hi n).2
    unfold discarded at hh
    push Not at hh
    exact hh
  choose z hz' hout using good
  have hc := A.limit.smooth.1.2.1.isCompact_closure.inter_right (hO τ ht).1.isClosed_compl
  obtain ⟨a,ha,ξ,hξ,htend⟩ := hc.tendsto_subseq
    (x := fun n => A.back (φ n) (z n))
    (fun n => ⟨subset_closure (A.core_mem (hz' n)),hout n⟩)
  obtain ⟨ψ,hψ,hl⟩ := hw δ hd (φ ∘ ξ) (hφ.comp hξ) (fun n => i (ξ n))
    (fun n => (hi (ξ n)).1) (z ∘ ξ) (fun n => hz' (ξ n)) a ha.1
    (fun he => ha.2 ((hO τ ht).2 he)) htend
  refine ⟨ξ ∘ ψ,hξ.comp hψ,?_⟩
  simp_rw [A.ratio]
  exact hl

end Atlas

/-- The open spectral estimates. All partitions and cost bounds on the chosen
subsequence are supplied by the construction, including the true mode density. -/
def LocalWaves (d : ℕ) : Prop :=
  ∀ (x : ℕ → Test d) (U : Domain d) (A : Atlas x U),
    Tendsto (fun j => (x j).freq) atTop atTop →
    (Tendsto (fun j => (x j).ratio 1) atTop atTop ∨ U = ball d) →
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), (A.comp hφ).Rough ∧
      ∃ Z : Set (Euc d), volume Z = 0 ∧ (A.comp hφ).LocalLimit Z

theorem LocalWaves.patches (h : LocalWaves d) : LocalPatches d := by
  intro x U hu hk ha
  obtain ⟨φ,hφ,⟨A⟩⟩ := prepare hu
  obtain ⟨ψ,hψ,hr,Z,hz,hw⟩ := h _ _ A (hk.comp hφ.tendsto_atTop)
    (ha.imp_left fun h => h.comp hφ.tendsto_atTop)
  exact ⟨φ ∘ ψ,(A.comp hψ).P,hφ.comp hψ,(A.comp hψ).estimates hr hz hw⟩

end Stacks.Stretch
