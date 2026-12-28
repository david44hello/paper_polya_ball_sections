-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchGeometry

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Stretch

variable {d : ℕ} {U : Domain d} {x : ℕ → Test d}

/-- All charts on a subsequence are built from the same limit function, transported
by motions converging smoothly to the identity, with common estimates. -/
structure Atlas (x : ℕ → Test d) (U : Domain d) where
  limit : Limit x U
  f : Euc d → ℝ
  defines : Defines U f
  L : ℝ
  G : ℝ
  C : ℝ
  σ : ℝ
  size : Size L G C σ
  motion : ∀ j, Motion U (x j).U
  close : ∀ j, (motion j).close j
  mass : ∀ j, vol U / 2 ≤ vol (x j).U
  grid : ∀ j, Grid (x j) L G C σ
  transport : ∀ j, (grid j).data.f = f ∘ (motion j).e.symm

theorem prepare (h : Limit x U) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Atlas (x ∘ φ) U) := by
  have hu := h.smooth.1
  obtain ⟨f,hf⟩ := h.smooth.2.2
  obtain ⟨L,G,C,σ,size,H⟩ := uniform_geometry hu hf
  have hm := (Splitting.original_volume h).eventually_const_lt (half_lt_self (vol_pos hu))
  have hgood (n : ℕ) : ∀ᶠ j in atTop, vol U/2 ≤ vol (x j).U ∧
      ∃ M : Motion U (x j).U, M.close n := by
    obtain ⟨m,hmm⟩ := motions d n
    filter_upwards [hm,h.conv m] with j hj hh
    exact ⟨hj.le,hmm _ _ hh⟩
  obtain ⟨φ,hφ,h₀⟩ := extraction_forall_of_eventually hgood
  choose M hM using fun j => (h₀ j).2
  choose D hD using fun j => H _ (M j) (h₀ j).1
  have grid (j : ℕ) : ∃ Q : Grid (x (φ j)) L G C σ, Q.data.f = f ∘ (M j).e.symm := by
    obtain ⟨F,hg,hσ,_⟩ := (x (φ j)).partition_exists (h.members _) (D j).collar size.pos size.small
    exact ⟨⟨D j,size,F,hg,hσ⟩,hD j⟩
  choose Q hQ using grid
  exact ⟨φ,hφ,⟨⟨h.comp hφ,f,hf,L,G,C,σ,size,M,hM,fun j => (h₀ j).1,Q,hQ⟩⟩⟩

namespace Atlas
variable (A : Atlas x U)

def comp {φ : ℕ → ℕ} (hφ : StrictMono φ) : Atlas (x ∘ φ) U where
  limit := A.limit.comp hφ
  f := A.f
  defines := A.defines
  L := A.L
  G := A.G
  C := A.C
  σ := A.σ
  size := A.size
  motion j := A.motion (φ j)
  close j := by
    intro i hi z
    exact ((A.close _ i (hi.trans (hφ.id_le j)) z).trans
      (one_div_le_one_div_of_le (by positivity) (by gcongr; exact hφ.id_le j)))
  mass j := A.mass (φ j)
  grid j := A.grid (φ j)
  transport j := A.transport (φ j)

def P (j : ℕ) : Partition (x j) := (A.grid j).frame.partition

def costConstant := 8 * A.C / fraction d A.σ

theorem positive : 0 < A.costConstant :=
  div_pos (mul_pos (by norm_num) A.size.strip) (fraction_pos d A.size.pos)

theorem total (j : ℕ) : ∑ i, (A.P j).cost i ≤ A.costConstant * A.G := (A.grid j).total

theorem small (δ : ℝ) (hd : 0 < δ) (j : ℕ) :
    (∑ i, if (A.P j).scale i < δ then (A.P j).cost i else 0) ≤ A.costConstant * δ :=
  (A.grid j).small δ hd

theorem smooth (n : ℕ) :
    ∃ C : ℝ, ∀ j, ∀ i : Fin (A.P j).n, ∀ y : Euc d, ‖y‖ ≤ 5 →
      ‖iteratedFDeriv ℝ n ((A.P j).ψ i ∘ (A.grid j).frame.net.point i) y‖ ≤ C := by
  have hd := (x 0).hd
  obtain ⟨C,hC⟩ := Patch.Net.uniform (d := d) (by omega) n
  exact ⟨C,fun j => hC _ _ _ (A.grid j).slow⟩

end Atlas
end Stacks.Stretch
