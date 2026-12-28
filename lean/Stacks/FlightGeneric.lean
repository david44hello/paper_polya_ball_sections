-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightDirections
public import Stacks.PacketFocus

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

variable {Y : ℕ → Place d} {x u : Euc d} {i : ∀ j, Fin (P j).n}

variable {s : ℝ} {G : ℕ → ℝ → Place d}

variable {m : ℕ} {B : Mirrors d m} {U Z : Set (Euc d)} {l : Fin m}

variable {W : Planes d M} {D : Directions d M} {L : Stacks.Bounded.Op d}
    {a : Euc d} {r : ℝ}
def chartMap (a : Euc d) (L : Stacks.Bounded.Op d) (r : ℝ) (x : Euc d) :=
  a + L (r • x)
def interiorTable (W : Planes d M) (a : Euc d) (L : Stacks.Bounded.Op d) (r : ℝ) :=
  chartMap a L r ⁻¹' cell W
def singular (W : Planes d M) (D : Directions d M) (a : Euc d) (L : Stacks.Bounded.Op d)
    (r : ℝ) := chartMap a L r ⁻¹' exceptionalPlanes W D

theorem regular_directions (hd : 2 ≤ d) (h : RegularRestrictions W D L a) (hr : 0 < r)
    (hc : c ∈ interiorTable W a L r) (B : Mirrors d m) :
    ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere, ∀ u : Euc d,
      (u = ω.val ∨ u = -ω.val) → Generic B (singular W D a L r) c u := by
  let I := {ij : Fin M × Fin M // ∃ z, ⟪W ij.1,a + L (r • z)⟫ = 1 ∧
    ⟪D ij.1 ij.2,a + L (r • z)⟫ = 0}
  choose A hdim hcover using fun ij : I => h.cover_pair hr ij.val.1 ij.val.2 ij.property
  let R := AffineSubspace.mk' c (⊥ : Submodule ℝ (Euc d))
  have hR : Module.finrank ℝ R.direction + 2 ≤ d := by
    unfold R
    rw [AffineSubspace.direction_mk',finrank_bot]
    exact hd
  filter_upwards [ae_all_iff.mpr (fun i => fixed_avoid B c (A i) (hdim i)),
    fixed_avoid B c R hR] with ω hw hm u hu
  refine ⟨?_,?_,fun word s hs v hf => hm u hu word s hs c v hf ?_⟩
  · rcases hu with rfl|rfl
    · exact unit ω
    rw [norm_neg,unit]
  · intro word s y v hf hy
    obtain ⟨i,j,hi,hj⟩ := hy
    rcases hf.time_nonneg.eq_or_lt with he|he
    · rw [zero_flight hf he.symm] at hi
      exact (hc i).ne hi
    let ij : I := ⟨(i,j),y,hi,hj⟩
    exact hw ij u hu word s he y v hf (hcover ij _ hi hj)
  change c - c ∈ (⊥ : Submodule ℝ (Euc d))
  simp

theorem Scene.inside (hd : 2 ≤ d) (h : RegularRestrictions W D L a) (hr : 0 < r)
    (H : Scene P (interiorTable W a L r) (singular W D a L r) B)
    (hc : c ∈ interiorTable W a L r) (b : ℝ) : Inside P c b := by
  refine ⟨(H.thick _ hc).interval,?_⟩
  filter_upwards [regular_directions hd h hr hc B] with ω hω
  exact H.route hc (hω _ (Or.inl rfl)) (hω _ (Or.inr rfl)) b

end Stacks.Packets
