-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.BoundedVolume
public import Stacks.StretchAxes
public import Stacks.SplitBoxes
public import Stacks.Abel

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff
namespace Stacks.Splitting
open Stretch

variable {m p d : ℕ} {U : Set (Euc d)} {x : ℕ → Test d}


open Abel
variable {F : Frame d}

/-- The one-sided fixed-frame input for A6.1 follows from the same box
comparisons as the other stretching theorems. -/
theorem fixed (hb : Comparisons d) (hu : Smooth U) (ho : Orthogonal F)
    (hp : F.p = 1) : FixedBrackets F U := by
  intro t ht L hl hlim
  have hd : 2 ≤ d := by have := F.dim; have := F.hm; omega
  let x : ℕ → Test d := fun j =>
    ⟨hd,U,hu.1,linear F (zero_lt_one.trans_le (hl j)),t,ht⟩
  have ha : Along F U x L := ⟨hl,fun _ => rfl,fun _ => rfl,hlim⟩
  have hfreq : Tendsto (fun j => (x j).freq) atTop (𝓝 t) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    exact (ha.freq ho j).symm
  have he (j : ℕ) (v : Euc F.m) (w : Euc F.p) :
      ‖Bounded.normalized (x j) (F.chart (v,w))‖^2 =
        ‖v‖^2 + ∑ i : Fin F.p, L j ^2 * (w i)^2 := by
    rw [Bounded.normalized,ha.short ho,inv_one,one_smul]
    change ‖(x j).A _‖^2 = _
    rw [ha.maps,linear_eq,stretch_chart,ho.norm_sq]
    simp only [EuclideanSpace.norm_sq_eq,PiLp.smul_apply,smul_eq_mul,Real.norm_eq_abs,
      sq_abs,mul_pow]
  obtain ⟨B⟩ := hb x U F t (ha.limit hu) ht hfreq (fun _ => F.chart)
    (fun j _ => L j) (fun _ => tendsto_const_nhds) (fun _ => hlim)
    (Eventually.of_forall fun j => ⟨fun _ => zero_lt_one.trans_le (hl j),he j⟩)
  refine ⟨id,strictMono_id,?_⟩
  have h := upperOfBrackets B
  simp only [ha.image,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hp,pow_one] at h
  exact ⟨h⟩

theorem abel {K : Stretch.Domain F.m} {r : Euc F.p → ℝ} {w : ℝ → ℝ}
    (ho : Orthogonal F) (hu : Smooth U) (hs : Sections F U K r w)
    (tr : LocalPatches d) (hb : Comparisons d) :
    ∃ L₀ ε : ℝ, 1 ≤ L₀ ∧ 0 < ε ∧ ∀ L ≥ L₀, ∀ k : ℝ, 0 < k →
      count (stretch F L '' U) k ≤ c d * vol (stretch F L '' U) * k^d -
        ε * (vol (stretch F L '' U) * k^d) / (1 + k) :=
  proposition_A6_1 ho hu hs (fixedPatches_of_local tr ho hu) (fixed hb hu ho hs.one)

end Stacks.Splitting
