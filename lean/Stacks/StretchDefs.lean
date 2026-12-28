-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {d : ℕ}

abbrev Domain (d : ℕ) := Set (Euc d)
abbrev Family (d : ℕ) := Set (Domain d)
abbrev Map (d : ℕ) := Euc d ≃L[ℝ] Euc d

def ball (d : ℕ) : Domain d := Metric.ball 0 1

/-- A regular defining function, positive on the interior side. -/
def Defines (U : Domain d) (f : Euc d → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ U = {x | 0 < f x} ∧
    ∀ x ∈ frontier U, fderiv ℝ f x ≠ 0

def Smooth (U : Domain d) : Prop :=
  IsBoundedPosOpen U ∧ IsCompact (frontier U) ∧ ∃ f, Defines U f

/-- Normal graphs realized by ambient diffeomorphisms. Mapping the entire open set
fixes the side and rules out extra components. The displacement is small through
order n, including order zero. -/
def Near (U V : Domain d) (n : ℕ) : Prop :=
  ∃ (f : Euc d → ℝ) (e : Euc d ≃ Euc d), Defines U f ∧
    ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ e '' U = V ∧
    (∀ x ∈ frontier U, ∃ a : ℝ, e x - x = a • gradient f x) ∧
    ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (fun z => e z - z) x‖ < 1 / ((n : ℝ) + 1)

def Converges (U : ℕ → Domain d) (V : Domain d) : Prop :=
  ∀ n, ∀ᶠ j in atTop, Near V (U j) n

/-- Sequential compactness for smooth normal graphs. No connectedness condition. -/
def CompactFamily (C : Family d) : Prop :=
  C.Nonempty ∧ (∀ U ∈ C, Smooth U) ∧
  ∀ U : ℕ → Domain d, (∀ j, U j ∈ C) →
    ∃ V ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Converges (U ∘ φ) V

def ConvexFamily (C : Family d) : Prop := ∀ U ∈ C, Convex ℝ U

theorem Near.mono {U V : Domain d} {m n : ℕ} (h : Near U V n) (hm : m ≤ n) :
    Near U V m := by
  obtain ⟨f, e, hf, he, hi, hU, hn, h⟩ := h
  refine ⟨f, e, hf, he, hi, hU, hn, fun i lim x => (h i (lim.trans hm) x).trans_le ?_⟩
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem Smooth.near_self {U : Domain d} (hu : Smooth U) (n : ℕ) : Near U U n := by
  obtain ⟨_, _, f, hf⟩ := hu
  refine ⟨f, Equiv.refl _, hf, contDiff_id, contDiff_id, by simp,
    fun x _ => ⟨0, by simp⟩, fun i _ x => ?_⟩
  simp only [Equiv.refl_apply, sub_self]
  change ‖iteratedFDeriv ℝ i (0 : Euc d → Euc d) x‖ < _
  rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
  positivity

theorem Converges.comp {U : ℕ → Domain d} {V : Domain d} (h : Converges U V)
    {φ : ℕ → ℕ} (hp : Tendsto φ atTop atTop) : Converges (U ∘ φ) V :=
  fun n => hp.eventually (h n)

theorem Smooth.singleton {U : Domain d} (hu : Smooth U) :
    CompactFamily {U} := by
  refine ⟨singleton_nonempty _, by simpa, fun W hw => ⟨U, rfl, id, strictMono_id, ?_⟩⟩
  exact fun n => Eventually.of_forall fun j => by
    change Near U (W j) n
    rw [show W j = U from hw j]
    exact hu.near_self n

theorem ball_smooth (d : ℕ) : Smooth (ball d) := by
  refine ⟨⟨Metric.isOpen_ball, Metric.isBounded_ball, Metric.measure_ball_pos _ _ one_pos⟩,
    ?_, fun x => 1 - ‖x‖ ^ 2, contDiff_const.sub (contDiff_id.norm_sq ℝ), ?_, ?_⟩
  · rw [ball, frontier_ball _ one_ne_zero]
    exact isCompact_sphere _ _
  · ext x
    simp only [ball, Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  · intro x hx h
    rw [ball, frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).fderiv] at h
    have hh := DFunLike.congr_fun h x
    simp [innerSL_apply_apply, hx] at hh

def c (d : ℕ) : ℝ := unitBallVol d / (2 * Real.pi) ^ d

theorem c_pos (d : ℕ) : 0 < c d := by
  have hv : 0 < unitBallVol d := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  unfold c
  positivity

/-- Mathlib uses diameter powers for Hausdorff measure. -/
def area (U : Domain d) : ℝ :=
  unitBallVol (d - 1) / 2 ^ (d - 1) *
    (μH[((d - 1 : ℕ) : ℝ)] (frontier U)).toReal

/-- q-th largest singular value, indexed from one. -/
def axis (A : Map d) (q : ℕ) : ℝ := A.toLinearEquiv.toLinearMap.singularValues (q - 1)

theorem axis_pos {q : ℕ} (hd : 0 < d) (hq : q ≤ d) (A : Map d) : 0 < axis A q := by
  apply (A.toLinearEquiv.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp
    A.injective)
  rw [finrank_euclideanSpace_fin]
  omega

theorem axis_anti (A : Map d) : Antitone (axis A) :=
  fun _ _ h => A.toLinearEquiv.toLinearMap.singularValues_antitone (Nat.sub_le_sub_right h 1)

/-- A test at the original scale. No diagonalization or normalization is required. -/
structure Test (d : ℕ) where
  hd : 2 ≤ d
  U : Domain d
  hU : IsBoundedPosOpen U
  A : Map d
  k : ℝ
  hk : 0 < k

def count (U : Domain d) (k : ℝ) : ℝ := dirichletCount U (k ^ 2)

theorem vol_pos {U : Domain d} (h : IsBoundedPosOpen U) : 0 < vol U :=
  ENNReal.toReal_pos h.2.2.ne' h.2.1.measure_lt_top.ne

namespace Test

variable (x : Test d)

def D : Domain d := x.A '' x.U
def short : ℝ := axis x.A d
def ratio (q : ℕ) : ℝ := axis x.A q / x.short
def middle : ℝ := axis x.A 2 / axis x.A (d - 1)
def freq : ℝ := x.short * x.k
def weight : ℝ := vol x.D * x.k ^ d
def deficit : ℝ := (1 + x.freq) * (c d - count x.D x.k / x.weight)
def boundaryCoeff : ℝ := c (d - 1) / 4 * (x.short * area x.D / vol x.D)
def remainder : ℝ :=
  count x.D x.k - c d * vol x.D * x.k ^ d + c (d - 1) / 4 * area x.D * x.k ^ (d - 1)
def err : ℝ := x.remainder / (vol x.D * x.k ^ (d - 1) / x.short)

def Gap (ε : ℝ) : Prop :=
  count x.D x.k ≤ c d * vol x.D * x.k ^ d - ε * (vol x.D * x.k ^ d) / (1 + x.short * x.k)

def Strict : Prop := count x.D x.k < c d * vol x.D * x.k ^ d

theorem domain : IsBoundedPosOpen x.D := by
  have ho := x.A.isOpenMap x.U x.hU.1
  have hb := (x.hU.2.1.isCompact_closure.image x.A.continuous).isBounded
  exact ⟨ho, hb.subset (image_mono subset_closure),
    ho.measure_pos volume ((nonempty_of_measure_ne_zero x.hU.2.2.ne').image _)⟩

theorem short_pos : 0 < x.short := axis_pos (by have := x.hd; omega) le_rfl _
theorem freq_pos : 0 < x.freq := mul_pos x.short_pos x.hk
theorem weight_pos : 0 < x.weight := mul_pos (vol_pos x.domain) (pow_pos x.hk _)
theorem ratio_le {q : ℕ} (hq : 1 ≤ q) : x.ratio q ≤ x.ratio 1 :=
  div_le_div_of_nonneg_right (axis_anti x.A hq) x.short_pos.le

theorem gap_iff (ε : ℝ) : x.Gap ε ↔ ε ≤ x.deficit := by
  change count x.D x.k ≤ c d * vol x.D * x.k ^ d - ε * x.weight / (1 + x.freq) ↔ _
  have hp : 0 < 1 + x.freq := by have := x.freq_pos; positivity
  conv_rhs =>
    rw [deficit, ← div_le_iff₀' hp, le_sub_comm, div_le_iff₀ x.weight_pos, sub_mul,
      div_mul_eq_mul_div]
  simp only [weight, mul_assoc]

theorem strict_iff : x.Strict ↔ 0 < x.deficit := by
  have hp : 0 < 1 + x.freq := by have := x.freq_pos; positivity
  rw [deficit, mul_pos_iff_of_pos_left hp, sub_pos, div_lt_iff₀ x.weight_pos]
  simp [Strict, weight, mul_assoc]

theorem err_eq : x.err = x.boundaryCoeff -
    x.freq * (c d - count x.D x.k / x.weight) := by
  have hv := vol_pos x.domain
  have hk := x.hk
  have hs := x.short_pos
  have hp : x.k ^ d = x.k ^ (d - 1) * x.k := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by have := x.hd; omega)]
  unfold err remainder boundaryCoeff freq weight
  rw [hp]
  field_simp
  ring

end Test

/-- The all-frequency conclusion with q long axes. -/
def Main (C : Family d) (q : ℕ) : Prop :=
  ∃ L ε : ℝ, 0 < ε ∧ ∀ x : Test d, x.U ∈ C → L ≤ x.ratio q → x.Gap ε

def StrictFixed (U : Domain d) : Prop :=
  ∃ L : ℝ, ∀ x : Test d, x.U = U → L ≤ x.ratio 1 → x.Strict

def HalfOrder (d : ℕ) : Prop :=
  ∀ U : Domain (d - 1), IsBoundedPosOpen U → Convex ℝ U → ∀ k : ℝ, 0 < k →
    c 1 * rieszMean (1 / 2) U (k ^ 2) ≤ c d * vol U * k ^ d

def Joint (C : Family d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : Test d, x.U ∈ C → x.short = 1 →
    K ≤ x.k → K ≤ axis x.A 1 → |x.remainder| ≤ ε * (vol x.D * x.k ^ (d - 1))

def EllipsoidWeyl (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : Test d, x.U = ball d → x.short = 1 →
    K ≤ x.k → |x.remainder| ≤ ε * (vol x.D * x.k ^ (d - 1))

def Stable (d : ℕ) : Prop :=
  ∃ (n : ℕ) (L η ε : ℝ), 0 < η ∧ 0 < ε ∧ ∀ x : Test d, Smooth x.U →
    Near (ball d) x.U n → (L ≤ x.ratio 1 ∨ x.middle ≤ 1 + η) → x.Gap ε

end Stacks.Stretch
end
