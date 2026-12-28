-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchProfiles

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {d : ℕ} {x : ℕ → Test d}

def Long (x : ℕ → Test d) (i : ℕ) := Tendsto (fun j => (x j).ratio i) atTop atTop

def FiniteAxis (x : ℕ → Test d) (i : ℕ) : Prop :=
  ∃ r : ℝ, 1 ≤ r ∧ Tendsto (fun j => (x j).ratio i) atTop (𝓝 r)

theorem Test.ratio_anti (a : Test d) : Antitone a.ratio :=
  fun _ _ h => div_le_div_of_nonneg_right (axis_anti a.A h) a.short_pos.le

theorem Test.ratio_last (a : Test d) : a.ratio d = 1 :=
  div_self a.short_pos.ne'

theorem Test.ratio_ge (a : Test d) {i : ℕ} (hi : i ≤ d) : 1 ≤ a.ratio i :=
  a.ratio_last ▸ a.ratio_anti hi

theorem Long.comp {i : ℕ} (h : Long x i) {φ : ℕ → ℕ} (hp : StrictMono φ) :
    Long (x ∘ φ) i := Tendsto.comp h hp.tendsto_atTop

theorem FiniteAxis.comp {i : ℕ} (h : FiniteAxis x i) {φ : ℕ → ℕ} (hp : StrictMono φ) :
    FiniteAxis (x ∘ φ) i := by
  obtain ⟨r, hr, ht⟩ := h
  exact ⟨r, hr, ht.comp hp.tendsto_atTop⟩

theorem axes_subsequence (x : ℕ → Test d) (n : ℕ) (hn : n ≤ d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, 1 ≤ i → i ≤ n → Long (x ∘ φ) i ∨ FiniteAxis (x ∘ φ) i := by
  induction n with
  | zero => exact ⟨id, strictMono_id, fun i hi hi' => by omega⟩
  | succ n ih =>
    obtain ⟨φ, hp, hh⟩ := ih (by omega)
    rcases split_limit (fun j => (x (φ j)).ratio (n+1))
      (fun j => zero_le_one.trans ((x _).ratio_ge hn)) with h | ⟨r, _, ψ, hψ, ht⟩
    · refine ⟨φ, hp, fun i hi hi' => ?_⟩
      rcases hi'.eq_or_lt with rfl | hlt
      · exact .inl h
      · exact hh i hi (by omega)
    · refine ⟨φ ∘ ψ, hp.comp hψ, fun i hi hi' => ?_⟩
      rcases hi'.eq_or_lt with rfl | hlt
      · exact .inr ⟨r, ge_of_tendsto' ht (fun j => (x _).ratio_ge hn), ht⟩
      · exact (hh i hi (by omega)).imp (fun h => h.comp hψ) (fun h => h.comp hψ)

structure Split (x : ℕ → Test d) (p : ℕ) : Prop where
  hp : 1 ≤ p
  hd : p < d
  long : ∀ i, 1 ≤ i → i ≤ p → Long x i
  finite : ∀ i, p < i → i ≤ d → FiniteAxis x i

theorem split_axes {q : ℕ} (hq : 1 ≤ q) (hd : q < d) (hl : Long x q) :
    ∃ (φ : ℕ → ℕ) (p : ℕ), StrictMono φ ∧ q ≤ p ∧ Split (x ∘ φ) p := by
  obtain ⟨φ, hp, hh⟩ := axes_subsequence x d le_rfl
  let S := (Finset.Icc q d).filter (Long (x ∘ φ))
  have hmem : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hd.le⟩, hl.comp hp⟩
  let p := S.max' ⟨q, hmem⟩
  have hm : p ∈ S := S.max'_mem _
  obtain ⟨hi, hlong⟩ := Finset.mem_filter.mp hm
  obtain ⟨hle, hle'⟩ := Finset.mem_Icc.mp hi
  have hpd : p < d := by
    apply lt_of_le_of_ne hle'
    intro he
    obtain ⟨j, hj⟩ := (tendsto_atTop.mp hlong 2).exists
    rw [he, Test.ratio_last] at hj
    norm_num at hj
  refine ⟨φ, p, hp, hle, hq.trans hle, hpd, ?_, ?_⟩
  · intro i _ hip
    exact tendsto_atTop_mono (fun j => (x _).ratio_anti hip) hlong
  · intro i hip hid
    exact (hh i ((hq.trans hle).trans hip.le) hid).resolve_left fun h =>
      hip.not_ge (S.le_max' i (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hle.trans hip.le, hid⟩, h⟩))

/-- Product of the p longest singular values after normalizing the shortest. -/
def Test.jacobian (a : Test d) (p : ℕ) :=
  ∏ i ∈ Finset.range p, a.ratio (i+1)

theorem Test.jacobian_pos (a : Test d) {p : ℕ} (hp : p ≤ d) : 0 < a.jacobian p :=
  Finset.prod_pos fun _ hi => zero_lt_one.trans_le
    (a.ratio_ge (le_trans (Finset.mem_range.mp hi) hp))

/-- This more geometric form of the box inputs is applied only after the
splitting is fixed. Its volume normalization uses no frequency or count. -/
def SplitBoxes (d : ℕ) : Prop :=
  ∀ (x : ℕ → Test d) (U : Domain d) (p : ℕ) (k : ℝ), Limit x U → Split x p → 0 < k →
    Tendsto (fun j => (x j).freq) atTop (𝓝 k) →
    ∃ (F : Frame d) (φ : ℕ → ℕ), F.p = p ∧ StrictMono φ ∧
      (∀ i : Fin F.m, Tendsto (fun j => (x (φ j)).ratio (d - i.val)) atTop (𝓝 (F.B i))) ∧
      Tendsto (fun j => vol (x (φ j)).D / ((x (φ j)).short^d * (x (φ j)).jacobian p))
        atTop (𝓝 (F.size U)) ∧
      Nonempty (Brackets
        (fun j => count (x (φ j)).D (x (φ j)).k / (x (φ j)).jacobian p) (F.density U k))

theorem SplitBoxes.limits (h : SplitBoxes d) : BoxLimits d := by
  intro y U q k hu hq hd hl hk ht
  obtain ⟨φ, p, hp, hqp, hs⟩ := split_axes hq hd hl
  obtain ⟨F, ψ, he, hψ, _, hv, hb⟩ := h _ U p k (hu.comp hp) hs hk (ht.comp hp.tendsto_atTop)
  refine ⟨F, φ ∘ ψ, fun j => (y (φ (ψ j))).jacobian p, he.symm ▸ hqp, hp.comp hψ,
    fun j => (y _).jacobian_pos hs.hd.le, ?_, hb⟩
  refine (hv.mul ((ht.comp (hp.comp hψ).tendsto_atTop).pow d)).congr'
    (Eventually.of_forall fun j => ?_)
  have hpos := (y (φ (ψ j))).short_pos
  have hj := (y (φ (ψ j))).jacobian_pos hs.hd.le
  simp only [Function.comp_apply, Test.freq, Test.weight, mul_pow]
  field_simp

end Stacks.Stretch
end
