-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.BoundedAxis
public import Stacks.StretchStable

@[expose] public section

noncomputable section
namespace Stacks.Bounded

open Drum Stacks.Stretch MeasureTheory Filter Set Topology
open Classical

variable {d : ℕ}

/-- Divide the map by its shortest singular value before extracting a limit. -/
def normalized (a : Test d) : Op d := a.short⁻¹ • a.A.toContinuousLinearMap

theorem sv_normalized (a : Test d) {q : ℕ} (hq : q ≤ d) :
    sv (normalized a) ⟨q - 1, by have := a.hd; omega⟩ = a.ratio q := by
  rw [normalized, sv_smul, abs_of_pos (inv_pos.mpr a.short_pos), mul_comm,
    Test.ratio, div_eq_mul_inv]
  rfl

theorem last_normalized (a : Test d) :
    sv (normalized a) ⟨d - 1, by have := a.hd; omega⟩ = 1 := by
  rw [sv_normalized a (le_refl d)]
  exact div_self a.short_pos.ne'

theorem norm_normalized (a : Test d) : ‖normalized a‖ ≤ a.ratio 1 := by
  rw [← sv_normalized a (show 1 ≤ d by have := a.hd; omega)]
  exact opNorm_le_first _ _

variable {x : ℕ → Test d}

/-- An operator norm limit still has shortest singular value one. In particular
it is represented by a continuous linear equivalence. -/
theorem limit_equiv {T : Op d}
    (ht : Tendsto (fun j => normalized (x j)) atTop (𝓝 T)) :
    ∃ A : Stretch.Map d, A.toContinuousLinearMap = T ∧ axis A d = 1 := by
  have hd : 0 < d := by have := (x 0).hd; omega
  let i : Fin d := ⟨d - 1, by omega⟩
  have hlast : sv T i = 1 := by
    apply tendsto_nhds_unique (((continuous_sv i).tendsto T).comp ht)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => (last_normalized (x j)).symm)
  have hi := injective_of_last T hd (show 0 < sv T i by rw [hlast]; exact one_pos)
  let A := (LinearMap.linearEquivOfInjective T.toLinearMap hi rfl).toContinuousLinearEquiv
  exact ⟨A, rfl, hlast⟩

theorem normalized_subseq {R : ℝ}
    (hr : Tendsto (fun j => (x j).ratio 1) atTop (𝓝 R)) :
    ∃ (A : Stretch.Map d) (φ : ℕ → ℕ), StrictMono φ ∧ axis A d = 1 ∧
      Tendsto (fun j => normalized (x (φ j))) atTop (𝓝 A.toContinuousLinearMap) := by
  have hb : ∀ᶠ j in atTop, normalized (x j) ∈ Metric.ball 0 (R + 1) := by
    filter_upwards [hr.eventually_lt_const (lt_add_one R)] with j hj
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_normalized _).trans_lt hj
  obtain ⟨T, _, φ, hφ, ht⟩ :=
    tendsto_subseq_of_frequently_bounded Metric.isBounded_ball hb.frequently
  obtain ⟨A, hA, ha⟩ := limit_equiv (x := x ∘ φ) ht
  exact ⟨A, φ, hφ, ha, hA.symm ▸ ht⟩

theorem ratio_limit {A : Stretch.Map d}
    (ht : Tendsto (fun j => normalized (x j)) atTop (𝓝 A.toContinuousLinearMap))
    {q : ℕ} (hq : q ≤ d) :
    Tendsto (fun j => (x j).ratio q) atTop (𝓝 (axis A q)) := by
  let i : Fin d := ⟨q - 1, by have := (x 0).hd; omega⟩
  exact (((continuous_sv i).tendsto _).comp ht).congr'
    (Eventually.of_forall fun j => sv_normalized (x j) hq)

theorem middle_limit (hd : 3 ≤ d) {A : Stretch.Map d}
    (ht : Tendsto (fun j => normalized (x j)) atTop (𝓝 A.toContinuousLinearMap))
    (hm : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, (x j).middle ≤ 1 + δ) :
    axis A 2 / axis A (d - 1) = 1 := by
  have hp := axis_pos (show 0 < d by omega) (Nat.sub_le d 1) A
  have h : Tendsto (fun j => (x j).middle) atTop (𝓝 (axis A 2 / axis A (d - 1))) := by
    refine ((ratio_limit ht (show 2 ≤ d by omega)).div
      (ratio_limit ht (Nat.sub_le d 1)) hp.ne').congr' (Eventually.of_forall fun j => ?_)
    exact div_div_div_cancel_right₀ (x j).short_pos.ne' _ _
  apply le_antisymm
  · by_contra! hn
    have hdif := sub_pos.mpr hn
    have hu := le_of_tendsto h (hm _ (half_pos hdif))
    linarith
  · exact (one_le_div hp).mpr (axis_anti A (by omega))

end Stacks.Bounded
end
