-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyDiscard

@[expose] public noncomputable section

open Drum Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Stacks.Polytope
variable {d M : ℕ}

abbrev Directions (d M : ℕ) := Fin M → Fin M → Euc d

/-- Normalizing differences retains a second direction even when two
distinct bounding inequalities collapse to a single inequality. -/
def Meets (W : Planes d M) (D : Directions d M) : Prop :=
  ∀ i j, W i ≠ W j → ∀ z, ⟪W i,z⟫ = 1 → ⟪W j,z⟫ = 1 → ⟪D i j,z⟫ = 0

theorem directions (hd : 2 ≤ d) (W : Planes d M) :
    ∃ D : Directions d M, (∀ i j, ‖D i j‖ = 1) ∧ Meets W D := by
  let _ : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  obtain ⟨a,ha⟩ := exists_ne (0 : Euc d)
  let v := fun i j => if W i = W j then a else W i - W j
  have hp (i j) : 0 < ‖v i j‖ := by
    unfold v
    split
    · exact norm_pos_iff.mpr ha
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr ‹_›)
  refine ⟨fun i j => ‖v i j‖⁻¹ • v i j,fun i j => ?_,?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hp i j)).le,
      inv_mul_cancel₀ (hp i j).ne']
  intro i j hij z hi hj
  simp only [real_inner_smul_left,v,ite_eq_right hij,inner_sub_left,hi,hj,sub_self,mul_zero]

theorem extract_directions (hd : 2 ≤ d) (W : ℕ → Planes d M) :
    ∃ (φ : ℕ → ℕ) (D : ℕ → Directions d M) (L : Directions d M), StrictMono φ ∧
      (∀ j, Meets (W (φ j)) (D j)) ∧ (∀ i j, ‖L i j‖ = 1) ∧ Tendsto D atTop (𝓝 L) := by
  choose D hD hc using fun j => directions hd (W j)
  have hb (j) : D j ∈ Metric.closedBall (0 : Directions d M) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => (hD j i l).le
  obtain ⟨L,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  refine ⟨φ,D ∘ φ,L,hφ,fun j => hc _,?_,ht⟩
  intro i j
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j).norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hD (φ n) i j).symm))

def exceptionalPlanes (G : Planes d M) (L : Directions d M) :=
  {z | ∃ i j, ⟪G i,z⟫ = 1 ∧ ⟪L i j,z⟫ = 0}

theorem away_from_planes {W : ℕ → Planes d M} {D : ℕ → Directions d M}
    {G : Planes d M} {L : Directions d M} {z : ℕ → Euc d} {a : Euc d}
    (hW : Tendsto W atTop (𝓝 G)) (hD : Tendsto D atTop (𝓝 L)) (hh : ∀ j, Meets (W j) (D j))
    (hz : Tendsto z atTop (𝓝 a)) (ha : a ∉ exceptionalPlanes G L) :
    ∀ᶠ n in atTop, z n ∉ crossings (W n) := by
  have he (i j : Fin M) : ∀ᶠ n in atTop,
      ¬ (⟪W n i,z n⟫ = 1 ∧ ⟪D n i j,z n⟫ = 0) := by
    have ht : Tendsto (fun n => (⟪W n i,z n⟫,⟪D n i j,z n⟫)) atTop
        (𝓝 (⟪G i,a⟫,⟪L i j,a⟫)) := ((tendsto_pi_nhds.mp hW i).inner hz).prodMk_nhds
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hD i) j).inner hz)
    have hn : (⟪G i,a⟫,⟪L i j,a⟫) ≠ (1,0) := fun h =>
      ha ⟨i,j,congrArg Prod.fst h,congrArg Prod.snd h⟩
    filter_upwards [ht.eventually (isClosed_singleton.isOpen_compl.mem_nhds (show _ ∈ ({((1:ℝ),(0:ℝ))} : Set (ℝ × ℝ))ᶜ from hn))] with n hn'
    exact fun h => hn' (Prod.ext h.1 h.2)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i))] with n hn
  rintro ⟨i,j,hne,hi,hj⟩
  exact hn i j ⟨hi,hh n i j hne _ hi hj⟩

end Stacks.Polytope
