-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.BoundedVolume
public import Stacks.StretchAxes
public import Stacks.SplitVolume
public import Stacks.InfimumAxes

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff
namespace Stacks.Splitting
open Stretch

variable {m p d : ℕ} {U : Set (Euc d)} {x : ℕ → Test d}


open Infimum

theorem volume_formula (F : Frame d) (hu : IsBoundedPosOpen U) :
    F.size U = (∏ i, F.B i) * vol U := by
  let r := F.B ⟨F.m-1,by have := F.hm; omega⟩
  have hr : 0 < r := by
    apply zero_lt_one.trans_le
    rw [← F.first]
    apply F.sorted
    exact Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hb (i) : F.B i ≤ r := F.sorted (Fin.mk_le_mk.mpr (by omega))
  have h := image_volume (stretch F r hr) U F.dim
  rw [stretch_vol F hu hr] at h
  have hl : (∏ i ∈ Finset.range F.p, axis (stretch F r hr) (i+1)) = r^F.p := by
    rw [Finset.prod_congr rfl (g := fun _ => r) (fun i hi =>
      (stretch_axis F hr hb).2 _ (by omega) (Finset.mem_range.mp hi)),Finset.prod_const,
      Finset.card_range]
  simp only [hl,finite_axis F hr hb,mul_assoc] at h
  exact mul_left_cancel₀ (pow_pos hr F.p).ne' h

theorem limit_volume (F : Frame d) (hu : Limit x U)
    (hb : ∀ i : Fin F.m, Tendsto (fun j => (x j).ratio (d-i.val)) atTop (𝓝 (F.B i))) :
    Tendsto (fun j => vol (x j).D / ((x j).short^d * (x j).jacobian F.p))
      atTop (𝓝 (F.size U)) := by
  rw [volume_formula F hu.smooth.1]
  exact ((tendsto_finsetProd _ fun i _ => hb i).mul (original_volume hu)).congr'
    (Eventually.of_forall fun j => (normalized_volume (x j) F.dim).symm)

end Stacks.Splitting
