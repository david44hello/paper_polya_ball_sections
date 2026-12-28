-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.BoundedVolume
public import Stacks.StretchAxes
public import Stacks.SplitBasis

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff
namespace Stacks.Splitting
open Stretch

variable {m p d : ℕ} {U : Set (Euc d)} {x : ℕ → Test d}


open Bounded Infimum

def transverse (a : Test d) (m : ℕ) (i : Fin m) := a.ratio (d - i.val)

theorem transverse_pos (a : Test d) (m : ℕ) (i : Fin m) :
    0 < transverse a m i := zero_lt_one.trans_le (a.ratio_ge (Nat.sub_le _ _))

def moving (h : m+p=d) (a : Test d) :=
  chart h (orientation a) (transverse a m) (transverse_pos a m)

/-- At the j-th stretch, the normalized image of the moving chart is
isometric to a product with just the longitudinal axes expanded. -/
theorem moving_metric (h : m+p=d) (a : Test d) (v : Euc m) (w : Euc p) :
    ‖normalized a (moving h a (v,w))‖ ^ 2 =
      ‖v‖^2 + ∑ i : Fin p, a.ratio (p-i.val)^2 * (w i)^2 := by
  subst d
  let u := rescale (transverse a m) (transverse_pos a m) v
  let z := (coords (m := m) (p := p) (d := m+p) rfl).symm (u,w)
  change ‖normalized a (orientation a z)‖ ^ 2 = _
  rw [orientation_eq, Fin.sum_univ_add, EuclideanSpace.norm_sq_eq]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have he : z (Fin.castAdd p i) = v i / a.ratio (m+p-i.val) := by
      simp [z,coords,order,u,rescale,transverse]
    rw [he, Fin.val_castAdd, Real.norm_eq_abs,sq_abs,div_pow]
    exact mul_div_cancel₀ _ (pow_pos (transverse_pos a m i) 2).ne'
  · apply Finset.sum_congr rfl
    intro i _
    have he : z (Fin.natAdd m i) = w i := by simp [z,coords,order]
    rw [he,Fin.val_natAdd,show m+p-(m+i.val) = p-i.val by omega]

theorem moving_limit (h : m+p=d) (Q : Rotation d)
    (hQ : Tendsto (fun j => rotOp (orientation (x j))) atTop (𝓝 (rotOp Q)))
    (B : Fin m → ℝ) (hB : ∀ i, 0 < B i)
    (ht : ∀ i, Tendsto (fun j => transverse (x j) m i) atTop (𝓝 (B i)))
    (z : Euc m × Euc p) :
    Tendsto (fun j => moving h (x j) z) atTop (𝓝 (chart h Q B hB z)) := by
  have hu : Tendsto (fun j => rescale (transverse (x j) m) (transverse_pos (x j) m) z.1)
      atTop (𝓝 (rescale B hB z.1)) := by
    have he : Tendsto (fun j i => z.1 i / transverse (x j) m i) atTop
        (𝓝 (fun i => z.1 i / B i)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.div (ht i) (hB i).ne'
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).tendsto _).comp he
  have hv := ((coords h).symm.continuous.tendsto _).comp
    (hu.prodMk_nhds (tendsto_const_nhds (x := z.2)))
  have hc : Continuous (fun t : Op d × Euc d => t.1 t.2) := by fun_prop
  exact (hc.tendsto _).comp (hQ.prodMk_nhds hv)

/-- In these coordinates the indicated frame and subsequence are fixed
before any box estimates are requested. -/
def Aligned (x : ℕ → Test d) (F : Frame d) : Prop :=
  (∀ i : Fin F.m, Tendsto (fun j => (x j).ratio (d-i.val)) atTop (𝓝 (F.B i))) ∧
  (∀ z, Tendsto (fun j => moving F.dim (x j) z) atTop (𝓝 (F.chart z)))

theorem select (hs : Split x p) :
    ∃ (F : Frame d) (φ : ℕ → ℕ), F.p = p ∧ StrictMono φ ∧ Aligned (x ∘ φ) F := by
  let m := d-p
  have hm : 0 < m := Nat.sub_pos_of_lt hs.hd
  have h : m+p=d := Nat.sub_add_cancel hs.hd.le
  choose B hlo hb using fun i : Fin m => hs.finite (d-i.val)
    (by omega) (Nat.sub_le _ _)
  have hpos (i) : 0 < B i := zero_lt_one.trans_le (hlo i)
  have hsort : Monotone B := by
    intro i j hij
    exact le_of_tendsto_of_tendsto' (hb i) (hb j)
      (fun l => (x l).ratio_anti (Nat.sub_le_sub_left hij _))
  have hfirst : B ⟨0,hm⟩ = 1 := by
    refine tendsto_nhds_unique (hb ⟨0,hm⟩) ?_
    simpa only [Nat.sub_zero, Test.ratio_last] using
      (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)))
  obtain ⟨Q,φ,hφ,hq⟩ := compact_rotation (fun j => orientation (x j))
  let F : Frame d := ⟨m,p,hm,hs.hp,h,B,hsort,hfirst,chart h Q B hpos,chart_metric h Q B hpos⟩
  have ht (i) := (hb i).comp hφ.tendsto_atTop
  exact ⟨F,φ,rfl,hφ,ht,moving_limit h Q hq B hpos ht⟩

end Stacks.Splitting
