-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyShape

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
namespace Stacks.Polytope.Compact

open Stretch
variable {d M : ℕ} {x : ℕ → Test d} {R k : ℝ} {W : ℕ → Planes d M} {G : Planes d M}
  {F : Frame d} (H : Compact W G R)
include H

theorem count_limit (hU : ∀ j, (x j).U = cell (W j)) (hs : Split x F.p)
    (ha : Splitting.Aligned x F) (hk : 0 < k) (ht : Tendsto (fun j => (x j).freq) atTop (𝓝 k)) :
    Tendsto (fun j => Stretch.count (x j).D (x j).k / (x j).jacobian F.p)
      atTop (𝓝 (F.model (cell G) k)) := by
  let C := fun j => Splitting.moving F.dim (x j)
  let L := fun j (i : Fin F.p) => (x j).ratio (F.p-i.val)
  have hl (i : Fin F.p) : Tendsto (fun j => L j i) atTop atTop :=
    hs.long _ (by omega) (Nat.sub_le _ _)
  have hp (j) (i : Fin F.p) : 0 < L j i :=
    zero_lt_one.trans_le ((x j).ratio_ge ((Nat.sub_le _ _).trans hs.hd.le))
  let A := fun j => Boxes.diagonal (L j)
  let V := fun j => C j ⁻¹' cell (W j)
  have good (j) : IsBoundedPosOpen (Boxes.region F.dim (A j) (V j)) := by
    let B := (Boxes.undo F.dim (A j)).trans (C j)
    have he : Boxes.region F.dim (A j) (V j) = B.symm '' cell (W j) :=
      (B.symm.image_eq_preimage_symm (cell (W j))).symm
    rw [he,← hU]
    exact Boxes.good_map _ (x j).hU
  let B : Boxes.Run d F.m F.p :=
    ⟨F.dim,F.hm,F.hp,A,Boxes.diagonal_expands hl,V,good,fun j => (x j).freq,k,hk,ht⟩
  have hshape : Boxes.Shape B (F.body (cell G)) :=
    ⟨F.body_open H.good,F.body_bounded H.good,H.inside_chart ha.2,H.outside_chart ha.2⟩
  have hreg := Boxes.regular_convex F.hm F.hp (H.table F) k
  refine (hshape.law hreg).congr' (Eventually.of_forall fun j => ?_)
  change Stretch.count (Boxes.region F.dim (A j) (C j ⁻¹' cell (W j))) (x j).freq /
    Boxes.jac (Boxes.diagonal (L j)) = _
  rw [Boxes.diagonal_volume (hp j),← hU,← Boxes.normalize _ _ _ _
    (Boxes.fit_diagonal _ _ _ (hp j) (Splitting.moving_metric F.dim (x j)))]
  exact congrArg (Stretch.count (x j).D (x j).k / ·) (Splitting.jacobian (p := F.p) (x j))

theorem ratio_limit (hU : ∀ j, (x j).U = cell (W j)) (hs : Split x F.p)
    (ha : Splitting.Aligned x F) (hk : 0 < k) (ht : Tendsto (fun j => (x j).freq) atTop (𝓝 k)) :
    Tendsto (fun j => Stretch.count (x j).D (x j).k / (x j).weight) atTop
      (𝓝 (F.model (cell G) k / (F.size (cell G) * k^d))) := by
  have hw : Tendsto (fun j => (x j).weight / (x j).jacobian F.p) atTop
      (𝓝 (F.size (cell G) * k^d)) := by
    refine ((H.chart_limit hU ha).mul (ht.pow d)).congr' (Eventually.of_forall fun j => ?_)
    have hp := (x j).short_pos
    have hj := (x j).jacobian_pos hs.hd.le
    simp only [Test.freq,Test.weight,mul_pow]
    field_simp
  refine ((H.count_limit hU hs ha hk ht).div hw
    (mul_pos (F.size_pos H.good) (pow_pos hk _)).ne').congr' (Eventually.of_forall fun j => ?_)
  exact div_div_div_cancel_right₀ ((x j).jacobian_pos hs.hd.le).ne' _ _

theorem escaping {x : ℕ → Test d} (hU : ∀ j, (x j).U = cell (W j))
    (hl : Long x 1) (hk : 0 < k) (ht : Tendsto (fun j => (x j).freq) atTop (𝓝 k)) :
    ∃ (F : Frame d) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => Stretch.count (x (φ j)).D (x (φ j)).k / (x (φ j)).weight) atTop
        (𝓝 (F.model (cell G) k / (F.size (cell G) * k^d))) := by
  obtain ⟨φ,p,hφ,_,hs⟩ := split_axes le_rfl (x 0).hd hl
  obtain ⟨F,ψ,rfl,hψ,ha⟩ := Splitting.select hs
  have h := hφ.comp hψ
  exact ⟨F,φ ∘ ψ,h,(H.comp h).ratio_limit (fun j => hU _) (Splitting.split_comp hs hψ)
    ha hk (ht.comp h.tendsto_atTop)⟩

omit H in
theorem strict {G : Planes 3 M} {W : ℕ → Planes 3 M} (H : Compact W G R)
    (tw : PlanarCount) (F : Frame 3) (hk : 0 < k) :
    F.model (cell G) k / (F.size (cell G) * k^3) < Polytope.c 3 := by
  have h : PositiveProfiles (cell G) 1 := by
    refine Profile.count_profiles H.good ?_
    intro F hp y hy
    have hm : F.m = 2 := by have := F.dim; omega
    have H' : ∀ S : Stretch.Domain F.m, IsBoundedPosOpen S → Convex ℝ S → Polya S := by
      rw [hm]; exact tw
    exact H' _ (F.fiber_domain H.good hy) (F.fiber_convex (cell_convex _) y)
  apply (div_lt_iff₀ (mul_pos (F.size_pos H.good) (pow_pos hk _))).mpr
  rw [← mul_assoc]
  exact (F.profile_pos_iff H.good hk).mp (h F F.hp k hk (Infimum.approximate F H.good k).1)

end Stacks.Polytope.Compact
