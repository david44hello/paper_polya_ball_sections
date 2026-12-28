-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyCompact
public import Stacks.John
public import Stacks.SmoothClaims

@[expose] public noncomputable section
open Drum Set MeasureTheory Filter Topology
namespace Stacks.Polytope
open Stretch

variable {d M : ℕ} {R : ℝ} {W : ℕ → Planes d M} {G : Planes d M}

theorem positions (d M : ℕ) (hd : 2 ≤ d) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (P : Body d M) (k : ℝ), 0 < k → Nonempty (Position P k R) := by
  obtain ⟨R,hR,h⟩ := John.normalize d hd
  refine ⟨R,hR,fun P k hk => ?_⟩
  have hg : IsBoundedPosOpen P.region :=
    ⟨P.isOpen,P.bounded,P.isOpen.measure_pos volume P.nonempty⟩
  obtain ⟨A,z,U,hu,hc,hi,ho,he⟩ := h P.region hg P.convex
  exact ⟨⟨⟨hd,U,hu,A,k,hk⟩,rfl,z,he,hc,hi,ho,hR⟩⟩

namespace Compact
variable (H : Compact W G R) {F : Frame d}
    {C : ℕ → (Euc F.m × Euc F.p) ≃L[ℝ] Euc d}
include H

theorem inside_chart (hC : ∀ z, Tendsto (fun j => C j z) atTop (𝓝 (F.chart z)))
    (K : Set (Euc F.m × Euc F.p)) (hs : K ⊆ F.body (cell G)) (hk : IsCompact K) :
    ∀ᶠ j in atTop, K ⊆ C j ⁻¹' cell (W j) := by
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  choose z hz hm using fun j => not_subset.mp (hbad j)
  obtain ⟨a,ha,ψ,hψ,hh⟩ := hk.tendsto_subseq hz
  have h := Boxes.evaluate ((Boxes.operator_limit hC).comp (hφ.comp hψ).tendsto_atTop) hh
  obtain ⟨j,hj⟩ := ((H.comp (hφ.comp hψ)).inner (hs ha) h).exists
  exact hm (ψ j) hj

theorem outside_chart (hC : ∀ z, Tendsto (fun j => C j z) atTop (𝓝 (F.chart z)))
    (D : Set (Euc F.m × Euc F.p)) (hs : closure (F.body (cell G)) ⊆ D) (ho : IsOpen D) :
    ∀ᶠ j in atTop, C j ⁻¹' cell (W j) ⊆ D := by
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  choose z hz hm using fun j => not_subset.mp (hbad j)
  let v := fun j => C (φ j) (z j)
  obtain ⟨a,_,ψ,hψ,hh⟩ := (isCompact_closedBall (0 : Euc d) R).tendsto_subseq (x := v)
    (fun j => Metric.ball_subset_closedBall (H.bounded _ (hz j)))
  have ha : a ∈ closure (cell G) := (H.comp (hφ.comp hψ)).outer hh fun j => hz (ψ j)
  have h := Boxes.evaluate ((Boxes.inverse_limit hC).comp (hφ.comp hψ).tendsto_atTop) hh
  have hw : F.chart.symm a ∈ D := by
    apply hs
    have he : F.body (cell G) = F.chart.symm '' cell G :=
      (F.chart.symm.image_eq_preimage_symm _).symm
    rw [he,show closure (F.chart.symm '' cell G) = F.chart.symm '' closure (cell G)
      from (F.chart.symm.toHomeomorph.image_closure _).symm]
    exact mem_image_of_mem _ ha
  obtain ⟨j,hj⟩ := (h.eventually (ho.mem_nhds hw)).exists
  exact hm (ψ j) (by simpa [Function.comp_def,v] using hj)

theorem chart_limit {x : ℕ → Test d} (hU : ∀ j, (x j).U = cell (W j))
    (ha : Splitting.Aligned x F) :
    Tendsto (fun j => vol (x j).D / ((x j).short^d * (x j).jacobian F.p))
      atTop (𝓝 (F.size (cell G))) := by
  rw [Splitting.volume_formula F H.good]
  have hv : Tendsto (fun j => vol (x j).U) atTop (𝓝 (vol (cell G))) := by
    simp_rw [hU]; exact H.volumes
  exact ((tendsto_finsetProd _ fun i _ => ha.1 i).mul hv).congr'
    (Eventually.of_forall fun j => (Splitting.normalized_volume _ F.dim).symm)

def table (F : Frame d) : Table F.m F.p where
  V := F.body (cell G)
  nonempty := ⟨0, by change F.chart 0 ∈ cell G; rw [map_zero]; intro i; simp⟩
  isOpen := F.body_open H.good
  convex := (cell_convex G).linear_preimage F.chart.toLinearEquiv.toLinearMap
  bounded := F.body_bounded H.good

end Compact
end Stacks.Polytope
