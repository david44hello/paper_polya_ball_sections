-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.GeneralReturn

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Billiard
variable {d : ℕ} {D : Set (Euc d)} {x v w : Euc d} {t : ℝ}

open Stacks.Polytope

def Standard (D : Set (Euc d)) :=
  (∃ w : Euc d, w ≠ 0 ∧ ∀ z, z ∉ D → ∀ s : ℝ, z + s • w ∉ D) ∨
    ∃ (T : Shape d) (a : Euc d), D = ell T a

abbrev Connections (d : ℕ) := Set (Euc d × Euc d × Direction d)

theorem Standard.diagonal (h : Standard D) (hd : 2 ≤ d) (ho : IsOpen D)
    {R : Connections d} (hc : IsClosed R)
    (hr : ∀ x ∈ D, ∀ dir : Direction d, (x,x,dir) ∈ R →
      ∃ t : ℝ, 0 < t ∧ Linked D x x dir.val t) :
    ∀ᵐ x : Euc d ∂volume, x ∈ D →
      ∀ᵐ dir : Direction d ∂(volume : Measure (Euc d)).toSphere, (x,x,dir) ∉ R := by
  let μ := (volume : Measure (Euc d)).toSphere
  have he : ∀ᵐ dir : Direction d ∂μ, ∀ᵐ x : Euc d ∂volume, x ∈ D → (x,x,dir) ∉ R := by
    rcases h with ⟨w,hw,hz⟩|⟨T,a,rfl⟩
    · let L := (innerSL ℝ w).toLinearMap
      have hl : L ≠ 0 := by
        intro h
        have h₀ : ⟪w,w⟫ = 0 := DFunLike.congr_fun h w
        exact hw (inner_self_eq_zero.mp h₀)
      have hn : L.ker ≠ ⊤ := fun h => hl (LinearMap.ker_eq_top.mp h)
      have hu : ∀ᵐ dir : Direction d ∂μ, dir.val ∉ L.ker := by
        rw [ae_iff]
        simpa only [not_not] using directions_null L.ker hn
      filter_upwards [hu] with dir hdir
      refine .of_forall fun x hx ha => ?_
      obtain ⟨t,ht,hh⟩ := hr _ hx dir ha
      have hp := hh.axial hz
      rw [real_inner_comm w dir.val] at hp
      exact hdir ((mul_eq_zero.mp (show t * ⟪w,dir.val⟫ = 0 by linarith)).resolve_left ht.ne')
    refine .of_forall fun dir => ?_
    have hv : dir.val ≠ 0 := Metric.ne_of_mem_sphere dir.property one_ne_zero
    filter_upwards [no_general_return T hd a hv] with x hx hi ha
    obtain ⟨t,ht,hh⟩ := hr _ hi dir ha
    exact hx hi t ht hh
  have hm : MeasurableSet {p : Direction d × Euc d | p.2 ∈ D → (p.2,p.2,p.1) ∉ R} := by
    simp only [imp_iff_not_or]
    exact (ho.measurableSet.preimage measurable_snd).compl.union
      ((hc.measurableSet.preimage (show Measurable (fun p : Direction d × Euc d =>
        (p.2,p.2,p.1)) by fun_prop)).compl)
  have ht := (Measure.ae_ae_comm (p := fun dir x => x ∈ D → (x,x,dir) ∉ R) hm).mp he
  exact ht.mono fun _ h hx => h.mono fun _ hdir => hdir hx

theorem separate {R : Connections d} (hc : IsClosed R) {dir : Direction d} (h : (x,x,dir) ∉ R) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ closedBall x r, ∀ v ∈ closedBall x r, (u,v,dir) ∉ R := by
  have ho : IsOpen {p : Euc d × Euc d | (p.1,p.2,dir) ∉ R} :=
    hc.isOpen_compl.preimage (show Continuous (fun p : Euc d × Euc d => (p.1,p.2,dir)) by fun_prop)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (x := (x,x)) h)
  refine ⟨r,hr,fun u hu v hv => hs (show (u,v) ∈ closedBall (x,x) r from ?_)⟩
  rw [mem_closedBall,Prod.dist_eq,max_le_iff]
  exact ⟨hu,hv⟩

end Stacks.Billiard
