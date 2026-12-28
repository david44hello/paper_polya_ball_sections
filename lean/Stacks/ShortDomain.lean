-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ShortUnits
public import Stacks.Resize

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Stretch
open scoped ContDiff
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ}

theorem Problem.scaled_smooth (P : Problem d σ) (hs : 0 < σ)
    {f : Euc d → ℝ} (hf : Defines P.D f) : Smooth P.domainInUnits := by
  have hr := P.length_pos hs
  let u := fun x : Euc d => P.length⁻¹ • (x-P.a)
  have hu : Continuous u := by unfold u;fun_prop
  have h : P.domainInUnits ⊆ u '' closure P.D := by
    intro x hx
    refine ⟨P.map x,subset_closure hx,?_⟩
    simp only [u,map,add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  have hb := (P.domain.2.1.isCompact_closure.image hu).isBounded.subset h
  obtain ⟨T,_⟩ := P.spectrum.resize P.a hr
  have hc : ContDiff ℝ ∞ (f ∘ P.map) := hf.1.comp (by unfold map;fun_prop)
  refine ⟨⟨T.domain.1,hb,T.domain.2.1⟩,hb.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure,f ∘ P.map,hc,?_,?_⟩
  · unfold domainInUnits
    rw [hf.2.1]
    rfl
  intro x hx he
  have hw := P.map_cont.frontier_preimage_subset P.D hx
  apply hf.2.2 _ hw
  change fderiv ℝ (fun z => f (P.a + P.length • z)) x = 0 at he
  rw [fderiv_comp_smul (f := fun z => f (P.a + z)) P.length,fderiv_comp_add_left,
    smul_eq_zero] at he
  exact he.resolve_left hr.ne'

theorem smooth_at {x : ℕ → Stretch.Test d} {U : Stretch.Domain d} (A : Atlas x U)
    (j : ℕ) (i : Fin (A.P j).n) : Smooth (patch A j i).domainInUnits :=
  (patch A j i).scaled_smooth A.size.pos ((x j).pull_defines (A.grid j).data.collar.defines)

end Stacks.Short
