-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroCap
public import Stacks.GeneralLimit

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Short Stacks.Jets Metric
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D K : Set (Euc d)} {U : ℕ → Set (Euc d)}

theorem region_caps {σ : ℝ} {P : ℕ → Problem d σ}
    (H : Convergence P) (y : Euc d) {b : ℝ} (hb : 0 < b) :
    AdmitsCaps (H.region y b) := by
  let L := b • H.T
  let a := H.a + H.T y
  have hg : (fun x => H.f (a + L x)) = fun x => H.f (H.a + H.T (y + b • x)) := by
    ext x
    simp [a,L,map_add,map_smul,add_assoc]
  have he : Stretch.Defines (H.region y b) (fun x => H.f (a+L x)) := by
    rw [hg]
    refine ⟨H.defines.1.comp (show ContDiff ℝ ∞ (fun x => H.a+H.T (y+b • x)) by fun_prop),?_,?_⟩
    · ext x
      simp only [Convergence.region,mem_setOf_eq,H.defines.2.1]
    intro x hx
    exact H.regular y hb ((H.frontier_iff y hb x).mp hx)
  obtain ⟨z,hz⟩ := H.model.nonempty
  refine caps H.smooth H.defines he ⟨b⁻¹ • (z-y),?_⟩
  change H.a + H.T (y + b • (b⁻¹ • (z-y))) ∈ H.V
  rw [smul_inv_smul₀ hb.ne',add_comm y (z-y),sub_add_cancel]
  exact hz

end Stacks.Micro
