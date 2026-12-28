-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.GeneralTable
public import Stacks.SmoothNull

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Billiard Stacks.Polytope Stacks.Packets
open scoped ContDiff RealInnerProductSpace
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

namespace Convergence
variable (H : Convergence P) (y : Euc d) {b : ℝ}

def region (H : Convergence P) (y : Euc d) (b : ℝ) :=
  {x | H.a + H.T (y + b • x) ∈ H.V}

theorem region_open (b : ℝ) : IsOpen (H.region y b) :=
  H.smooth.1.1.preimage (show Continuous (fun x => H.a + H.T (y+b • x)) by fun_prop)

theorem region_standard (hb : 0 < b) : Standard (H.region y b) := by
  rcases H.model.kind with ⟨w,hw,he⟩|⟨hi,hD⟩
  · refine .inl ⟨w,hw,fun z hz s hs => hz ?_⟩
    simpa only [region,mem_setOf_eq,smul_add,map_add,map_smul,he,smul_zero,add_zero] using hs
  let A := (LinearMap.linearEquivOfInjective H.T.toLinearMap hi rfl).toContinuousLinearEquiv
  let B : Shape d := ContinuousLinearEquiv.smulLeft (Units.mk0 b hb.ne')
  refine .inr ⟨B.trans A,H.a+H.T y,?_⟩
  ext z
  change H.a + H.T (y + b • z) ∈ H.V ↔ ‖H.a + H.T y + H.T (b • z)‖ < 1
  rw [hD,Stretch.ball,mem_ball_zero_iff,map_add,add_assoc]

theorem regular (hb : 0 < b) {x : Euc d} (hx : H.a+H.T (y+b • x) ∈ frontier H.V) :
    fderiv ℝ (fun u => H.f (H.a+H.T (y+b • u))) x ≠ 0 := by
  obtain ⟨v,hv⟩ := H.model.regular (y+b • x) hx
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul b).const_add y
  have hu := (H.T.hasFDerivAt.comp x hd).const_add H.a
  have he := (H.defines.1.differentiable (by simp) _).hasFDerivAt.comp x hu
  intro hh
  have hz := DFunLike.congr_fun (he.fderiv.symm.trans hh) (b⁻¹ • v)
  change fderiv ℝ H.f (H.a+H.T (y+b • x)) (H.T (b • (b⁻¹ • v))) = 0 at hz
  rw [smul_inv_smul₀ hb.ne'] at hz
  exact hv hz

end Convergence
end Stacks.Short
