-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.LocalInputs
public import Stacks.JetLimit

@[expose] public noncomputable section
open Drum Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Jets
variable {d : ℕ} {w : ℕ → Euc d} {b : Euc d}

theorem constants {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {a : E} (hu : Tendsto u atTop (𝓝 a)) (n : ℕ) :
    Through n w b (fun j _ => u j) (fun _ => a) := by
  cases n with
  | zero => exact Through.zero_iff.mpr hu
  | succ n =>
    refine Through.succ_iff.mpr ⟨hu,fun i _ => ?_⟩
    have he (a : E) : fderiv ℝ (fun _ : Euc d => a) = 0 := funext fun _ => fderiv_const_apply _
    simp only [he,iteratedFDeriv_zero,Pi.zero_apply]
    exact tendsto_const_nhds

theorem affine {c : ℕ → Euc d} {a : Euc d} {T : Bounded.Op d} {L : ℕ → Bounded.Op d}
    (hc : Tendsto c atTop (𝓝 a)) (hl : Tendsto L atTop (𝓝 T))
    (hw : Tendsto w atTop (𝓝 b)) (n : ℕ) :
    Through n w b (fun j z => c j + L j z) (fun z => a + T z) := by
  have hv := hc.add (Boxes.evaluate hl hw)
  cases n with
  | zero => exact Through.zero_iff.mpr hv
  | succ n =>
    refine Through.succ_iff.mpr ⟨hv,?_⟩
    have he (a : Euc d) (T : Bounded.Op d) :
        fderiv ℝ (fun z => a + T z) = fun _ => T :=
      funext fun z => (T.hasFDerivAt.const_add a).fderiv
    simp_rw [he]
    exact constants hl _

end Stacks.Jets

namespace Stacks.Stretch.Atlas

variable {d : ℕ} {x : ℕ → Test d} {U : Domain d} (A : Atlas x U)

/-- Relative to a moving point in physical space, in units of the
shortest length, return to the fixed limit via the inverse motion. -/
def view (j : ℕ) (z v : Euc d) :=
  (A.motion j).e.symm ((x j).A.symm z + (x j).reverseMap v)

theorem view_eq (j : ℕ) (z v : Euc d) :
    A.view j z v = A.back j (z + (x j).short • v) := by
  rw [view,back,map_add (x j).A.symm,map_smul (x j).A.symm]
  rfl

theorem view_mem (j : ℕ) (z v : Euc d) :
    A.view j z v ∈ U ↔ z + (x j).short • v ∈ (x j).D := by
  rw [A.view_eq,back,Test.D,(x j).A.image_eq_preimage_symm]
  have he : ((A.motion j).e.symm ⁻¹' U) = (x j).U :=
    ((A.motion j).e.image_eq_preimage_symm _).symm.trans (A.motion j).image
  exact Set.ext_iff.mp he _

theorem base_limit {z : ℕ → Euc d} {a : Euc d}
    (ha : Tendsto (fun j => A.back j (z j)) atTop (𝓝 a)) :
    Tendsto (fun j => (x j).A.symm (z j)) atTop (𝓝 a) := by
  have h := (Jets.forward A ha 0).value
  simpa only [back,Homeomorph.apply_symm_apply,id_eq] using h

/-- Smooth convergence in all orders along arbitrary converging evaluation
points. This uses the maps themselves, so exterior zeros of a defining
function cannot introduce spurious walls into the argument. -/
theorem view_jets {z : ℕ → Euc d} {a : Euc d} {T : Bounded.Op d}
    (ha : Tendsto (fun j => A.back j (z j)) atTop (𝓝 a))
    (ht : Tendsto (fun j => (x j).reverseMap) atTop (𝓝 T))
    {w : ℕ → Euc d} {b : Euc d} (hw : Tendsto w atTop (𝓝 b)) (n : ℕ) :
    Jets.Through n w b (fun j => A.view j (z j)) (fun u => a + T u) := by
  have hl := Jets.affine (A.base_limit ha) ht hw n
  exact (Jets.backward A hl.value n).comp (z := w) (a := b)
    (f := fun j u => (x j).A.symm (z j) + (x j).reverseMap u) (g := fun u => a + T u) hl
    (fun j => contDiff_const.add (x j).reverseMap.contDiff)
    (contDiff_const.add T.contDiff) (fun j _ => (A.motion j).backward.contDiffAt)
    (fun _ => contDiffAt_id)

theorem defining_jets {z : ℕ → Euc d} {a : Euc d} {T : Bounded.Op d}
    (ha : Tendsto (fun j => A.back j (z j)) atTop (𝓝 a))
    (ht : Tendsto (fun j => (x j).reverseMap) atTop (𝓝 T))
    {w : ℕ → Euc d} {b : Euc d} (hw : Tendsto w atTop (𝓝 b)) (n : ℕ) :
    Jets.Through n w b (fun j => A.f ∘ A.view j (z j)) (fun u => A.f (a + T u)) := by
  have hh := A.view_jets ha ht hw n
  exact (Jets.Through.fixed hh.value A.defines.1).comp (z := w) (a := b)
    (f := fun j => A.view j (z j)) (g := fun u => a + T u) hh
    (fun j => (A.motion j).backward.comp
      (contDiff_const.add (x j).reverseMap.contDiff))
    (contDiff_const.add T.contDiff) (fun _ _ => A.defines.1.contDiffAt)
    (fun _ => A.defines.1.contDiffAt)

end Stacks.Stretch.Atlas
