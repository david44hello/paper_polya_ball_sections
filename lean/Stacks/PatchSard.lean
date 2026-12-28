-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchReduction
public import Stacks.InfimumAxes

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Stretch
variable {d m p : ℕ} {U : Domain d} {f : Euc d → ℝ}

def critical (U : Domain d) (f : Euc d → ℝ) (Q : Euc d →ₗ[ℝ] Euc p) :=
  {z ∈ frontier U | ¬ ∀ y, ∃ v, fderiv ℝ f z v = 0 ∧ Q v = y}

/-- The Sard property proved in SardSurface for a linear
map restricted to a regular hypersurface. Its tangent space is the kernel
of the differential of the defining function. -/
def Sard (d : ℕ) : Prop :=
  ∀ (U : Domain d) (f : Euc d → ℝ), Smooth U → Defines U f →
    ∀ (p : ℕ) (Q : Euc d →ₗ[ℝ] Euc p), volume (Q '' critical U f Q) = 0

/-- All points of the affine fiber through a which belong to the wall
have nonzero differential along the range of the limiting map. -/
def RegularAt (U : Domain d) (f : Euc d → ℝ) (T : Bounded.Op d) (a : Euc d) : Prop :=
  ∀ u, a + T u ∈ frontier U → ∃ v, fderiv ℝ f (a + T u) (T v) ≠ 0

theorem null_fibers (h : m+p=d) (F : Euc d ≃ₗ[ℝ] (Euc m × Euc p))
    {W : Set (Euc p)} (hw : volume W = 0) :
    volume {x | (F x).2 ∈ W} = 0 := by
  let S := (Prod.snd : Euc m × Euc p → Euc p) ⁻¹' W
  have hS : volume S = 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.preimage_null hw
  let P := Infimum.coords h
  have hp : volume (P ⁻¹' S) = 0 :=
    (Infimum.coords_vol h).quasiMeasurePreserving.preimage_null hS
  let L := P.toLinearEquiv.trans F.symm
  have he : {x | (F x).2 ∈ W} = L.toLinearMap '' (P ⁻¹' S) := by
    ext x
    change (F x).2 ∈ W ↔ x ∈ L '' (P ⁻¹' S)
    rw [L.image_eq_preimage_symm]
    change _ ↔ (P (P.symm (F x))).2 ∈ W
    rw [P.apply_symm_apply]
  rw [he,Measure.addHaar_image_linearMap,hp,mul_zero]

/-- Split by the range of T, without requiring simple singular values or
choosing a convergent family of singular vectors. -/
theorem quotient_map (T : Bounded.Op d) :
    ∃ (p : ℕ) (Q : Euc d →ₗ[ℝ] Euc p),
      (∀ z, Q z = 0 ↔ ∃ v, T v = z) ∧
      ∀ W : Set (Euc p), volume W = 0 → volume (Q ⁻¹' W) = 0 := by
  let H := T.toLinearMap.range
  obtain ⟨K,hK⟩ := H.exists_isCompl
  let m := Module.finrank ℝ H
  let p := Module.finrank ℝ K
  have h : m+p=d := (Submodule.finrank_add_eq_of_isCompl hK).trans finrank_euclideanSpace_fin
  let A := LinearEquiv.ofFinrankEq H (Euc m) (R := ℝ) finrank_euclideanSpace_fin.symm
  let B := LinearEquiv.ofFinrankEq K (Euc p) (R := ℝ) finrank_euclideanSpace_fin.symm
  let E := Submodule.prodEquivOfIsCompl H K hK
  let F := E.symm.trans (A.prodCongr B)
  let Q := (LinearMap.snd ℝ (Euc m) (Euc p)).comp F.toLinearMap
  refine ⟨p,Q,?_,fun W hw => null_fibers h F hw⟩
  intro z
  change B (E.symm z).2 = 0 ↔ z ∈ H
  rw [map_eq_zero_iff B B.injective]
  constructor
  · intro hz
    have he : ((E.symm z).1 : Euc d) + ((E.symm z).2 : Euc d) = z := E.apply_symm_apply _
    rw [hz,Submodule.coe_zero,add_zero] at he
    exact he ▸ (E.symm z).1.property
  · intro hz
    have he : E (⟨z,hz⟩,0) = z := by
      change z + ((0 : K) : Euc d) = z
      simp
    exact congrArg Prod.snd (E.symm_apply_eq.mpr he.symm)

theorem regular_ae (sard : Sard d) (hu : Smooth U) (hf : Defines U f) (T : Bounded.Op d) :
    volume {a | ¬ RegularAt U f T a} = 0 := by
  obtain ⟨p,Q,hQ,hnull⟩ := quotient_map T
  apply measure_mono_null _ (hnull _ (sard U f hu hf p Q))
  intro a ha
  by_contra hn
  apply ha
  intro u hwall
  have hq : Q (a + T u) = Q a := by rw [map_add,(hQ _).mpr ⟨u,rfl⟩,add_zero]
  have hr : ∀ y, ∃ v, fderiv ℝ f (a + T u) v = 0 ∧ Q v = y := by
    by_contra h
    exact hn ⟨a+T u,⟨hwall,h⟩,hq⟩
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp (hf.2.2 _ hwall)
  obtain ⟨w,hw,he⟩ := hr (Q v)
  obtain ⟨b,hb⟩ := (hQ (v-w)).mp (by rw [map_sub,he,sub_self])
  exact ⟨b,by rw [hb,map_sub,hw,sub_zero]; exact hv⟩

end Stacks.Stretch
