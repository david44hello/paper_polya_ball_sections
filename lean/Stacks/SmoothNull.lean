-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothOffset

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped ContDiff
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

/-- On a regular level the identity has a singular derivative relative
to that level. Apply the zero Jacobian estimate to the identity itself. -/
theorem level_null {S : Set (Euc d)} {f : Euc d → ℝ} (hs : ∀ x ∈ S, f x = 0)
    (hr : ∀ x ∈ S, ∃ L : Euc d →L[ℝ] ℝ, HasFDerivAt f L x ∧ ∃ v, L v ≠ 0) :
    volume S = 0 := by
  classical
  have hd : ∀ x, ∃ A : Euc d →L[ℝ] Euc d,
      x ∈ S → HasFDerivWithinAt id A S x ∧ A.det = 0 := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨L,hL,v,hv⟩ := hr x hx
      let e := (L v)⁻¹ • v
      let A := ContinuousLinearMap.id ℝ (Euc d) - L.smulRight e
      refine ⟨A,fun _ => ⟨?_,?_⟩⟩
      · have he : EqOn id (fun y => id y - f y • e) S := by
          intro y hy
          simp [hs y hy]
        exact ((hasFDerivAt_id (𝕜 := ℝ) x).sub (hL.smul_const e)).hasFDerivWithinAt.congr
          he (he hx)
      change LinearMap.det A.toLinearMap = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Ne,LinearMap.ker_eq_bot]
      intro hi
      have hz : A v = 0 := by
        change v - L v • ((L v)⁻¹ • v) = 0
        rw [smul_inv_smul₀ hv,sub_self]
      exact hv (by rw [hi (show A.toLinearMap v = A.toLinearMap 0 from hz.trans (map_zero A).symm),
        map_zero])
    exact ⟨0,fun h => (hx h).elim⟩
  choose A hA using hd
  simpa only [Set.image_id] using addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f := id) (f' := A) (s := S) (fun x hx => (hA x hx).1) (fun x hx => (hA x hx).2)

theorem Convergence.wall_null (H : Convergence P) (y : Euc d) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ c : Euc d ∂volume, H.a + H.T (y + b • c) ∉ frontier H.V := by
  rw [ae_iff]
  simp only [not_not]
  refine level_null (f := fun c => H.f (H.a + H.T (y + b • c)))
    (fun _ hx => Slabs.zero_on_frontier H.defines hx) ?_
  intro x hx
  obtain ⟨v,hv⟩ := H.model.regular (y+b • x) hx
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul b).const_add y
  have hu := (H.T.hasFDerivAt.comp x hd).const_add H.a
  refine ⟨_,(H.defines.1.differentiable (by simp) _).hasFDerivAt.comp x hu, b⁻¹ • v,?_⟩
  change fderiv ℝ H.f (H.a+H.T (y+b • x)) (H.T (b • (b⁻¹ • v))) ≠ 0
  rwa [smul_inv_smul₀ hb.ne']

end Stacks.Short
