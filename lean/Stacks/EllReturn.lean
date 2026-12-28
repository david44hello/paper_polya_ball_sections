-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EllGrazing
public import Stacks.EllZero

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace
namespace Stacks.Billiard

variable {d : ℕ}
variable (T : Shape d) (p : State d)

/-- Fix any nonzero incoming velocity. Almost every interior position
in ball coordinates avoids even the velocity constraint for a return,
simultaneously for every positive number of reflections. -/
theorem no_velocity_return (hd : 2 ≤ d) {v : Euc d} (hv : v ≠ 0) :
    ∀ᵐ x : Euc d ∂volume, x ∈ Metric.ball (0 : Euc d) 1 →
      ∀ n : ℕ, (site T v x (n+1)).2 ≠ v := by
  obtain ⟨y,hy⟩ := grazing T hd hv
  have h (n : ℕ) : ∀ᵐ x : Euc d ∂volume, x ∈ Metric.ball (0 : Euc d) 1 →
      (site T v x (n+1)).2 ≠ v := by
    apply null_equal _ (hy.witness n)
    intro x hx
    exact analyticAt_snd.comp (analytic_site T hv (n+1) x hx)
  filter_upwards [ae_all_iff.mpr h] with x hx hm n
  exact hx n hm

/-- Transfer to any translated ellipsoid, for the original velocity. -/
theorem no_return (hd : 2 ≤ d) (a : Euc d) {v : Euc d} (hv : v ≠ 0) :
    ∀ᵐ z : Euc d ∂volume, a + T z ∈ Metric.ball (0 : Euc d) 1 →
      ∀ n : ℕ, (site T v (a + T z) (n+1)).2 ≠ v := by
  have ha := (measurePreserving_add_left volume a).quasiMeasurePreserving.ae
    (no_velocity_return T hd hv)
  rw [ae_iff] at ha ⊢
  let V := {x : Euc d | ¬ (a+x ∈ Metric.ball (0 : Euc d) 1 →
    ∀ n : ℕ, (site T v (a+x) (n+1)).2 ≠ v)}
  change volume (T ⁻¹' V) = 0
  change volume V = 0 at ha
  have he : T ⁻¹' V = T.symm '' V := (T.symm.image_eq_preimage_symm V).symm
  rw [he,Measure.addHaar_image_continuousLinearEquiv,ha,mul_zero]

end Stacks.Billiard
