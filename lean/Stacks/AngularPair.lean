-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PairProbe
public import Stacks.ProfileInterval
public import Stacks.AngularPolar
@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l m : ℕ} {R a : ℝ} {F G : ℂ → ℂ}


open Stacks.Pair
variable {c x : Euc n} {V Z : Euc n → ℂ} {δ : ℂ}

def realMoment (x : Euc n) (l : ℕ) (U : Euc n → ℝ) (r : ℝ) :=
  ∫ θ : Direction n, ⟪x,θ.val⟫^l * U (r • θ.val) ∂σ n

/-- Real projections of the two angular moments. The center, phase
and scale are fixed throughout. -/
def Match (a : ℝ) (c x : Euc n) (δ : ℂ) (l : ℕ)
    (V Z : Euc n → ℂ) (F G : ℂ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r →
    realMoment x l (row a c δ V) r = r^l * (F (r^2 : ℂ)).re ∧
    realMoment x l (fun p => row a c δ Z p/a) r = r^l * (G (r^2 : ℂ)).re

theorem moment_int {U : Euc n → ℝ} (hu : Continuous U) (r : ℝ) :
    Integrable (fun θ : Direction n => ⟪x,θ.val⟫^l * U (r • θ.val)) (σ n) := by
  have hc : Continuous (fun θ : Direction n => ⟪x,θ.val⟫^l * U (r • θ.val)) := by fun_prop
  apply integrableOn_univ.mp
  exact hc.continuousOn.integrableOn_compact isCompact_univ

theorem continuous_row (a : ℝ) (c : Euc n) (δ : ℂ) (hv : Continuous V) :
    Continuous (row a c δ V) := by unfold row phase; fun_prop

def polarValue (F G H K : ℂ → ℂ) (r : ℝ) :=
  scalar r (F (r^2 : ℂ)).re (G (r^2 : ℂ)).re (H (r^2 : ℂ)).re (K (r^2 : ℂ)).re

theorem project (hv : Continuous V) (hz : Continuous Z) (hm : Match a c x δ l V Z F G)
    (H K : ℂ → ℂ) {r : ℝ} (hr : 0 < r) :
    angular (probe a c x δ l V Z H K) r = r^(2*l) * polarValue F G H K r := by
  let X := (H (r^2 : ℂ)).re
  let Y := (K (r^2 : ℂ)).re
  let u := row a c δ V
  let z := fun p => row a c δ Z p/a
  let A := r^l * ((r^2-1)*X + √(max (1-r^2) 0)*Y)
  let B := r^l * (√(max (1-r^2) 0)*X - Y)
  have hu : Continuous u := continuous_row a c δ hv
  have hz' : Continuous z := (continuous_row a c δ hz).div_const a
  have hj (θ : Direction n) : probe a c x δ l V Z H K (r • θ.val) =
      A * (⟪x,θ.val⟫^l * u (r • θ.val)) + B * (⟪x,θ.val⟫^l * z (r • θ.val)) := by
    have hn : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    rw [probe,real_inner_smul_right,norm_smul,hn,mul_one,Real.norm_of_nonneg hr.le,mul_pow]
    unfold A B u z X Y scalar
    ring
  unfold angular
  simp_rw [hj]
  rw [integral_add ((moment_int hu _).const_mul _) ((moment_int hz' _).const_mul _),
    integral_const_mul,integral_const_mul]
  change A * realMoment x l u r + B * realMoment x l z r = _
  obtain ⟨h₁,h₂⟩ := hm r hr
  unfold u z
  rw [h₁,h₂,polarValue,scalar]
  unfold A B X Y
  ring

theorem from_moments (hn : 1 ≤ n) (hv : Continuous V) (hz : Continuous Z)
    (hm : Match a c x δ l V Z F G) (hf : ∀ r : ℝ, (F r).im = 0)
    (hg : ∀ r : ℝ, (G r).im = 0) {η : ℝ → ℝ}
    (h : Integrable (probe a c x δ l V Z (variationF η) (variationG η)) ∧
      (∫ p, probe a c x δ l V Z (variationF η) (variationG η) p) = 0) :
    spectralVariation (n+2*l) F G (variationF η) (variationG η) = 0 := by
  let m := n+2*l
  have : Nonempty (Fin m) := ⟨⟨0,by dsimp [m]; omega⟩⟩
  let f := polarValue F G (variationF η) (variationG η)
  have he : spectralVariation m F G (variationF η) (variationG η) =
      ∫ p : Euc m, f ‖p‖ := by
    apply integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [f,polarValue,scalar,hemisphereSymbol]
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,← Complex.ofReal_pow,
      hf,hg,one_pow,zero_mul,neg_zero,mul_zero,sub_zero]
  have hzero : (∫ r in Ioi (0:ℝ), r^(m-1) * f r) = 0 := by
    refine Eq.trans ?_ (h.2)
    rw [polar hn h.1]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [project hv hz hm _ _ hr, show m-1 = (n-1)+2*l by unfold m; omega, pow_add, mul_assoc]
  rw [he,integral_fun_norm_addHaar volume f]
  simp only [finrank_euclideanSpace_fin,smul_eq_mul,hzero,mul_zero,smul_zero]

end Stacks.Angular
