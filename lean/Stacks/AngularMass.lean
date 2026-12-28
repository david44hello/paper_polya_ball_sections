-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PairProbe
public import Stacks.ProfileInterval
public import Stacks.AngularBridge
@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l m : ℕ} {R a : ℝ} {F G : ℂ → ℂ}


open Stacks.Pair

theorem shells (hn : 1 ≤ n) {g : Euc n → ℝ} (hg : Integrable g) :
    IntegrableOn (fun r => r^(n-1) * angular g r) (Ioi 0) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let U := homeomorphUnitSphereProd (Euc n)
  let H := fun y : Direction n × Ioi (0:ℝ) => g (y.2.val • y.1.val)
  have hm := (volume : Measure (Euc n)).measurePreserving_homeomorphUnitSphereProd
  have he : H ∘ U = g ∘ (Subtype.val : ({0}ᶜ : Set (Euc n)) → Euc n) := by
    funext x
    exact congrArg g (congrArg Subtype.val (U.symm_apply_apply x))
  have hi : Integrable H ((σ n).prod (Measure.volumeIoiPow (n-1))) := by
    have hh := (hm.integrable_comp_emb (g := H) U.measurableEmbedding).mp
    rw [finrank_euclideanSpace_fin] at hh
    apply hh
    rw [he]
    exact (integrableOn_iff_comap_subtypeVal (by measurability)).mp hg.integrableOn
  have hc : Integrable (fun y : Ioi (0:ℝ) => angular g y.val)
      (Measure.volumeIoiPow (n-1)) := hi.integral_prod_right
  rw [Measure.volumeIoiPow,integrable_withDensity_iff_integrable_smul'] at hc
  · rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
    apply hc.congr
    refine ae_of_all _ fun r => ?_
    simp only [Function.comp_apply,ENNReal.toReal_ofReal (pow_nonneg r.property.le _),smul_eq_mul]
  · fun_prop
  · simp

theorem moment_bound (hn : 1 ≤ n) (x : Euc n) (l : ℕ) {f : Euc n → ℝ}
    (hf : Continuous f) (r : ℝ) :
    (realMoment x l f r)^2 ≤ ((σ n).real univ * (‖x‖^l)^2) *
      angular (fun p => (f p)^2) r := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nonempty (Direction n) :=
    Set.nonempty_coe_sort.mpr (NormedSpace.sphere_nonempty.mpr zero_le_one)
  let M := (σ n).real univ
  have hM : 0 < M := ENNReal.toReal_pos
    (isOpen_univ.measure_pos (σ n) univ_nonempty).ne' (measure_ne_top _ _)
  let u := fun θ : Direction n => ⟪x,θ.val⟫^l * f (r • θ.val)
  let v := fun θ : Direction n => f (r • θ.val)^2
  have hi : Integrable u (σ n) := moment_int hf _
  have hv : Integrable v (σ n) := by
    apply integrableOn_univ.mp
    exact (show Continuous v by unfold v; fun_prop).continuousOn.integrableOn_compact isCompact_univ
  let b := realMoment x l f r
  have he : 2*b*(∫ θ, u θ ∂σ n) - (b^2/M)*M ≤ M * (‖x‖^l)^2 * ∫ θ, v θ ∂σ n := by
    have hconst : Integrable (fun _ : Direction n => b^2/M) (σ n) := integrable_const _
    have hbound (θ : Direction n) :
        2*b*u θ - b^2/M ≤ M * (‖x‖^l)^2 * v θ := by
      have hθ : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
      have hu : (u θ)^2 ≤ (‖x‖^l)^2 * v θ := by
        have h := abs_real_inner_le_norm x θ.val
        rw [hθ,mul_one] at h
        unfold u v
        rw [mul_pow,← sq_abs (⟪x,θ.val⟫^l),abs_pow]
        gcongr
      rw [sub_le_iff_le_add]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg M),sq_nonneg (M*u θ-b)]
    have hh := integral_mono ((hi.const_mul (2*b)).sub hconst)
      (hv.const_mul (M*(‖x‖^l)^2)) hbound
    simp only [Pi.sub_apply,integral_sub (hi.const_mul (2*b)) hconst,
      integral_const_mul,integral_const,smul_eq_mul] at hh
    simpa only [M,mul_comm (b^2/_)] using hh
  rw [div_mul_cancel₀ _ hM.ne'] at he
  change 2*b*b-b^2 ≤ M * (‖x‖^l)^2 * angular (fun p => (f p)^2) r at he
  rw [show 2*b*b-b^2 = b^2 by ring, mul_assoc] at he
  rwa [mul_assoc]

end Stacks.Angular
