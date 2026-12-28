-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Drum Real
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Stacks.SectionBV

/-! A test field for the distributional perimeter. Pair the forward and backward
segments before averaging. This keeps the scalar coefficient in [-1,1] and gives
the absolute first moment of a projection as the uniform bound for the field. -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

variable {f : F → ℝ} {K : Set F}

def jump (f : F → ℝ) (x v : F) : ℝ := 2 * f x - f (x + v) - f (x - v)

def kernel (f : F → ℝ) (x : F) (p : F × ℝ) : F :=
  (f (x - p.2 • p.1) - f (x + p.2 • p.1)) • p.1

def field (ν : Measure F) (K : Set F) (f : F → ℝ) (x : F) : F :=
  ∫ p in K ×ˢ Icc (0:ℝ) 1, kernel f x p ∂ν.prod volume

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem kernel_smooth (hd : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (Function.uncurry (kernel f)) := by
  unfold Function.uncurry kernel
  fun_prop

omit [FiniteDimensional ℝ F] [BorelSpace F] in
theorem field_support (ν : Measure F) (hK : IsCompact K) (hf : HasCompactSupport f) :
    HasCompactSupport (field ν K f) := by
  let P := tsupport f ×ˢ (K ×ˢ Icc (0 : ℝ) 1)
  have hp : IsCompact P :=
    (show IsCompact (tsupport f) from hf).prod (hK.prod isCompact_Icc)
  let a (p : F × F × ℝ) := p.1 + p.2.2 • p.2.1
  let b (p : F × F × ℝ) := p.1 - p.2.2 • p.2.1
  refine HasCompactSupport.intro ((hp.image (show Continuous a by unfold a; fun_prop)).union
    (hp.image (show Continuous b by unfold b; fun_prop))) ?_
  intro x hx
  apply setIntegral_eq_zero_of_forall_eq_zero
  rintro ⟨v,t⟩ ht
  have ha : f (x - t • v) = 0 := by
    by_contra hn
    exact hx (.inl ⟨(x - t • v,v,t), ⟨subset_tsupport f hn, ht⟩, sub_add_cancel _ _⟩)
  have hb : f (x + t • v) = 0 := by
    by_contra hn
    exact hx (.inr ⟨(x + t • v,v,t), ⟨subset_tsupport f hn, ht⟩, add_sub_cancel_right _ _⟩)
  simp [kernel, ha, hb]

variable (ν : Measure F) [IsFiniteMeasure ν]

theorem field_smooth (hK : IsCompact K) (hd : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (field ν K f) := by
  have hc := hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  exact ContDiff.parametric_integral (μ := ν.prod volume) (f := kernel f)
    hc Subset.rfl hc.measure_lt_top.ne (n := 1) (kernel_smooth hd)

theorem field_bound {c : ℝ} (hc : 0 ≤ c)
    (hm : ∀ n : F, ‖n‖ = 1 → Integrable (fun v => |⟪v,n⟫|) ν ∧
      (∫ v, |⟪v,n⟫| ∂ν) ≤ c)
    (hK : IsCompact K) (hd : ContDiff ℝ 1 f) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (x : F) : ‖field ν K f x‖ ≤ c := by
  let w := field ν K f x
  by_cases hw : w = 0
  · change ‖w‖ ≤ c
    rwa [hw, norm_zero]
  let n := ‖w‖⁻¹ • w
  have hn : ‖n‖ = 1 := norm_smul_inv_norm hw
  obtain ⟨hi, hb⟩ := hm n hn
  have he : ⟪n,w⟫ = ‖w‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hw)]
  have hp := hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have hk : Continuous (kernel f x) :=
    (kernel_smooth hd).continuous.comp (continuous_const.prodMk continuous_id)
  have hki : IntegrableOn (kernel f x) (K ×ˢ Icc (0:ℝ) 1) (ν.prod volume) :=
    hk.continuousOn.integrableOn_compact hp
  have ha : IntegrableOn (fun p : F × ℝ => |⟪p.1,n⟫|) (K ×ˢ Icc (0:ℝ) 1) (ν.prod volume) :=
    (show Continuous (fun p : F × ℝ => |⟪p.1,n⟫|) by fun_prop).continuousOn.integrableOn_compact hp
  calc
    ‖w‖ = ∫ p in K ×ˢ Icc (0:ℝ) 1, ⟪n, kernel f x p⟫ ∂ν.prod volume :=
      he.symm.trans (integral_inner hki n).symm
    _ ≤ ∫ p in K ×ˢ Icc (0:ℝ) 1, |⟪p.1,n⟫| ∂ν.prod volume := by
      refine integral_mono (Integrable.const_inner n hki) ha ?_
      intro p
      dsimp only [kernel]
      rw [real_inner_smul_right, real_inner_comm n]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      apply mul_le_of_le_one_left (abs_nonneg _)
      obtain ⟨hm₀,hm₁⟩ := hf (x - p.2 • p.1)
      obtain ⟨hp₀,hp₁⟩ := hf (x + p.2 • p.1)
      rw [abs_le]
      constructor <;> linarith
    _ = ∫ v in K, |⟪v,n⟫| ∂ν := by
      rw [setIntegral_prod _ ha]
      simp [volume_real_Icc]
    _ ≤ c := (setIntegral_le_integral hi (ae_of_all _ fun _ => abs_nonneg _)).trans hb

/-- Trace on endomorphisms, bundled for integration. -/
def tr (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    (F →L[ℝ] F) →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ F).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem kernel_deriv (hd : ContDiff ℝ 1 f) (x : F) (p : F × ℝ) :
    fderiv ℝ (fun y => kernel f y p) x =
      ((fderiv ℝ f (x - p.2 • p.1)) - (fderiv ℝ f (x + p.2 • p.1))).smulRight p.1 := by
  have h := hd.differentiable one_ne_zero
  have ha := (h _).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (p.2 • p.1))
  have hb := (h _).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (p.2 • p.1))
  simpa [Function.comp_def, kernel] using ((ha.sub hb).smul_const p.1).fderiv

omit [MeasurableSpace F] [BorelSpace F] in
theorem kernel_trace (hd : ContDiff ℝ 1 f) (x : F) (p : F × ℝ) :
    tr F (fderiv ℝ (fun y => kernel f y p) x) =
      fderiv ℝ f (x - p.2 • p.1) p.1 - fderiv ℝ f (x + p.2 • p.1) p.1 := by
  rw [kernel_deriv hd]
  exact LinearMap.trace_smulRight
    (fderiv ℝ f (x - p.2 • p.1) - fderiv ℝ f (x + p.2 • p.1)).toLinearMap p.1

omit [MeasurableSpace F] [BorelSpace F] in
theorem kernel_ftc (hd : ContDiff ℝ 1 f) (x v : F) :
    (∫ t in Icc (0:ℝ) 1, tr F (fderiv ℝ (fun y => kernel f y (v,t)) x)) = jump f x v := by
  let g (t : ℝ) := -(f (x - t • v) + f (x + t • v))
  let g' (t : ℝ) := fderiv ℝ f (x - t • v) v - fderiv ℝ f (x + t • v) v
  have hder (t : ℝ) : HasDerivAt g (g' t) t := by
    have h := hd.differentiable one_ne_zero
    have ht := (hasDerivAt_id' t).smul_const v
    have ha := (h _).hasFDerivAt.comp_hasDerivAt t (ht.const_sub x)
    have hb := (h _).hasFDerivAt.comp_hasDerivAt t (ht.const_add x)
    simpa [Function.comp_def, g, g', neg_add_rev, sub_eq_add_neg, add_comm] using! (ha.add hb).neg
  have hg' : Continuous g' := by
    have h := hd.continuous_fderiv one_ne_zero
    unfold g'
    fun_prop
  simp_rw [kernel_trace hd]
  change (∫ t in Icc (0:ℝ) 1, g' t) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hg'.intervalIntegrable _ _)]
  simp [g, jump]
  ring

theorem divergence_field (hK : IsCompact K) (hd : ContDiff ℝ 1 f) (x : F) :
    tr F (fderiv ℝ (field ν K f) x) = ∫ v in K, jump f x v ∂ν := by
  have hp := hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have hder := hasFDerivAt_integral_of_contDiffOn (μ := ν.prod volume) (f := kernel f)
    (x₀ := x) univ_mem hp hp.measure_lt_top.ne Subset.rfl (kernel_smooth hd).contDiffOn
  have hc : Continuous (fun p : F × ℝ => fderiv ℝ (fun y => kernel f y p) x) := by
    have h := hd.continuous_fderiv one_ne_zero
    simp_rw [kernel_deriv hd]
    fun_prop
  have hi : IntegrableOn (fun p : F × ℝ => fderiv ℝ (fun y => kernel f y p) x)
      (K ×ˢ Icc (0:ℝ) 1) (ν.prod volume) := hc.continuousOn.integrableOn_compact hp
  unfold field
  have ht : IntegrableOn (fun p : F × ℝ => tr F (fderiv ℝ (fun y => kernel f y p) x))
      (K ×ˢ Icc (0:ℝ) 1) (ν.prod volume) :=
    ((tr F).continuous.comp hc).continuousOn.integrableOn_compact hp
  rw [hder.fderiv, ← (tr F).integral_comp_comm hi, setIntegral_prod _ ht]
  simp_rw [kernel_ftc hd]

end Stacks.SectionBV
end
