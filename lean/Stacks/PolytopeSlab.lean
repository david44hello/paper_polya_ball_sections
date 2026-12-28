-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.PolytopeSpectral

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped Pointwise RealInnerProductSpace

namespace Stacks.Polytope

/-! ### A common low-frequency cutoff

Averaging one hypothetical deep point per wall gives a contradiction to
the inradius. Integration by parts in the resulting slab then gives a
Poincaré inequality directly on the variational core.
-/

open scoped ContDiff

variable {d M : ℕ}

theorem Body.slab (P : Body d M) :
    ∃ i, ∀ x ∈ P.region, P.gap i x ≤ M * P.inradius := by
  by_contra! h
  choose z hz hdeep using h
  let x := (P.n : ℝ)⁻¹ • ∑ i, z i
  have hn : 0 < (P.n : ℝ) := by exact_mod_cast P.npos
  have deep (i) : P.inradius < P.gap i x := by
    have he : P.gap i x * P.n = ∑ j, P.gap i (z j) := by
      simp only [gap,x,inner_smul_right,inner_sum,Finset.sum_sub_distrib,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    rw [← mul_lt_mul_iff_left₀ hn, he]
    have hr := P.radius_pos
    have hle : (P.n : ℝ) ≤ M := by exact_mod_cast P.bound
    exact lt_of_le_of_lt (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle hr.le)
      ((hdeep i).trans_le (Finset.single_le_sum
        (fun j _ => (P.mem_region.mp (hz j) i).le) (Finset.mem_univ i)))
  have hm : x ∈ P.layer P.inradius := by
    rw [P.layer_full,P.mem_region]
    exact fun i => P.radius_pos.trans (deep i)
  obtain ⟨i,hi⟩ := hm.2
  exact (deep i).not_ge hi

theorem directional_sq_le (u : Euc d → ℝ) (x v : Euc d) (hv : ‖v‖ = 1) :
    (fderiv ℝ u x v)^2 ≤ gradSq u x := by
  have he : v = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : Euc d) := by
    ext j
    simp [Pi.single_apply]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => v i) (fun i => pd i u x)
  rw [← EuclideanSpace.real_norm_sq_eq, hv, one_pow, one_mul] at hs
  conv_lhs => rw [he, map_sum]
  simpa only [map_smul, smul_eq_mul, pd, gradSq] using hs

theorem square_integrable {u : Euc d → ℝ} (hc : Continuous u) (hs : HasCompactSupport u) :
    Integrable (fun x => u x ^ 2) := by
  exact (show Continuous (fun x => u x ^ 2) from hc.pow 2).integrable_of_hasCompactSupport
    (hs.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num))

theorem directional_compact {u : Euc d → ℝ} (hs : HasCompactSupport u) (v : Euc d) :
    HasCompactSupport (fun x => fderiv ℝ u x v) :=
  (hs.fderiv ℝ).comp_left (g := fun A : Euc d →L[ℝ] ℝ => A v) rfl

theorem gradSq_integrable {D : Set (Euc d)} {u : Euc d → ℝ} (hu : u ∈ testFunctions D) :
    Integrable (gradSq u) := by
  apply integrable_finsetSum
  intro i _
  exact square_integrable ((hu.1.continuous_fderiv (by simp)).clm_apply continuous_const)
    (directional_compact hu.2.1 _)

theorem mass_pos {D : Set (Euc d)} {u : Euc d → ℝ} (hu : u ∈ testFunctions D)
    (hn : u ≠ 0) : 0 < mass u := by
  apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (u x))
    (square_integrable hu.1.continuous hu.2.1)).mpr
  apply (show Continuous (fun x => u x ^ 2) from hu.1.continuous.pow 2).isOpen_support.measure_pos volume
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  exact ⟨x,pow_ne_zero _ hx⟩

theorem Body.gap_deriv (P : Body d M) (i : Fin P.n) (x : Euc d) :
    HasFDerivAt (P.gap i) (-(innerSL ℝ (P.normal i))) x :=
  (innerSL ℝ (P.normal i)).hasFDerivAt.const_sub _

/-- Slab Poincaré inequality on the exact test function space in Core. -/
theorem Body.poincare (P : Body d M) {u : Euc d → ℝ} (hu : u ∈ testFunctions P.region) :
    mass u ≤ 4 * (M * P.inradius)^2 * energy u := by
  obtain ⟨i,hslab⟩ := P.slab
  let v := P.normal i
  let g := fun x => u x ^ 2
  let W := M * P.inradius
  have hv : ‖v‖ = 1 := P.unit _
  have hc : ContDiff ℝ ∞ g := hu.1.pow 2
  have hs : HasCompactSupport g :=
    hu.2.1.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
  have hi : Integrable g := square_integrable hu.1.continuous hu.2.1
  have hder (x) : fderiv ℝ (P.gap i) x v = -1 := by
    rw [(P.gap_deriv i x).fderiv]
    change -⟪P.normal i, v⟫ = -1
    simp [v,P.unit]
  have h₁ : Integrable (fun x => fderiv ℝ (P.gap i) x v * g x) := by
    simp only [hder, neg_one_mul]
    exact hi.neg
  have h₂ : Integrable (fun x => P.gap i x * fderiv ℝ g x v) :=
    ((P.gap_continuous i).mul ((hc.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (directional_compact hs v).mul_left
  have h₃ : Integrable (fun x => P.gap i x * g x) :=
    ((P.gap_continuous i).mul hc.continuous).integrable_of_hasCompactSupport hs.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun x _ => (P.gap_deriv i x).differentiableAt)
    (fun x _ => hc.differentiable (by simp) x)
  simp only [hder, neg_one_mul,integral_neg,neg_neg] at he
  have hm : (∫ x, P.gap i x * fderiv ℝ g x v) ≤
      ∫ x, (1/2 : ℝ) * g x + (2*W^2) * gradSq u x := by
    refine integral_mono h₂ ((hi.const_mul _).add ((gradSq_integrable hu).const_mul _)) ?_
    intro x
    change P.gap i x * fderiv ℝ g x v ≤ (1/2 : ℝ) * g x + 2 * W^2 * gradSq u x
    have hg := directional_sq_le u x v hv
    unfold g
    rw [fderiv_fun_pow 2 (hu.1.differentiable (by simp) x)]
    change P.gap i x * (((2 : ℕ) • u x ^ (2 - 1 : ℕ)) • (fderiv ℝ u x v)) ≤ _
    simp only [smul_eq_mul,nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    by_cases hx : u x = 0
    · simp only [hx,mul_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,zero_add]
      exact mul_nonneg (by positivity) ((sq_nonneg _).trans hg)
    have hmem := hu.2.2 (subset_tsupport u hx)
    have hgap : P.gap i x ^ 2 ≤ W^2 :=
      pow_le_pow_left₀ (P.mem_region.mp hmem i).le (hslab x hmem) _
    have hh := mul_le_mul hgap hg (sq_nonneg _) (sq_nonneg _)
    linarith [sq_nonneg (u x - 2 * P.gap i x * fderiv ℝ u x v)]
  rw [he,integral_add (hi.const_mul _) ((gradSq_integrable hu).const_mul _),
    integral_const_mul,integral_const_mul] at hm
  change (∫ x, g x) ≤ 4 * W^2 * ∫ x, gradSq u x
  linarith


theorem Body.eigenvalue_floor (P : Body d M) (j : ℕ)
    (hf : {i | dirichletEig0 P.region i ≤ 0}.Finite) :
    1 / (4 * (M * P.inradius)^2) ≤ dirichletEig0 P.region j := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast P.npos.trans_le P.bound
  have hr := P.radius_pos
  apply le_csInf (trialBounds_nonempty le_rfl hf j)
  rintro a ⟨V,hV,hj,ha⟩
  have : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ hj
  have : Nontrivial V := (Module.finrank_pos_iff_of_free ℝ V).mp (by omega)
  obtain ⟨u,hu⟩ := exists_ne (0 : V)
  have hu' : (u : Euc d → ℝ) ≠ 0 := fun h => hu (Subtype.ext h)
  have hp := mass_pos (hV u.property) hu'
  have he := (P.poincare (hV u.property)).trans
    (mul_le_mul_of_nonneg_left (ha u u.property) (by positivity))
  rw [div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (by linarith) hp

/-- A dimensionless low-frequency interval, uniform over the whole class. -/
theorem Body.zero_count (P : Body d M) (hd : 0 < d) (hw : UniformWeyl d M)
    {k : ℝ} (hk : 0 < k) (hl : k * P.inradius ≤ 1 / (4 * M)) : P.N k = 0 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast P.npos.trans_le P.bound
  have hr := P.radius_pos
  have hh := (le_div_iff₀ (by positivity)).mp hl
  have hs : 2 * (M * P.inradius) * k < 1 := by linarith
  have he : k^2 < 1 / (4 * (M * P.inradius)^2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [sq_lt_sq₀ (show 0 ≤ 2 * (M * P.inradius) * k by positivity) zero_le_one |>.mpr hs]
  have hem : {i | dirichletEig0 P.region i ≤ k^2} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro i hi
    exact (he.trans_le (P.eigenvalue_floor i (hw.finite_sublevel hd P 0))).not_ge hi
  simp only [Body.N,dirichletCount,ite_eq_right P.nonempty.ne_empty,hem,Set.ncard_empty,
    Nat.cast_zero]

end Stacks.Polytope
end
