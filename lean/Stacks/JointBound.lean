-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Domains

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped ENNReal ContDiff BigOperators RealInnerProductSpace

namespace Stacks.Joint

/-! ## 1. Score densities, quadratic trial functions, and loss components -/

/-- Marginal density `1 / (2 (1 + h²)^{3/2})` of the normalized Gaussian score `H`. -/
def scoreDensity (h : ℝ) : ℝ :=
  1 / (2 * (1 + h ^ 2) ^ ((3 : ℝ) / 2))

/-- Conditional density `√(t / π) exp(-t h²)` of the normalized Gaussian score given `T = t`. -/
def condScoreDensity (t h : ℝ) : ℝ :=
  Real.sqrt (t / Real.pi) * Real.exp (-t * h ^ 2)

/-- Euclidean gradient vector `(∂₁ u(x), …, ∂_q u(x))` in `ℝ^q`. -/
def gradVec {q : ℕ} (u : Euc q → ℝ) (x : Euc q) : Euc q :=
  WithLp.toLp 2 (fun i : Fin q => pd i u x)

/-- Mass-loss component `F = ∫_B (1 - v)²` of the Dirichlet resolvent loss functional. -/
def lossMass {q : ℕ} (B : Set (Euc q)) (v : Euc q → ℝ) : ℝ :=
  ∫ x in B, (1 - v x) ^ 2

/-- Scaled gradient component `G = s ∫_B |∇v|²` of the Dirichlet resolvent loss functional. -/
def lossGrad {q : ℕ} (s : ℝ) (B : Set (Euc q)) (v : Euc q → ℝ) : ℝ :=
  s * ∫ x in B, gradSq v x

/-- Quadratic test function `φ = 2v - v²` associated with a trial function `v`. -/
def quadTest {q : ℕ} (v : Euc q → ℝ) (x : Euc q) : ℝ :=
  2 * v x - (v x) ^ 2

theorem one_sub_quadTest {q : ℕ} (v : Euc q → ℝ) (x : Euc q) :
    1 - quadTest v x = (1 - v x) ^ 2 := by
  unfold quadTest
  ring

theorem support_quadTest_subset {q : ℕ} (v : Euc q → ℝ) :
    Function.support (quadTest v) ⊆ Function.support v := by
  intro x hx
  simp only [Function.mem_support, quadTest] at hx ⊢
  intro hv0
  apply hx
  rw [hv0]
  ring

theorem tsupport_quadTest_subset {q : ℕ} (v : Euc q → ℝ) :
    tsupport (quadTest v) ⊆ tsupport v :=
  closure_mono (support_quadTest_subset v)

theorem quadTest_mem_testFunctions {q : ℕ} {B : Set (Euc q)} {v : Euc q → ℝ}
    (hv : v ∈ testFunctions B) : quadTest v ∈ testFunctions B := by
  rcases hv with ⟨hdiff, hcomp, hsupp⟩
  refine ⟨?_, ?_, (tsupport_quadTest_subset v).trans hsupp⟩
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => 2 * v x - (v x) ^ 2)
    exact (contDiff_const.mul hdiff).sub (hdiff.pow 2)
  · exact IsCompact.of_isClosed_subset hcomp (isClosed_tsupport _) (tsupport_quadTest_subset v)

theorem hasFDerivAt_quadTest {q : ℕ} {v : Euc q → ℝ} {x : Euc q}
    (hv : DifferentiableAt ℝ v x) :
    HasFDerivAt (quadTest v) ((2 * (1 - v x)) • fderiv ℝ v x) x := by
  have h1 : HasFDerivAt (fun y => 2 * v y) ((2 : ℝ) • fderiv ℝ v x) x :=
    hv.hasFDerivAt.const_mul 2
  have h2 : HasFDerivAt (fun y => v y * v y) (v x • fderiv ℝ v x + v x • fderiv ℝ v x) x :=
    hv.hasFDerivAt.mul hv.hasFDerivAt
  have h3 : HasFDerivAt (fun y => 2 * v y - v y * v y)
      ((2 : ℝ) • fderiv ℝ v x - (v x • fderiv ℝ v x + v x • fderiv ℝ v x)) x :=
    h1.sub h2
  have hfn : (fun y => 2 * v y - v y * v y) = quadTest v := by
    ext y
    simp [quadTest, sq]
  rw [hfn] at h3
  convert h3 using 1
  ext y
  simp
  ring

theorem pd_quadTest {q : ℕ} {v : Euc q → ℝ} {x : Euc q}
    (hv : DifferentiableAt ℝ v x) (i : Fin q) :
    pd i (quadTest v) x = 2 * (1 - v x) * pd i v x := by
  unfold pd
  rw [(hasFDerivAt_quadTest hv).fderiv]
  simp

/-! ## 2. Euclidean gradient and smoothness lemmas -/

theorem inner_gradVec {q : ℕ} (u w : Euc q → ℝ) (x : Euc q) :
    ⟪gradVec u x, gradVec w x⟫ = ∑ i : Fin q, pd i u x * pd i w x := by
  simp only [gradVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem norm_sq_gradVec {q : ℕ} (u : Euc q → ℝ) (x : Euc q) :
    ‖gradVec u x‖ ^ 2 = gradSq u x := by
  rw [← real_inner_self_eq_norm_sq, inner_gradVec]
  simp only [gradSq, sq]

theorem norm_gradVec {q : ℕ} (u : Euc q → ℝ) (x : Euc q) :
    ‖gradVec u x‖ = Real.sqrt (gradSq u x) := by
  rw [← norm_sq_gradVec, Real.sqrt_sq (norm_nonneg _)]

theorem gradSq_nonneg {q : ℕ} (u : Euc q → ℝ) (x : Euc q) :
    0 ≤ gradSq u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem euc_eq_sum_single {q : ℕ} (e : Euc q) :
    e = ∑ i : Fin q, e i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

theorem fderiv_apply_eq_inner_gradVec {q : ℕ} (w : Euc q → ℝ) (x : Euc q) (e : Euc q) :
    fderiv ℝ w x e = ⟪e, gradVec w x⟫ := by
  conv_lhs => rw [euc_eq_sum_single e]
  rw [map_sum]
  simp only [gradVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    ContinuousLinearMap.map_smul, smul_eq_mul, pd]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem continuous_pd_of_testFunctions {q : ℕ} {B : Set (Euc q)} {v : Euc q → ℝ}
    (hv : v ∈ testFunctions B) (i : Fin q) :
    Continuous (pd i v) := by
  unfold pd
  exact (hv.1.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_pd_of_testFunctions {q : ℕ} {B : Set (Euc q)} {v : Euc q → ℝ}
    (hv : v ∈ testFunctions B) (i : Fin q) :
    HasCompactSupport (pd i v) := by
  refine IsCompact.of_isClosed_subset hv.2.1 (isClosed_tsupport _) ?_
  calc tsupport (pd i v)
      ⊆ tsupport (fderiv ℝ v) := by
        refine closure_mono ?_
        intro x hx
        simp only [Function.mem_support, pd] at hx ⊢
        intro hf0
        apply hx
        rw [hf0]
        simp
    _ ⊆ tsupport v := tsupport_fderiv_subset ℝ

theorem continuous_gradSq_of_testFunctions {q : ℕ} {B : Set (Euc q)} {v : Euc q → ℝ}
    (hv : v ∈ testFunctions B) :
    Continuous (gradSq v) := by
  unfold gradSq
  exact continuous_finsetSum _ fun i _ => (continuous_pd_of_testFunctions hv i).pow 2

theorem integrable_gradSq_of_testFunctions {q : ℕ} {B : Set (Euc q)} {v : Euc q → ℝ}
    (hv : v ∈ testFunctions B) :
    Integrable (gradSq v) := by
  unfold gradSq
  refine integrable_finsetSum _ fun i _ => ?_
  have hcont : Continuous (fun x => (pd i v x) ^ 2) :=
    (continuous_pd_of_testFunctions hv i).pow 2
  have hsupp : HasCompactSupport (fun x => (pd i v x) ^ 2) := by
    refine IsCompact.of_isClosed_subset (hasCompactSupport_pd_of_testFunctions hv i)
      (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    rw [h0, zero_pow two_ne_zero]
  exact hcont.integrable_of_hasCompactSupport hsupp

theorem integrableOn_one_sub_sq_of_testFunctions {q : ℕ} {B : Set (Euc q)} {v : Euc q → ℝ}
    (hB_fin : volume B < ⊤) (hv : v ∈ testFunctions B) :
    IntegrableOn (fun x => (1 - v x) ^ 2) B := by
  have h_expand : (fun x => (1 - v x) ^ 2) = fun x => (1 : ℝ) - (2 * v x - (v x) ^ 2) := by
    ext x; ring
  rw [h_expand]
  have h1 : IntegrableOn (fun _ : Euc q => (1 : ℝ)) B := by
    simp [hB_fin]
  have hφ_mem : quadTest v ∈ testFunctions B := quadTest_mem_testFunctions hv
  have hφ_int : Integrable (quadTest v) :=
    hφ_mem.1.continuous.integrable_of_hasCompactSupport hφ_mem.2.1
  exact h1.sub hφ_int.integrableOn

theorem energy_eq_setIntegral_gradSq {q : ℕ} {B : Set (Euc q)} {v : Euc q → ℝ}
    (hv : v ∈ testFunctions B) :
    energy v = ∫ x in B, gradSq v x := by
  unfold energy
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have hnot : x ∉ tsupport v := fun hmem => hx (hv.2.2 hmem)
  have hzero : v =ᶠ[𝓝 x] 0 := by
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    exact hnot
  have hfderiv : fderiv ℝ v x = 0 := by
    rw [hzero.fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  simp [gradSq, pd, hfderiv]

theorem lossGrad_eq_mul_energy {q : ℕ} {B : Set (Euc q)} {v : Euc q → ℝ}
    (s : ℝ) (hv : v ∈ testFunctions B) :
    lossGrad s B v = s * energy v := by
  rw [lossGrad, energy_eq_setIntegral_gradSq hv]

/-! ## 3. Pointwise random-variable truncation bound (with explicit nonnegative density) -/

/-- Pointwise truncation: for `0 ≤ χ ≤ 1` and any real `y`, `(1 - χ) y ≤ max y 0`. -/
theorem one_sub_mul_le_max {χ y : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) :
    (1 - χ) * y ≤ max y 0 := by
  rcases le_total 0 y with hy | hy
  · rw [max_eq_left hy]
    nlinarith
  · rw [max_eq_right hy]
    nlinarith

/-- Centering identity on `(Ω, μ)` with density `ρ`:
if `∫ ρ ∂μ = 1` and `∫ H ρ ∂μ = 0`, then
`a (1 - ∫ χ ρ ∂μ) - b ∫ χ H ρ ∂μ = ∫ (1 - χ) (a + b H) ρ ∂μ`. -/
theorem centered_score_density_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ρ χ H : Ω → ℝ} (a b : ℝ)
    (hρ : Integrable ρ μ)
    (hρ_val : ∫ x, ρ x ∂μ = 1)
    (hχ : Integrable (fun x => χ x * ρ x) μ)
    (hH : Integrable (fun x => H x * ρ x) μ)
    (hH_zero : ∫ x, H x * ρ x ∂μ = 0)
    (hχH : Integrable (fun x => χ x * H x * ρ x) μ) :
    a * (1 - (∫ x, χ x * ρ x ∂μ)) - b * (∫ x, χ x * H x * ρ x ∂μ) =
      ∫ x, (1 - χ x) * (a + b * H x) * ρ x ∂μ := by
  have h_expand : (fun x => (1 - χ x) * (a + b * H x) * ρ x) =
      fun x => (a * ρ x - a * (χ x * ρ x)) + (b * (H x * ρ x) - b * (χ x * H x * ρ x)) := by
    ext x
    ring
  rw [h_expand, integral_add, integral_sub, integral_sub,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hρ_val, hH_zero]
  · ring
  · exact hH.const_mul b
  · exact hχH.const_mul b
  · exact hρ.const_mul a
  · exact hχ.const_mul a
  · exact (hρ.const_mul a).sub (hχ.const_mul a)
  · exact (hH.const_mul b).sub (hχH.const_mul b)

/-- Positive-part expectation bound on `(Ω, μ)` with nonnegative unit-mass density `ρ`:
if `ρ ≥ 0` a.e., `∫ ρ ∂μ = 1`, `∫ H ρ ∂μ = 0`, and `0 ≤ χ ≤ 1` a.e., then
`a (1 - ∫ χ ρ ∂μ) - b ∫ χ H ρ ∂μ ≤ ∫ max (a + b H) 0 * ρ ∂μ`. -/
theorem centered_score_density_le_posPart {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ρ χ H : Ω → ℝ} (a b : ℝ)
    (hρ : Integrable ρ μ)
    (hρ_nonneg : ∀ᵐ x ∂μ, 0 ≤ ρ x)
    (hρ_val : ∫ x, ρ x ∂μ = 1)
    (hχ : Integrable (fun x => χ x * ρ x) μ)
    (hH : Integrable (fun x => H x * ρ x) μ)
    (hH_zero : ∫ x, H x * ρ x ∂μ = 0)
    (hχH : Integrable (fun x => χ x * H x * ρ x) μ)
    (hχ_bounds : ∀ᵐ x ∂μ, 0 ≤ χ x ∧ χ x ≤ 1) :
    a * (1 - (∫ x, χ x * ρ x ∂μ)) - b * (∫ x, χ x * H x * ρ x ∂μ) ≤
      ∫ x, max (a + b * H x) 0 * ρ x ∂μ := by
  rw [centered_score_density_eq a b hρ hρ_val hχ hH hH_zero hχH]
  have hint_lhs : Integrable (fun x => (1 - χ x) * (a + b * H x) * ρ x) μ := by
    have h_expand : (fun x => (1 - χ x) * (a + b * H x) * ρ x) =
        fun x => (a * ρ x - a * (χ x * ρ x)) + (b * (H x * ρ x) - b * (χ x * H x * ρ x)) := by
      ext x; ring
    rw [h_expand]
    exact ((hρ.const_mul a).sub (hχ.const_mul a)).add ((hH.const_mul b).sub (hχH.const_mul b))
  have hint_lin : Integrable (fun x => (a + b * H x) * ρ x) μ := by
    have h_eq : (fun x => (a + b * H x) * ρ x) = fun x => a * ρ x + b * (H x * ρ x) := by
      ext x; ring
    rw [h_eq]
    exact (hρ.const_mul a).add (hH.const_mul b)
  have hint_rhs : Integrable (fun x => max (a + b * H x) 0 * ρ x) μ := by
    refine (hint_lin.sup (integrable_zero _ _ _)).congr ?_
    filter_upwards [hρ_nonneg] with x hρ0
    simp only [Pi.sup_apply, Pi.zero_apply]
    change max ((a + b * H x) * ρ x) 0 = max (a + b * H x) 0 * ρ x
    rcases le_total 0 (a + b * H x) with hy | hy
    · rw [max_eq_left (mul_nonneg hy hρ0), max_eq_left hy]
    · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hy hρ0), max_eq_right hy, zero_mul]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hχ_bounds, hρ_nonneg] with x ⟨h0, hle1⟩ hρ0
  exact mul_le_mul_of_nonneg_right (one_sub_mul_le_max h0 hle1) hρ0

/-- Measure-level specialization (`ρ = 1`) of `centered_score_density_le_posPart`. -/
theorem centered_score_expectation_le_posPart {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {χ H : Ω → ℝ} (a b : ℝ)
    (h1 : Integrable (fun _ : Ω => (1 : ℝ)) μ)
    (h1_val : ∫ _ : Ω, (1 : ℝ) ∂μ = 1)
    (hχ : Integrable χ μ)
    (hH : Integrable H μ)
    (hH_zero : ∫ x, H x ∂μ = 0)
    (hχH : Integrable (fun x => χ x * H x) μ)
    (hχ_bounds : ∀ᵐ x ∂μ, 0 ≤ χ x ∧ χ x ≤ 1) :
    a * (1 - (∫ x, χ x ∂μ)) - b * (∫ x, χ x * H x ∂μ) ≤
      ∫ x, max (a + b * H x) 0 ∂μ := by
  simpa using centered_score_density_le_posPart (ρ := fun _ => (1 : ℝ)) a b h1
    (ae_of_all _ fun _ => zero_le_one) h1_val (by simpa using hχ) (by simpa using hH)
    (by simpa using hH_zero) (by simpa using hχH) hχ_bounds

/-! ## 4. Real Bochner-integral Cauchy–Schwarz inequality -/

theorem integrable_mul_of_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := by
  refine ((hf2.add hg2).const_mul ((1 : ℝ) / 2)).mono' (hf.mul hg) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h1 : 0 ≤ (|f x| - |g x|) ^ 2 := sq_nonneg _
  have h2 : |f x| ^ 2 = (f x) ^ 2 := sq_abs (f x)
  have h3 : |g x| ^ 2 = (g x) ^ 2 := sq_abs (g x)
  rw [abs_mul]
  linarith

/-- Elementary `L²` Cauchy–Schwarz for real Bochner integrals:
`∫ f g ∂μ ≤ √((∫ f² ∂μ) (∫ g² ∂μ))`. -/
theorem integral_mul_le_sqrt_mul_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    ∫ x, f x * g x ∂μ ≤
      Real.sqrt ((∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ)) := by
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, (g x) ^ 2 ∂μ
  set C := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hfg : Integrable (fun x => f x * g x) μ := integrable_mul_of_integrable_sq hf hg hf2 hg2
  have h_amgm : ∀ t : ℝ, 0 < t → 2 * C ≤ t * A + t⁻¹ * B := by
    intro t ht
    have h_int : ∫ x, 2 * (f x * g x) ∂μ ≤ ∫ x, (t * (f x) ^ 2 + t⁻¹ * (g x) ^ 2) ∂μ := by
      refine integral_mono (hfg.const_mul 2) ((hf2.const_mul t).add (hg2.const_mul t⁻¹)) ?_
      intro x
      have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hrt_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
      have hsq : 0 ≤ (Real.sqrt t * f x - (Real.sqrt t)⁻¹ * g x) ^ 2 := sq_nonneg _
      have hinv : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ hrt.ne'
      have hinv_sq : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by
        rw [inv_pow, sq, hrt_sq]
      have hexp : (Real.sqrt t) ^ 2 * (f x) ^ 2 + (Real.sqrt t)⁻¹ ^ 2 * (g x) ^ 2 -
          (Real.sqrt t * f x - (Real.sqrt t)⁻¹ * g x) ^ 2 = 2 * (f x * g x) := by
        calc (Real.sqrt t) ^ 2 * (f x) ^ 2 + (Real.sqrt t)⁻¹ ^ 2 * (g x) ^ 2 -
              (Real.sqrt t * f x - (Real.sqrt t)⁻¹ * g x) ^ 2
            = 2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (f x * g x) := by ring
          _ = 2 * (f x * g x) := by rw [hinv]; ring
      calc 2 * (f x * g x)
          = (Real.sqrt t) ^ 2 * (f x) ^ 2 + (Real.sqrt t)⁻¹ ^ 2 * (g x) ^ 2 -
              (Real.sqrt t * f x - (Real.sqrt t)⁻¹ * g x) ^ 2 := hexp.symm
        _ ≤ (Real.sqrt t) ^ 2 * (f x) ^ 2 + (Real.sqrt t)⁻¹ ^ 2 * (g x) ^ 2 := by linarith
        _ = t * (f x) ^ 2 + t⁻¹ * (g x) ^ 2 := by rw [sq (Real.sqrt t), hrt_sq, hinv_sq]
    rw [integral_const_mul] at h_int
    rw [integral_add (hf2.const_mul t) (hg2.const_mul t⁻¹),
      integral_const_mul, integral_const_mul] at h_int
    exact h_int
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hC_le : C ≤ 0 := by
      by_contra! hC_pos
      have h1 := h_amgm ((B + 1) / C) (by positivity)
      rw [← hA0, mul_zero, zero_add, inv_div] at h1
      have h2 : C / (B + 1) * B < C := by
        have hB1 : 0 < B + 1 := by linarith
        rw [div_mul_eq_mul_div, div_lt_iff₀ hB1]
        nlinarith
      linarith
    rw [← hA0]
    simpa using hC_le
  · rcases eq_or_lt_of_le hB with hB0 | hB_pos
    · have hC_le : C ≤ 0 := by
        by_contra! hC_pos
        have h1 := h_amgm (C / A) (div_pos hC_pos hA_pos)
        rw [← hB0, mul_zero, add_zero, div_mul_cancel₀ _ hA_pos.ne'] at h1
        linarith
      rw [← hB0]
      simpa using hC_le
    · have ht_pos : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
      have h1 := h_amgm (Real.sqrt (B / A)) ht_pos
      have h_id1 : Real.sqrt (B / A) * A = Real.sqrt (A * B) := by
        calc Real.sqrt (B / A) * A
            = Real.sqrt (B / A) * Real.sqrt (A ^ 2) := by rw [Real.sqrt_sq hA]
          _ = Real.sqrt ((B / A) * A ^ 2) := (Real.sqrt_mul (div_nonneg hB hA) (A ^ 2)).symm
          _ = Real.sqrt (A * B) := by
              congr 1
              field_simp [hA_pos.ne']
      have h_id2 : (Real.sqrt (B / A))⁻¹ * B = Real.sqrt (A * B) := by
        have hinv_sqrt : (Real.sqrt (B / A))⁻¹ = Real.sqrt (A / B) := by
          rw [← Real.sqrt_inv, inv_div]
        calc (Real.sqrt (B / A))⁻¹ * B
            = Real.sqrt (A / B) * Real.sqrt (B ^ 2) := by rw [hinv_sqrt, Real.sqrt_sq hB]
          _ = Real.sqrt ((A / B) * B ^ 2) := (Real.sqrt_mul (div_nonneg hA hB) (B ^ 2)).symm
          _ = Real.sqrt (A * B) := by
              congr 1
              field_simp [hB_pos.ne']
      linarith

/-! ## 5. Pointwise gradient-resolvent bound and Cauchy–Schwarz reduction of Lemma B4.1 -/

/-- Pointwise bound on `(1 - v(u))² (1 - w(u)) + 2 s l² (1 - v(u)) ∇v(u)·∇w(u)` at any point `u`,
given a density-weighted score representation of `w(u)` and `l √s ∂_e w(u)` along unit vectors `e`
together with the score positive-part integral `∫ max (a + b H) 0 * ρ ∂μ = (a + √(a² + b²)) / 2`. -/
theorem pointwise_resolvent_grad_le {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s l : ℝ} (hs : 0 < s) (hl : 0 < l)
    {v w : Euc q → ℝ} {u : Euc q}
    (hw_nonneg : 0 ≤ w u)
    (ρ χ : Ω → ℝ) (H : Euc q → Ω → ℝ)
    (hρ : Integrable ρ μ)
    (hρ_nonneg : ∀ᵐ x ∂μ, 0 ≤ ρ x)
    (hρ_val : ∫ x, ρ x ∂μ = 1)
    (hχ : Integrable (fun x => χ x * ρ x) μ)
    (hχ_bounds : ∀ᵐ x ∂μ, 0 ≤ χ x ∧ χ x ≤ 1)
    (hw_rep : w u = ∫ x, χ x * ρ x ∂μ)
    (hdw_rep : ∀ e : Euc q, ‖e‖ = 1 →
      Integrable (fun x => H e x * ρ x) μ ∧
      (∫ x, H e x * ρ x ∂μ = 0) ∧
      Integrable (fun x => χ x * H e x * ρ x) μ ∧
      l * Real.sqrt s * fderiv ℝ w u e = - (∫ x, χ x * H e x * ρ x ∂μ) ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        ∫ x, max (a + b * H e x) 0 * ρ x ∂μ = (a + Real.sqrt (a ^ 2 + b ^ 2)) / 2) :
    (1 - v u) ^ 2 * (1 - w u) +
        2 * s * l ^ 2 * ∑ i : Fin q, (1 - v u) * pd i v u * pd i w u ≤
      ((1 - v u) ^ 2 +
        |1 - v u| * Real.sqrt ((1 - v u) ^ 2 + 4 * s * l ^ 2 * gradSq v u)) / 2 := by
  set g : Euc q := (1 - v u) • gradVec v u
  have hg_inner : ∑ i : Fin q, (1 - v u) * pd i v u * pd i w u = ⟪g, gradVec w u⟫ := by
    simp only [g, gradVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hg_inner]
  have hg_norm_sq : ‖g‖ ^ 2 = (1 - v u) ^ 2 * gradSq v u := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_gradVec]
  by_cases hg0 : g = 0
  · rw [hg0, inner_zero_left, mul_zero, add_zero]
    have hw_le : (1 - v u) ^ 2 * (1 - w u) ≤ (1 - v u) ^ 2 := by
      nlinarith [sq_nonneg (1 - v u)]
    have h_rhs : ((1 - v u) ^ 2 +
        |1 - v u| * Real.sqrt ((1 - v u) ^ 2 + 4 * s * l ^ 2 * gradSq v u)) / 2 =
        (1 - v u) ^ 2 := by
      have hg_sq0 : (1 - v u) ^ 2 * gradSq v u = 0 := by
        rw [← hg_norm_sq, hg0, norm_zero, zero_pow two_ne_zero]
      rcases mul_eq_zero.mp hg_sq0 with hv1 | hgrad0
      · have habs0 : |1 - v u| = 0 := by
          rw [← Real.sqrt_sq_eq_abs, hv1, Real.sqrt_zero]
        rw [hv1, habs0]
        ring
      · rw [hgrad0, mul_zero, add_zero, Real.sqrt_sq_eq_abs, ← sq, sq_abs]
        ring
    linarith
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    set e : Euc q := ‖g‖⁻¹ • g
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hg_pos.ne']
    have hg_eq : g = ‖g‖ • e := by
      simp [e, smul_smul, mul_inv_cancel₀ hg_pos.ne']
    obtain ⟨hHe_int, hHe_zero, hχHe_int, hdw_e, hscore_e⟩ := hdw_rep e he_norm
    set a : ℝ := (1 - v u) ^ 2
    set b : ℝ := 2 * l * Real.sqrt s * ‖g‖
    have ha_nonneg : 0 ≤ a := sq_nonneg _
    have hb_nonneg : 0 ≤ b := by positivity
    have h_grad_term :
        2 * s * l ^ 2 * ⟪g, gradVec w u⟫ = - b * (∫ x, χ x * H e x * ρ x ∂μ) := by
      rw [hg_eq, inner_smul_left]
      simp only [RCLike.conj_to_real]
      rw [← fderiv_apply_eq_inner_gradVec w u e]
      have hs_sq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
      calc 2 * s * l ^ 2 * (‖g‖ * fderiv ℝ w u e)
          = b * (l * Real.sqrt s * fderiv ℝ w u e) := by
            simp only [b]
            calc 2 * s * l ^ 2 * (‖g‖ * fderiv ℝ w u e)
                = 2 * (Real.sqrt s * Real.sqrt s) * l ^ 2 * (‖g‖ * fderiv ℝ w u e) := by
                  rw [hs_sq]
              _ = 2 * l * Real.sqrt s * ‖g‖ * (l * Real.sqrt s * fderiv ℝ w u e) := by ring
        _ = b * (- (∫ x, χ x * H e x * ρ x ∂μ)) := by rw [hdw_e]
        _ = - b * (∫ x, χ x * H e x * ρ x ∂μ) := by ring
    have h_lhs : a * (1 - w u) + 2 * s * l ^ 2 * ⟪g, gradVec w u⟫ =
        a * (1 - (∫ x, χ x * ρ x ∂μ)) - b * (∫ x, χ x * H e x * ρ x ∂μ) := by
      rw [hw_rep, h_grad_term]
      ring
    have h_rad : Real.sqrt (a ^ 2 + b ^ 2) =
        |1 - v u| * Real.sqrt ((1 - v u) ^ 2 + 4 * s * l ^ 2 * gradSq v u) := by
      have hab_sq : a ^ 2 + b ^ 2 =
          (1 - v u) ^ 2 * ((1 - v u) ^ 2 + 4 * s * l ^ 2 * gradSq v u) := by
        simp only [a, b]
        have hs_sq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
        calc ((1 - v u) ^ 2) ^ 2 + (2 * l * Real.sqrt s * ‖g‖) ^ 2
            = (1 - v u) ^ 4 + 4 * l ^ 2 * (Real.sqrt s) ^ 2 * ‖g‖ ^ 2 := by ring
          _ = (1 - v u) ^ 4 + 4 * l ^ 2 * s * ((1 - v u) ^ 2 * gradSq v u) := by
              rw [hs_sq, hg_norm_sq]
          _ = (1 - v u) ^ 2 * ((1 - v u) ^ 2 + 4 * s * l ^ 2 * gradSq v u) := by ring
      rw [hab_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    calc a * (1 - w u) + 2 * s * l ^ 2 * ⟪g, gradVec w u⟫
        = a * (1 - (∫ x, χ x * ρ x ∂μ)) - b * (∫ x, χ x * H e x * ρ x ∂μ) := h_lhs
      _ ≤ ∫ x, max (a + b * H e x) 0 * ρ x ∂μ :=
          centered_score_density_le_posPart a b hρ hρ_nonneg hρ_val hχ hHe_int hHe_zero
            hχHe_int hχ_bounds
      _ = (a + Real.sqrt (a ^ 2 + b ^ 2)) / 2 := hscore_e a b ha_nonneg hb_nonneg
      _ = ((1 - v u) ^ 2 +
            |1 - v u| * Real.sqrt ((1 - v u) ^ 2 + 4 * s * l ^ 2 * gradSq v u)) / 2 := by
          rw [h_rad]

/-- Weak resolvent decomposition of `∫_B (1 - w)` using the quadratic trial `φ = 2v - v²`:
if `∫_B φ (1 - w) = s l² ∫_B ∇φ · ∇w`, then
`∫_B (1 - w) = ∫_B ((1 - v)² (1 - w) + 2 s l² (1 - v) ∇v · ∇w)`. -/
theorem integral_one_sub_resolvent_eq {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    {v w : Euc q → ℝ}
    (hB_meas : MeasurableSet B)
    (hv_diff : ∀ u ∈ B, DifferentiableAt ℝ v u)
    (h1w_int : IntegrableOn (fun u => 1 - w u) B)
    (hφw_int : IntegrableOn (fun u => quadTest v u * (1 - w u)) B)
    (hgrad_int : IntegrableOn (fun u => ∑ i : Fin q, pd i (quadTest v) u * pd i w u) B)
    (hweak : ∫ u in B, quadTest v u * (1 - w u) =
      s * l ^ 2 * ∫ u in B, ∑ i : Fin q, pd i (quadTest v) u * pd i w u) :
    ∫ u in B, (1 - w u) =
      ∫ u in B, ((1 - v u) ^ 2 * (1 - w u) +
        2 * s * l ^ 2 * ∑ i : Fin q, (1 - v u) * pd i v u * pd i w u) := by
  have h1v_int : IntegrableOn (fun u => (1 - v u) ^ 2 * (1 - w u)) B := by
    have h_eq : (fun u => (1 - v u) ^ 2 * (1 - w u)) =
        fun u => (1 - w u) - quadTest v u * (1 - w u) := by
      ext u
      rw [← one_sub_quadTest v u]
      ring
    rw [h_eq]
    exact h1w_int.sub hφw_int
  have hgrad_congr :
      ∀ u ∈ B, 2 * s * l ^ 2 * (∑ i : Fin q, (1 - v u) * pd i v u * pd i w u) =
        s * l ^ 2 * ∑ i : Fin q, pd i (quadTest v) u * pd i w u := by
    intro u hu
    simp_rw [pd_quadTest (hv_diff u hu)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hgrad2_int :
      IntegrableOn (fun u => 2 * s * l ^ 2 * ∑ i : Fin q, (1 - v u) * pd i v u * pd i w u) B :=
    IntegrableOn.congr_fun (Integrable.const_mul hgrad_int (s * l ^ 2))
      (fun u hu => (hgrad_congr u hu).symm) hB_meas
  have hsplit : ∫ u in B, (1 - w u) =
      (∫ u in B, (1 - v u) ^ 2 * (1 - w u)) + ∫ u in B, quadTest v u * (1 - w u) := by
    rw [← integral_add h1v_int hφw_int]
    refine integral_congr_ae ?_
    filter_upwards with u
    rw [← one_sub_quadTest v u]
    ring
  rw [hsplit, hweak, integral_add h1v_int hgrad2_int]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun hB_meas fun u hu => ?_
  exact (hgrad_congr u hu).symm

/-- Cauchy–Schwarz bound on the spatial integral of the pointwise score upper bound:
`∫_B ((1 - v)² + |1 - v| √((1 - v)² + 4 s l² |∇v|²)) / 2 ≤ (F + √(F² + 4 l² F G)) / 2`. -/
theorem setIntegral_score_upper_le {q : ℕ} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 ≤ s)
    {v : Euc q → ℝ}
    (hv_meas : AEStronglyMeasurable (fun u => 1 - v u) (volume.restrict B))
    (hgrad_meas : AEStronglyMeasurable (gradSq v) (volume.restrict B))
    (hF_int : IntegrableOn (fun u => (1 - v u) ^ 2) B)
    (hG_int : IntegrableOn (gradSq v) B) :
    IntegrableOn
      (fun u => ((1 - v u) ^ 2 +
        |1 - v u| * Real.sqrt ((1 - v u) ^ 2 + 4 * s * l ^ 2 * gradSq v u)) / 2) B ∧
    ∫ u in B, ((1 - v u) ^ 2 +
        |1 - v u| * Real.sqrt ((1 - v u) ^ 2 + 4 * s * l ^ 2 * gradSq v u)) / 2 ≤
      (lossMass B v +
        Real.sqrt ((lossMass B v) ^ 2 + 4 * l ^ 2 * lossMass B v * lossGrad s B v)) / 2 := by
  let μB := volume.restrict B
  set f : Euc q → ℝ := fun u => |1 - v u|
  set g : Euc q → ℝ := fun u => Real.sqrt ((1 - v u) ^ 2 + 4 * s * l ^ 2 * gradSq v u)
  have hf_meas : AEStronglyMeasurable f μB := by
    simpa only [f, Real.norm_eq_abs] using hv_meas.norm
  have hg_inner_meas :
      AEStronglyMeasurable (fun u => (1 - v u) ^ 2 + 4 * s * l ^ 2 * gradSq v u) μB :=
    (hv_meas.pow 2).add (hgrad_meas.const_mul (4 * s * l ^ 2))
  have hg_meas : AEStronglyMeasurable g μB :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hg_inner_meas
  have hf2_eq : (fun u => (f u) ^ 2) = fun u => (1 - v u) ^ 2 := by
    ext u
    exact sq_abs (1 - v u)
  have hg2_eq : (fun u => (g u) ^ 2) = fun u => (1 - v u) ^ 2 + 4 * s * l ^ 2 * gradSq v u := by
    ext u
    refine Real.sq_sqrt ?_
    have h1 : 0 ≤ (1 - v u) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ gradSq v u := gradSq_nonneg v u
    have h3 : 0 ≤ 4 * s * l ^ 2 := by positivity
    nlinarith
  have hf2_int : Integrable (fun u => (f u) ^ 2) μB := by
    rw [hf2_eq]; exact hF_int
  have hg2_int : Integrable (fun u => (g u) ^ 2) μB := by
    rw [hg2_eq]; exact hF_int.add (hG_int.const_mul (4 * s * l ^ 2))
  have hfg_int : Integrable (fun u => f u * g u) μB :=
    integrable_mul_of_integrable_sq hf_meas hg_meas hf2_int hg2_int
  have htot_int : Integrable (fun u => ((1 - v u) ^ 2 + f u * g u) / 2) μB :=
    (hF_int.add hfg_int).div_const 2
  refine ⟨htot_int, ?_⟩
  have hcs := integral_mul_le_sqrt_mul_sq hf_meas hg_meas hf2_int hg2_int
  have h_int_f2 : ∫ u, (f u) ^ 2 ∂μB = lossMass B v := by
    rw [hf2_eq]; rfl
  have h_int_g2 : ∫ u, (g u) ^ 2 ∂μB = lossMass B v + 4 * l ^ 2 * lossGrad s B v := by
    rw [hg2_eq, integral_add hF_int (hG_int.const_mul (4 * s * l ^ 2)), integral_const_mul]
    simp only [lossMass, lossGrad]
    ring
  have h_prod : (∫ u, (f u) ^ 2 ∂μB) * (∫ u, (g u) ^ 2 ∂μB) =
      (lossMass B v) ^ 2 + 4 * l ^ 2 * lossMass B v * lossGrad s B v := by
    rw [h_int_f2, h_int_g2]
    ring
  rw [h_prod] at hcs
  change (∫ u, ((1 - v u) ^ 2 + f u * g u) / 2 ∂μB) ≤ _
  rw [integral_div, integral_add hF_int hfg_int]
  change (lossMass B v + ∫ u, f u * g u ∂μB) / 2 ≤ _
  linarith

/-- Full gradient estimate for `∫_B (1 - w)` from the weak resolvent equation, score derivative
representation, and score positive-part integral input (Lemma B4.1 core reduction). -/
theorem resolvent_deficit_le_of_weak_and_score {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : Set (Euc q)} {s l : ℝ}
    (hs : 0 < s) (hl : 0 < l)
    (hB_meas : MeasurableSet B)
    {v w : Euc q → ℝ}
    (hv_diff : ∀ u ∈ B, DifferentiableAt ℝ v u)
    (hv_meas : AEStronglyMeasurable (fun u => 1 - v u) (volume.restrict B))
    (hgrad_meas : AEStronglyMeasurable (gradSq v) (volume.restrict B))
    (hF_int : IntegrableOn (fun u => (1 - v u) ^ 2) B)
    (hG_int : IntegrableOn (gradSq v) B)
    (h1w_int : IntegrableOn (fun u => 1 - w u) B)
    (hφw_int : IntegrableOn (fun u => quadTest v u * (1 - w u)) B)
    (hgrad_int : IntegrableOn (fun u => ∑ i : Fin q, pd i (quadTest v) u * pd i w u) B)
    (hweak : ∫ u in B, quadTest v u * (1 - w u) =
      s * l ^ 2 * ∫ u in B, ∑ i : Fin q, pd i (quadTest v) u * pd i w u)
    (ρ : Ω → ℝ) (χ : Euc q → Ω → ℝ) (H : Euc q → Ω → ℝ)
    (hρ : Integrable ρ μ)
    (hρ_nonneg : ∀ᵐ x ∂μ, 0 ≤ ρ x)
    (hρ_val : ∫ x, ρ x ∂μ = 1)
    (hpoint : ∀ᵐ u ∂(volume.restrict B),
      0 ≤ w u ∧
      Integrable (fun x => χ u x * ρ x) μ ∧
      (∀ᵐ x ∂μ, 0 ≤ χ u x ∧ χ u x ≤ 1) ∧
      (w u = ∫ x, χ u x * ρ x ∂μ) ∧
      ∀ e : Euc q, ‖e‖ = 1 →
        Integrable (fun x => H e x * ρ x) μ ∧
        (∫ x, H e x * ρ x ∂μ = 0) ∧
        Integrable (fun x => χ u x * H e x * ρ x) μ ∧
        l * Real.sqrt s * fderiv ℝ w u e = - (∫ x, χ u x * H e x * ρ x ∂μ) ∧
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          ∫ x, max (a + b * H e x) 0 * ρ x ∂μ = (a + Real.sqrt (a ^ 2 + b ^ 2)) / 2) :
    ∫ u in B, (1 - w u) ≤
      (lossMass B v +
        Real.sqrt ((lossMass B v) ^ 2 + 4 * l ^ 2 * lossMass B v * lossGrad s B v)) / 2 := by
  rw [integral_one_sub_resolvent_eq hB_meas hv_diff h1w_int hφw_int hgrad_int hweak]
  have h1v_int : IntegrableOn (fun u => (1 - v u) ^ 2 * (1 - w u)) B := by
    have h_eq : (fun u => (1 - v u) ^ 2 * (1 - w u)) =
        fun u => (1 - w u) - quadTest v u * (1 - w u) := by
      ext u; rw [← one_sub_quadTest v u]; ring
    rw [h_eq]; exact h1w_int.sub hφw_int
  have hgrad_congr :
      ∀ u ∈ B, 2 * s * l ^ 2 * (∑ i : Fin q, (1 - v u) * pd i v u * pd i w u) =
        s * l ^ 2 * ∑ i : Fin q, pd i (quadTest v) u * pd i w u := by
    intro u hu
    simp_rw [pd_quadTest (hv_diff u hu)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hgrad2_int :
      IntegrableOn (fun u => 2 * s * l ^ 2 * ∑ i : Fin q, (1 - v u) * pd i v u * pd i w u) B :=
    IntegrableOn.congr_fun (Integrable.const_mul hgrad_int (s * l ^ 2))
      (fun u hu => (hgrad_congr u hu).symm) hB_meas
  have hlhs_int := h1v_int.add hgrad2_int
  obtain ⟨hrhs_int, hrhs_bound⟩ :=
    setIntegral_score_upper_le hs.le hv_meas hgrad_meas hF_int hG_int
  refine (integral_mono_ae hlhs_int hrhs_int ?_).trans hrhs_bound
  filter_upwards [hpoint] with u ⟨hw_nn, hχ_int, hχ_bd, hw_rep, hdw_rep⟩
  exact pointwise_resolvent_grad_le hs hl hw_nn ρ (χ u) H hρ hρ_nonneg hρ_val hχ_int hχ_bd
    hw_rep hdw_rep

end Stacks.Joint
end