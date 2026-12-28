-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenConjugation
public import Stacks.EvenHilbert

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### The stationary equation in the principal value representation -/

variable {R ε : ℝ} {φ b f h : ℝ → ℝ} {n : ℕ}

/-- The regularized expression for testing the convolution with the kernel
D(1−D²)ⁿ(e^(−u) pv(1/u)), up to an overall sign. The variable r is the
argument of the reflected input. -/
def stationaryPairing (n : ℕ) (f φ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ u, oddKernel ε u * (Real.exp (-u) * ∫ r, kernelOp n φ (u + r) * f (-r))

/-- Stationarity after the principal value kernel identification. -/
def Stationary (R : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ φ, Test R φ → Tendsto (stationaryPairing n f φ) (𝓝[>] 0) (𝓝 0)

theorem regularized_test_integrable (hφ : Test R φ)
    (hb : IntegrableOn b (Ioo (-R) R)) (hε : 0 < ε) :
    Integrable (fun p : ℝ × ℝ => (φ p.1 * b p.2) * oddKernel ε (p.1 - p.2))
      (volume.prod (volume.restrict (Ioo (-R) R))) := by
  have hc : Continuous (fun p : ℝ × ℝ => oddKernel ε (p.1 - p.2)) := by
    unfold oddKernel
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)
  exact ((hφ.1.continuous.integrable_of_hasCompactSupport hφ.compact).mul_prod hb).mul_bdd
    hc.aestronglyMeasurable (.of_forall fun _ => oddKernel_bound hε _)

theorem regularized_test_inner (R ε : ℝ) (φ b : ℝ → ℝ) (s : ℝ) :
    (∫ r in Ioo (-R) R, (φ s * b r) * oddKernel ε (s - r)) =
      π * (regularized R b ε s * φ s) := by
  have he (r : ℝ) : (φ s * b r) * oddKernel ε (s - r) =
      φ s * (oddKernel ε (s - r) * b r) := by ring
  simp only [he, regularized, integral_const_mul]
  have := Real.pi_ne_zero
  field_simp

theorem regularized_mul_test (hφ : Test R φ)
    (hb : IntegrableOn b (Ioo (-R) R)) (hε : 0 < ε) :
    IntegrableOn (fun x => regularized R b ε x * φ x) (Ioo (-R) R) := by
  have hi := (regularized_test_integrable hφ hb hε).integral_prod_left
  apply Integrable.integrableOn
  apply (hi.const_mul (1 / π)).congr
  refine .of_forall fun x => ?_
  dsimp only
  rw [regularized_test_inner, ← mul_assoc, one_div_mul_cancel Real.pi_ne_zero, one_mul]

/-- The shear (u,r) ↦ (u+r,r) and Fubini convert the translated test pairing
to the Hilbert regularisation. The L¹ assumption on b suffices here. -/
theorem shear_pairing (hφ : Test R φ) (hs : Supported R b)
    (hb : IntegrableOn b (Ioo (-R) R)) (hε : 0 < ε) :
    (∫ u, oddKernel ε u * ∫ r, φ (u + r) * b r) =
      π * ∫ x in Ioo (-R) R, regularized R b ε x * φ x := by
  let F (p : ℝ × ℝ) := (φ p.1 * b p.2) * oddKernel ε (p.1 - p.2)
  let σ (p : ℝ × ℝ) := (p.1 + p.2, p.2)
  let μ := (volume : Measure ℝ).prod (volume.restrict (Ioo (-R) R))
  have hσ : MeasurePreserving σ μ μ := measurePreserving_add_prod _ _
  have hi : Integrable F μ := regularized_test_integrable hφ hb hε
  have hi' : Integrable F (μ.map σ) := by rw [hσ.map_eq]; exact hi
  have hσi := hi'.comp_measurable hσ.measurable
  calc
    _ = ∫ p, (F ∘ σ) p ∂μ := by
      rw [integral_prod _ hσi]
      apply integral_congr_ae
      refine .of_forall fun u => ?_
      dsimp only [Function.comp_apply, F, σ]
      rw [hs.restrict_integral, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r _
      simp only [add_sub_cancel_right, mul_comm (oddKernel ε u)]
    _ = ∫ p, F p ∂μ := by
      have he := integral_map hσ.measurable.aemeasurable hi'.aestronglyMeasurable
      rw [hσ.map_eq] at he
      exact he.symm
    _ = _ := by
      rw [integral_prod _ hi]
      simp only [F, regularized_test_inner, integral_const_mul]
      congr 1
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2 h)), mul_zero]

theorem stationaryPairing_twist (hd : WeakDerivative n (conjugateInput f) b)
    (hs : Supported R f) (hb : LocallyIntegrable b) (hφ : Test R φ) (hε : 0 < ε) :
    stationaryPairing n f (twist φ) ε =
      (-1 : ℝ) ^ n * (π * ∫ x in Ioo (-R) R,
        regularized R b ε x * (adj 2)^[n] (adj 1 φ) x) := by
  have hbi : IntegrableOn b (Ioo (-R) R) :=
    (hb.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [← shear_pairing ((hφ.adj_test 1).adj_iterate 2 n) (hd.supported hs.conjugateInput hb)
    hbi hε, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  dsimp only
  rw [conjugate_pairing hd hφ u, mul_left_comm]

/-- Derivation of the interior equation by conjugation and weak differentiation. -/
theorem Stationary.interior (he : Stationary R n f) (hd : WeakDerivative n (conjugateInput f) b)
    (hs : Supported R f) (hb : LocallyIntegrable b)
    (ht : Tendsto (fun ε => eLpNorm (regularized R b ε - h) 4
      (volume.restrict (Ioo (-R) R))) (𝓝[>] 0) (𝓝 0)) :
    InteriorEquation R n h := by
  intro φ hφ
  let ψ := (adj 2)^[n] (adj 1 φ)
  have hψ : Test R ψ := (hφ.adj_test 1).adj_iterate 2 n
  have hbi : IntegrableOn b (Ioo (-R) R) :=
    (hb.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hw : MemLp ψ (ENNReal.ofReal (4 / 3)) (volume.restrict (Ioo (-R) R)) :=
    hψ.1.continuous.memLp_of_hasCompactSupport hψ.compact
  have hlim := tendsto_pairing_of_L4 hw (F := regularized R b)
    (eventually_mem_nhdsWithin.mono fun _ he' => regularized_mul_test hψ hbi he') ht
  have hzero : (-1 : ℝ) ^ n * (π * ∫ x in Ioo (-R) R, h x * ψ x) = 0 := by
    refine tendsto_nhds_unique ((hlim.const_mul π).const_mul ((-1 : ℝ) ^ n))
      ((he _ hφ.twist_test).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact stationaryPairing_twist hd hs hb hφ hε
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by simp))).resolve_left
    Real.pi_ne_zero
  change (∫ x, ψ x * h x) = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-R) R)]
  · simpa only [mul_comm] using hz
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψ.2 h)), zero_mul]

end Stacks.Even
end
