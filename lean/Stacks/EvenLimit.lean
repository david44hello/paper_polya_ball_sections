-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenConvolution
public import Stacks.EvenEstimate

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Weak limit of the regularisations

Only convergence on smooth tests is needed for the differential equation.
The Abel calculation supplies this convergence for compactly supported L¹ data. -/

variable {R : ℝ} {b f φ : ℝ → ℝ} {n : ℕ}

/-- Hilbert transform understood as a functional on tests. -/
def hilbertAction (b φ : ℝ → ℝ) : ℝ :=
  1 / π * ∫ k in Ioi (0 : ℝ), action (sine k) (convolve (fun r => b (-r)) φ)

theorem Supported.reflected (hs : Supported R b) : Supported R (fun r => b (-r)) := by
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    hs] with x hx h
  exact hx fun hn => h ⟨by linarith [hn.2], by linarith [hn.1]⟩

theorem Supported.integrable (hs : Supported R b) (hb : LocallyIntegrable b) :
    Integrable b :=
  (hb.integrableOn_isCompact isCompact_Icc).integrable_of_ae_notMem_eq_zero hs

theorem hilbertAction_limit (hs : Supported R b) (hb : LocallyIntegrable b) (hφ : Test R φ) :
    Tendsto (fun ε => ∫ x in Ioo (-R) R, regularized R b ε x * φ x)
      (𝓝[>] 0) (𝓝 (hilbertAction b φ)) := by
  have hf := (hs.integrable hb).comp_neg.locallyIntegrable
  have ht := abel_tendsto (hφ.convolve_test hf hs.reflected)
  refine (ht.const_mul (1 / π)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he := shear_pairing hφ hs (hs.integrable hb).integrableOn (show 0 < ε from hε)
  simp only [convolve_reflect, neg_neg]
  rw [show (∫ u, (∫ r, φ (u + r) * b r) * oddKernel ε u) =
    (∫ u, oddKernel ε u * ∫ r, φ (u + r) * b r) from
    integral_congr_ae (.of_forall fun _ => mul_comm _ _), he,
    ← mul_assoc, one_div_mul_cancel Real.pi_ne_zero, one_mul]

theorem testLinear_hilbertAction (hs : Supported R b) (hb : LocallyIntegrable b) :
    TestLinear R (hilbertAction b) := by
  intro φ ψ hφ hψ c
  have hφ' := hilbertAction_limit hs hb hφ
  have hψ' := hilbertAction_limit hs hb hψ
  refine tendsto_nhds_unique (hilbertAction_limit hs hb (hφ.sub_mul hψ c))
    ((hφ'.sub (hψ'.const_mul c)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi : IntegrableOn b (Ioo (-R) R) := (hs.integrable hb).integrableOn
  rw [← integral_const_mul, ← integral_sub (regularized_mul_test hφ hi hε)
    ((regularized_mul_test hψ hi hε).const_mul c)]
  apply integral_congr_ae
  exact .of_forall fun x => by dsimp only; ring

/-- Stationarity gives the ODE directly for the weak Hilbert transform.
No L⁴ convergence or prior function representative is required. -/
theorem Stationary.hilbert_profile (he : Stationary R n f) (hR : 0 < R)
    (hs : Supported R f) (hb : LocallyIntegrable b) (hd : WeakDerivative n (conjugateInput f) b) :
    ∃ (c : ℝ) (p : ℝ[X]), p.degree < n ∧
      ∀ φ, Test R φ → hilbertAction b φ = action (profile c p) φ := by
  have hsb := hd.supported hs.conjugateInput hb
  apply (testLinear_hilbertAction hsb hb).solve hR
  intro φ hφ
  have hψ := (hφ.adj_test 1).adj_iterate 2 n
  have ht := hilbertAction_limit hsb hb hψ
  have hz : (-1 : ℝ) ^ n * (π * hilbertAction b ((adj 2)^[n] (adj 1 φ))) = 0 := by
    refine tendsto_nhds_unique ((ht.const_mul π).const_mul ((-1 : ℝ) ^ n))
      ((he _ hφ.twist_test).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact stationaryPairing_twist hd hs hb hφ hε
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by simp))).resolve_left Real.pi_ne_zero

theorem pairing_limit_on_tests {c : ℝ} {p : ℝ[X]}
    (hs : Supported R b) (hb : LocallyIntegrable b)
    (h : ∀ φ, Test R φ → hilbertAction b φ = action (profile c p) φ) (hφ : Test R φ) :
    Tendsto (fun ε => ∫ x in Ioo (-R) R, regularized R b ε x * φ x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioo (-R) R, profile c p x * φ x)) := by
  have ht := hilbertAction_limit hs hb hφ
  rw [h φ hφ, action, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioo (-R) R) (f := fun x => φ x * profile c p x)] at ht
  · simpa only [mul_comm] using ht
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2 h)), zero_mul]

end Stacks.Even
end
