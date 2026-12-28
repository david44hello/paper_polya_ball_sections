-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenArcsine

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Endpoint integrability and L⁴ duality -/

open scoped ENNReal

variable {R x : ℝ}

/-- Compare the 4/3 power with the sum of the integrable endpoint singularities. -/
theorem arcsine_rpow_bound (hR : 0 < R) (hx : x ∈ Ioo (-R) R) :
    ‖arcsine R x‖ ^ (4 / 3 : ℝ) ≤
      R ^ (-(2 / 3) : ℝ) * ((R + x) ^ (-(2 / 3) : ℝ) + (R - x) ^ (-(2 / 3) : ℝ)) := by
  have h1 : 0 < R + x := by linarith [hx.1]
  have h2 : 0 < R - x := sub_pos.mpr hx.2
  have h3 : 0 < R ^ 2 - x ^ 2 := by nlinarith [mul_pos h1 h2]
  have he : ‖arcsine R x‖ ^ (4 / 3 : ℝ) = (R ^ 2 - x ^ 2) ^ (-(2 / 3) : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_pos (arcsine_pos hx), arcsine, one_div, Real.sqrt_eq_rpow,
      Real.inv_rpow (by positivity), ← Real.rpow_mul h3.le, Real.rpow_neg h3.le]
    norm_num
  rw [he, mul_add, ← Real.mul_rpow hR.le h1.le, ← Real.mul_rpow hR.le h2.le]
  rcases le_total x 0 with h | h
  · exact le_add_of_le_of_nonneg
      (Real.rpow_le_rpow_of_nonpos (mul_pos hR h1) (by nlinarith [mul_nonpos_of_nonpos_of_nonneg h h1.le])
        (by norm_num)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_nonpos (mul_pos hR h2) (by nlinarith [mul_nonneg h h2.le])
        (by norm_num))

theorem arcsine_memLp (hR : 0 < R) :
    MemLp (arcsine R) (ENNReal.ofReal (4 / 3)) (volume.restrict (Ioo (-R) R)) := by
  have hm := (arcsine_integrable hR).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num)]
  have hle : -R ≤ R := by linarith
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (-(2 / 3) : ℝ)) volume 0 (R + R) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hleft : IntervalIntegrable (fun x => (R + x) ^ (-(2 / 3) : ℝ)) volume (-R) R := by
    simpa using hi.comp_add_left R
  have hright : IntervalIntegrable (fun x => (R - x) ^ (-(2 / 3) : ℝ)) volume (-R) R := by
    simpa using hi.symm.comp_sub_left R
  have hi' := (((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
    (hleft.add hright)).mono_set Ioo_subset_Ioc_self).const_mul (R ^ (-(2 / 3) : ℝ))
  apply hi'.mono' ((hm.norm.aemeasurable.pow_const _).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact arcsine_rpow_bound hR hx

theorem weighted_monomial_memLp (hR : 0 < R) (j : ℕ) :
    MemLp (fun x => x ^ j * arcsine R x) (ENNReal.ofReal (4 / 3))
      (volume.restrict (Ioo (-R) R)) := by
  refine (arcsine_memLp hR).of_le_mul (c := R ^ j)
    (integrable_moment (arcsine_integrable hR) j).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul, norm_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hx).le j)
    (norm_nonneg _)

theorem holder_four : ENNReal.HolderTriple 4 (ENNReal.ofReal (4 / 3)) 1 := by
  have hpq : Real.HolderConjugate 4 (4 / 3) := Real.holderConjugate_iff.mpr (by norm_num)
  simpa using hpq.ennrealOfReal

/-- Hölder gives convergence of the actual Bochner integrals against any L^(4/3) test.
The hypothesis on the approximants is eventual integrability of their products. -/
theorem tendsto_pairing_of_L4 {μ : Measure ℝ} {F : ℝ → ℝ → ℝ} {h w : ℝ → ℝ}
    (hw : MemLp w (ENNReal.ofReal (4 / 3)) μ)
    (hi : ∀ᶠ e in 𝓝[>] (0 : ℝ), Integrable (fun x => F e x * w x) μ)
    (ht : Tendsto (fun e => eLpNorm (F e - h) 4 μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e => ∫ x, F e x * w x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, h x * w x ∂μ)) := by
  have := holder_four
  apply tendsto_integral_of_L1' _ hi
  have hu := ENNReal.Tendsto.mul_const ht (Or.inr hw.eLpNorm_ne_top)
  rw [zero_mul] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
  intro e
  have he : (fun x => F e x * w x) - (fun x => h x * w x) = (F e - h) • w := by
    ext x
    simp [sub_mul]
  dsimp only
  rw [he]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos zero_lt_one

end Stacks.Even
end
