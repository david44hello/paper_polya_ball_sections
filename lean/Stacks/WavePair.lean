-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WaveAverage

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

open Stacks.Edges
variable {R : ℝ} {f : ℝ → ℝ}

theorem wave_continuous (hg : Moments g) :
    Continuous (fun p : ℝ × Euc d => wave g p.1 p.2) := by
  unfold wave value
  simp_rw [inverse]
  apply Complex.continuous_re.comp
  refine continuous_of_dominated (bound := fun ξ => ‖g ξ‖)
    (fun p => (integrable (hg.times (by unfold cosine freq;fun_prop) 0 (cosine_bound p.1)).int p.2).1)
    (fun p => .of_forall fun ξ => ?_) hg.int.norm
    (.of_forall fun ξ => ?_)
  · simpa only [dominate,pow_zero,one_mul] using under 0 (cosine_bound p.1) g p.2 ξ
  · unfold phase times cosine
    fun_prop

theorem mean_pair (hg : Moments g) (hf : Edges.Test f R) (hr : Edges.Rapid f)
    {φ : Euc d → ℝ} (hφ : Integrable φ) (r : ℝ) :
    (∫ x, φ x * filterWave g f r x) =
      ∫ t, weight f t * ∫ x, φ x * wave g (2*π*r*t) x := by
  let L := fun x t => φ x * (weight f t * wave g (2*π*r*t) x)
  have hc : Continuous (fun p : Euc d × ℝ => wave g (2*π*r*p.2) p.1) :=
    (wave_continuous hg).comp (f := fun p : Euc d × ℝ => (2*π*r*p.2,p.1)) (by fun_prop)
  have hi : Integrable (Function.uncurry L) (volume.prod volume) := by
    have ht := hφ.mul_prod (time_data hf hr).2.1
    refine (ht.mul_bdd (c := amplitude g 0) hc.aestronglyMeasurable
      (.of_forall fun p => ?_)).congr (.of_forall fun p => mul_assoc _ _ _)
    rw [Real.norm_eq_abs]
    exact amp_bound hg 0 (cosine_bound _) _
  simp_rw [time_mean hg hf hr r,← integral_const_mul]
  rw [integral_integral_swap (f := L) hi]
  exact integral_congr_ae (.of_forall fun t =>
    integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _))

theorem selected (hg : Moments g) (hf : Edges.Test f R) (hr : Edges.Rapid f)
    {φ : Euc d → ℝ} (hφ : Integrable φ) {r : ℝ} (hp : 0 < r) {a β : ℝ}
    (ht : 2*π*r*R < a)
    (h : ∀ s : ℝ, |s| < a → (∫ x, φ x * lap (wave g s) x) =
      -β^2 * (∫ x, φ x * wave g s x)) :
    (∫ x, φ x * filterWave g f r x) = f (r*β) * (∫ x, φ x * wave g 0 x) := by
  rw [mean_pair hg hf hr hφ,← reconstruct hf hr (r*β),← integral_mul_const]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only
  rcases le_or_gt |t| R with hle|hgt
  · have hh : |2*π*r*t| < a := by
      rw [abs_mul,abs_of_pos (show 0 < 2*π*r by positivity)]
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt ht
    rw [coefficient hg hφ h hh,show β*(2*π*r*t) = 2*π*t*(r*β) by ring,mul_assoc (weight f t)]
  simp only [(time_data hf hr).2.2 _ hgt,zero_mul]

end Stacks.FreeWave
