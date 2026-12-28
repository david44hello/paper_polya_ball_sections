-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallWeight
public import Stacks.SlabsCoordinates

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Real Drum Stacks.Slabs
open scoped ContDiff

namespace Stacks.WallCos
variable {d : ℕ} {k V : ℝ} {W : ℝ → ℝ}

/-- Odd reflection removes the reflected plane wave. The mass V is the
integral of the normal profile on the open half-line. -/
def weight (F : Chart d) (V : ℝ) (W : ℝ → ℝ) (ξ : Euc (d+1)) :=
  (V - transform W (height F ξ)) / (2*π)^(d+1)

theorem weight_continuous (F : Chart d) (V : ℝ) (hc : Continuous W)
    (hs : HasCompactSupport W) : Continuous (weight F V W) := by
  have hh : Continuous (height F) :=
    ((WithLp.prod_continuous_ofLp 2 (Euc d) ℝ).comp F.symm.continuous).snd
  exact (continuous_const.sub ((continuous_transform hc hs).comp hh)).div_const _

theorem weight_bound (F : Chart d) (hc : Continuous W) (hs : HasCompactSupport W)
    (hp : ∀ t : ℝ, 0 ≤ W t) (hv : (∫ t in Ioi (0 : ℝ), W t) = V) (ξ) :
    |weight F V W ξ| ≤ (2*V) / (2*π)^(d+1) := by
  have h : |transform W (height F ξ)| ≤ V := by
    rw [← Real.norm_eq_abs,← hv]
    refine norm_integral_le_of_norm_le (hc.integrable_of_hasCompactSupport hs).integrableOn
      (.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp t)]
    exact mul_le_of_le_one_right (hp _) (abs_cos_le_one _)
  rw [weight,abs_div,abs_of_pos (by positivity : 0 < (2*π)^(d+1))]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
  have ha := (abs_nonneg _).trans h
  rw [abs_of_nonneg ha,two_mul]
  exact add_le_add_right h _

theorem phase (d : ℕ) (hk : 0 < k) (V : ℝ) :
    (∫ _ in Metric.closedBall (0 : Euc d) k, V / (2*π)^d) =
      Stretch.c d * k^d * V := by
  rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_closedBall volume _ hk.le,
    finrank_euclideanSpace_fin,Stretch.c]
  change k^d * unitBallVol d * _ = _
  ring

theorem mass_nonneg : 0 ≤ mass := integral_nonneg fun _ => by positivity

def penalty (d : ℕ) : ℝ :=
  unitBallVol d / (2*π)^(d+1) * (2*(d+1)) * mass

theorem penalty_nonneg (d : ℕ) : 0 ≤ penalty d := by
  have h : 0 ≤ unitBallVol d := ENNReal.toReal_nonneg
  have := mass_nonneg
  unfold penalty
  positivity

end Stacks.WallCos
