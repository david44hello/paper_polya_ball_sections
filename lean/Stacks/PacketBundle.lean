-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketAngular

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}
open Stacks.Polytope Metric
variable {ω : Direction d} {g : ℝ → ℝ} {b : ℝ}

variable {Q : ℕ → ℝ}

/-- The local weighted count per initial direction in the plane wave frame. -/
def bundle (v : Euc d → ℝ) (f : ℝ → ℝ) (q : ℝ) (ω : Direction d) :=
  ∫ s, byAngle (response S v (edges f q)) q ω s

theorem bundle_trace (hv : v ∈ testFunctions univ) (hf : Profile f a) (hq : 0 < q) :
    Integrable (bundle S v f q) (volume : Measure (Euc d)).toSphere ∧
    (∑' j, edges f q (root D j) * S.atom v j) / q^(d-1) =
      (2*π)⁻¹ ^ d * ∫ ω, bundle S v f q ω ∂(volume : Measure (Euc d)).toSphere := by
  obtain ⟨hi,he⟩ := response_frame S hv (hf.test q) (hf.edge_rapid q)
  have h := polar S.dim hi hq
  exact ⟨h.1.integral_prod_left,by rw [← he];exact h.2⟩

theorem radial_dct (hv : v ∈ testFunctions univ) (hf : Profile f a) (hg : Profile g b)
    (hQ : Tendsto Q atTop atTop) (ω : Direction d) (J : ℕ → Euc d → ℝ)
    (hm : ∀ j, Measurable (J j))
    (hb : ∀ᶠ j in atTop, ∀ p, |J j p| ≤ 2 * freeResponse v (edges g (Q j)) p)
    (hl : ∀ s, Tendsto (fun j => J j (centerFreq (Q j) s • ω.val) -
      radialFree v f (Q j) ω.val s) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ s, byAngle (J j) (Q j) ω s) atTop
      (𝓝 ((∫ x, v x ^ 2) * ∫ s, f s)) := by
  obtain ⟨C,hC,hb'⟩ := angle_cost hv hg
  rw [← (radial_target hv hf ω.val).2]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun j => (angle_meas (hm j) (Q j) ω).aestronglyMeasurable) ?_
    (integrable_inv_one_add_sq.const_mul (2*C)) (.of_forall fun s => ?_)
  · filter_upwards [hb,hQ.eventually (eventually_ge_atTop 1)] with j hj hq
    refine .of_forall fun s => ?_
    have h := hb' (Q j) hq ω s
    have hp := radial_nonneg (d-1) (zero_lt_one.trans_le hq) s
    rw [angle_eq,abs_mul,abs_of_nonneg hp] at h
    rw [angle_eq,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_left (hj _) hp).trans ?_
    rw [mul_left_comm _ (2:ℝ),mul_assoc (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hp).trans h)
      zero_le_two
  have h := (weight_tendsto (d-1) hQ s).mul ((hl s).add (radial_limit hv hf hQ (unit ω) s))
  rw [zero_add,one_mul] at h
  simpa only [angle_eq,sub_add_cancel] using h

theorem dir_bound (hv : v ∈ testFunctions univ) (hg : Profile g b) :
    ∃ B : ℝ, ∀ {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k) (q : ℝ), 1 ≤ q →
      (∀ p, |response S v (edges f q) p| ≤ 2 * freeResponse v (edges g q) p) →
      ∀ ω : Direction d, |bundle S v f q ω| ≤ B := by
  obtain ⟨C,hC,hb⟩ := angle_cost hv hg
  refine ⟨∫ s : ℝ, (2*C) * (1+s^2)⁻¹,fun S q hq hh ω => ?_⟩
  rw [bundle,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul (2*C))
    (.of_forall fun s => ?_)
  have h := hb q hq ω s
  have hp := radial_nonneg (d-1) (zero_lt_one.trans_le hq) s
  rw [angle_eq,abs_mul,abs_of_nonneg hp] at h
  rw [angle_eq,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (hh _) hp).trans ?_
  rw [mul_left_comm _ (2:ℝ),mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hp).trans h)
    zero_le_two

end Stacks.Packets
