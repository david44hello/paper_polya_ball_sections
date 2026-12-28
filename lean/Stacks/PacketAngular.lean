-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketTarget
public import Stacks.PacketRadial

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

theorem response_meas (hv : v ∈ testFunctions univ) (f : ℝ → ℝ) :
    Measurable (response S v f) := by
  unfold response
  apply Measurable.tsum
  intro j
  have hu : MemLp v 2 := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  have hi : Integrable (fun x => ((v x * S.φ j x : ℝ) : ℂ)) := (hu.integrable_mul (S.basis.rep j).lp).ofReal
  have hc : Continuous (𝓕 (fun x => ((v x * S.φ j x : ℝ) : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  simp_rw [intensity_eq_norm_sq_fourier S hv]
  exact measurable_const.mul (hc.norm.pow 2).measurable

theorem angle_eq (h : Euc d → ℝ) (q : ℝ) (ω : Direction d) (s : ℝ) :
    byAngle h q ω s = radialWeight (d-1) q s * h (centerFreq q s • ω.val) := by
  simp only [byAngle,radialWeight,centerFreq]
  split <;> simp

theorem angle_meas {h : Euc d → ℝ} (hh : Measurable h) (q : ℝ) (ω : Direction d) :
    Measurable (byAngle h q ω) := by
  simp_rw [show byAngle h q ω = _ from funext (angle_eq h q ω)]
  apply Measurable.mul
  · unfold radialWeight
    exact Measurable.ite (by measurability) (by fun_prop) measurable_const
  exact hh.comp (by unfold centerFreq;fun_prop)

theorem edge_domination (hf : ∀ s, |f s| ≤ 2 * g s) (q x : ℝ) :
    |edges f q x| ≤ 2 * edges g q x := by
  unfold edges
  rw [mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hf _) (hf _))

theorem response_free (hv : v ∈ testFunctions univ) {c : Euc d} {δ A : ℝ}
    (hs : tsupport v ⊆ closedBall c δ) (hd : closedBall c (δ+Real.sqrt d*A) ⊆ D)
    (hf : Profile f a) (ha : 2*π*a < A) (q : ℝ) (p : Euc d) :
    response S v (edges f q) p = freeResponse v (edges f q) p := by
  have h (β) := form_free S (pulse_test hv p β) (tsupport_mul_subset_right.trans hs)
    hd (hf.test q) (hf.edge_rapid q) ha
  rw [response_eq S hv (hf.test q) (hf.edge_rapid q),freeResponse,h,h]

theorem angle_compare (hv : v ∈ testFunctions univ) (hf : Profile f a) (hg : Profile g b)
    (hfg : ∀ s, |f s| ≤ 2 * g s) (hq : 0 < q) (ω : Direction d) (s : ℝ) :
    |byAngle (response S v (edges f q)) q ω s| ≤ 2 * byAngle (response S v (edges g q)) q ω s := by
  rw [angle_eq,angle_eq,abs_mul,abs_of_nonneg (radial_nonneg _ hq _),mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (response_le S hv (hf.test q) (hf.edge_rapid q)
    (hg.test q) (hg.edge_rapid q) (edge_domination hfg q) _) (radial_nonneg _ hq _)

theorem unit (ω : Direction d) : ‖ω.val‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using ω.property

theorem angle_cost (hv : v ∈ testFunctions univ) (hf : Profile f a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1 ≤ q → ∀ ω : Direction d, ∀ s : ℝ,
      |byAngle (freeResponse v (edges f q)) q ω s| ≤ C * (1+s^2)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := radial_cost hv hf (d-1+2)
  refine ⟨C,hC,fun q hq ω s => ?_⟩
  by_cases hs : 0 < q+s
  · have hp := zero_lt_one.trans_le hq
    rw [angle_eq,abs_mul,abs_of_nonneg (radial_nonneg _ hp _),← div_eq_mul_inv,
      le_div_iff₀ (by positivity : 0 < 1+s^2),mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (weight_cost _ hq hs) (abs_nonneg _)).trans
      (hb _ _ hp.le hs.le _ (unit ω))
  rw [byAngle,ite_eq_right hs,abs_zero]
  positivity

end Stacks.Packets
