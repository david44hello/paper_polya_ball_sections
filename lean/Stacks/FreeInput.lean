-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WavePair

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

open Stacks.Edges
variable {u : Euc d → ℝ} {U : Set (Euc d)} {R r : ℝ} {f : ℝ → ℝ}

def start (u : Euc d → ℝ) := 𝓕 (toC u)

theorem compact_input (hu : u ∈ testFunctions U) : HasCompactSupport (toC u) :=
  hu.2.1.comp_left (g := Complex.ofReal) Complex.ofReal_zero

theorem smooth_input (hu : u ∈ testFunctions U) : ContDiff ℝ ∞ (toC u) :=
  Complex.ofRealCLM.contDiff.comp hu.1

theorem input_int (hu : u ∈ testFunctions U) : Integrable (toC u) :=
  (smooth_input hu).continuous.integrable_of_hasCompactSupport (compact_input hu)

theorem start_moments (hu : u ∈ testFunctions U) : Moments (start u) := by
  let G := (compact_input hu).toSchwartzMap (smooth_input hu)
  have h := schwartz_moments (𝓕 G)
  rw [SchwartzMap.fourier_coe] at h
  exact h

theorem start_inv (hu : u ∈ testFunctions U) : 𝓕⁻ (start u) = toC u :=
  (smooth_input hu).continuous.fourierInv_fourier_eq (input_int hu) (start_moments hu).int

theorem initial (hu : u ∈ testFunctions U) : wave (start u) 0 = u := by
  funext x
  have he : times (cosine 0) (start u) = start u := by
    funext ξ
    simp [times,cosine]
  rw [wave,value,he,start_inv hu]
  rfl

theorem zero_here (hd : 1 ≤ d) (hu : u ∈ testFunctions U) {t : ℝ} {x : Euc d}
    (h : ∀ y, dist y x ≤ Real.sqrt d * |t| → u y = 0) :
    wave (start u) t x = 0 := by
  have hh (y) (hy : dist y x ≤ Real.sqrt d * |t|) : 𝓕⁻ (start u) y = 0 := by
    rw [start_inv hu]
    simp [toC,h y hy]
  rw [wave_eq,support hd (start_moments hu).int t x hh,Complex.zero_re]

theorem compact_bound (hd : 1 ≤ d) (hu : u ∈ testFunctions U) (a : ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, |t| ≤ a → ∀ x : Euc d, C < ‖x‖ → wave (start u) t x = 0 := by
  obtain ⟨L,hL⟩ := hu.2.1.isCompact.isBounded.subset_closedBall (0 : Euc d)
  refine ⟨L + Real.sqrt d * a,fun t ht x hx => zero_here hd hu ?_⟩
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  have h' := Metric.mem_closedBall.mp (hL hm)
  rw [dist_zero_right] at h'
  linarith [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg (d:ℝ)),dist_eq_norm y x,
    norm_sub_norm_le x y,norm_sub_rev x y]

theorem wave_test (hd : 1 ≤ d) (hu : u ∈ testFunctions U) (t : ℝ) :
    wave (start u) t ∈ testFunctions univ := by
  obtain ⟨C,hC⟩ := compact_bound hd hu |t|
  refine ⟨(start_moments hu).wave_smooth t,HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Euc d) C) ?_,subset_univ _⟩
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (hC t le_rfl _ h)

theorem filtered_test (hd : 1 ≤ d) (hu : u ∈ testFunctions U) (hf : Edges.Test f R)
    (hr : Edges.Rapid f) (hp : 0 < r) :
    filterWave (start u) f r ∈ testFunctions univ := by
  obtain ⟨C,hC⟩ := compact_bound hd hu (2*π*r*R)
  refine ⟨Complex.reCLM.contDiff.comp (filtered_moments (start_moments hu) hf hr r).smooth,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc d) C) ?_,
    subset_univ _⟩
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  refine le_of_not_gt fun h => hx ?_
  rw [time_mean (start_moments hu) hf hr]
  exact integral_eq_zero_of_ae (.of_forall fun t => by
    rcases le_or_gt |t| R with hl|hl
    · have ht : |2*π*r*t| ≤ 2*π*r*R := by
        rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π*r)]
        exact mul_le_mul_of_nonneg_left hl (by positivity)
      simp [hC _ ht x h]
    simp [(time_data hf hr).2.2 t hl])

end Stacks.FreeWave
