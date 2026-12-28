-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Paley
public import Stacks.ProfileRapid
public import Drum.Proofs.Axial
public import Stacks.Ball
public import Stacks.SolidSlice
public import Stacks.SolidDeriv

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Solid
open Stationary

theorem exterior {n : ℕ} (hn : 1 ≤ n) {a R : ℝ} (ha : 0 < a)
    (c u : Euc n) (l : ℕ) {F : ℂ → ℂ} (hf : Radial.Fast R F)
    (x : Euc n) (hx : R/a < ‖x+c‖) : 𝓕 (wave a c u l F) x = 0 := by
  induction l generalizing x with
  | zero => exact radial_zero hn ha hf c u x hx
  | succ l ih =>
    apply wave_step ha hf
    have ho : IsOpen {y : Euc n | R/a < ‖y+c‖} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ho.mem_nhds hx] with y hy
    exact ih y hy

theorem inverse_zero {n : ℕ} (hn : 1 ≤ n) {a R : ℝ} (ha : 0 < a)
    (c u : Euc n) (l : ℕ) {F : ℂ → ℂ} (hf : Radial.Fast R F)
    (x : Euc n) (hx : R/a < dist x c) : 𝓕⁻ (wave a c u l F) x = 0 := by
  rw [Real.fourierInv_eq_fourier_neg]
  apply exterior hn ha c u l hf
  rwa [add_comm, ← sub_eq_add_neg, ← dist_eq_norm, dist_comm]

/-- Use the continuous, compactly supported classical inverse as the L²
representative. Classical inversion and L¹/L² compatibility identify its
Fourier transform, and the extra squared moment gives finite energy. -/
theorem variation {n : ℕ} (hn : 1 ≤ n) {a R : ℝ} (ha : 0 < a) (hr : 0 < R)
    (c u : Euc n) (l : ℕ) {F : ℂ → ℂ} (hf : Radial.Fast R F) :
    ∃ v : L2Euc n, Ball.SupportedH1 (Metric.ball c (R/a)) v ∧
      (fourierL2 n v : Euc n → ℂ) =ᵐ[volume] wave a c u l F := by
  let f := wave a c u l F
  have hi : Integrable f := wave_integrable ha hf c u l
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (Euc n))
      Real.continuous_fourierChar continuous_inner hi
  have hc' : Continuous (𝓕⁻ f) := by
    rw [show 𝓕⁻ f = fun x => 𝓕 f (-x) from funext (Real.fourierInv_eq_fourier_neg f)]
    exact hc.comp continuous_neg
  have hs : HasCompactSupport (𝓕⁻ f) := by
    refine HasCompactSupport.intro (isCompact_closedBall c (R/a)) fun x hx => ?_
    exact inverse_zero hn ha c u l hf x (lt_of_not_ge (mt Metric.mem_closedBall.mpr hx))
  have hi' : Integrable (𝓕⁻ f) := hc'.integrable_of_hasCompactSupport hs
  have hi'' : Integrable (𝓕 f) := by
    have h : Integrable (fun x => 𝓕⁻ f (-x)) := hi'.comp_neg
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using h
  have he : 𝓕 (𝓕⁻ f) = f := (wave_continuous hf a c u l).fourier_fourierInv_eq hi hi''
  have hm : MemLp (𝓕⁻ f) 2 volume := hc'.memLp_of_hasCompactSupport hs
  let v : L2Euc n := hm.toLp _
  have hv : (v : Euc n → ℂ) =ᵐ[volume] 𝓕⁻ f := hm.coeFn_toLp
  have hw : (fourierL2 n v : Euc n → ℂ) =ᵐ[volume] f := by
    have h := Axial.fourier_raw hi' hv
    rw [he] at h
    exact h
  refine ⟨v, ⟨?_, ?_⟩, hw⟩
  · apply (wave_energy ha hf c u l).congr
    filter_upwards [hw] with ξ hξ
    rw [Ball.density, hξ]
  · have hnull : ∀ᵐ x : Euc n, x ∉ Metric.sphere c (R/a) := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using
        Measure.addHaar_sphere_of_ne_zero (volume : Measure (Euc n)) c (div_pos hr ha).ne'
    rw [ae_restrict_iff' measurableSet_ball.compl]
    filter_upwards [hv, hnull] with x hx hn'
    intro hout
    rw [hx]
    apply inverse_zero hn ha c u l hf x
    simp only [mem_compl_iff, Metric.mem_ball, not_lt] at hout
    exact lt_of_le_of_ne hout (Ne.symm (mt Metric.mem_sphere.mpr hn'))

end Stacks.Solid
