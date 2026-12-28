-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketSpectrum

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Packets Metric
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {v : Euc d → ℝ}

def unbounded (v : Euc d → ℝ) (p : Euc d) (t : ℝ) (x : Euc d) : ℂ :=
  (wave (FreeWave.start (pulse v p 0)) t x : ℂ) -
    Complex.I * (wave (FreeWave.start (pulse v p (π/2))) t x : ℂ)

open scoped ComplexConjugate

-- The cosine multiplier preserves the conjugate symmetry of real data.
private theorem wave_complex (v : Euc d → ℝ) (t : ℝ) :
    toC (wave (FreeWave.start v) t) = 𝓕⁻ (times (cosine t) (FreeWave.start v)) := by
  funext x
  let g := times (cosine t) (FreeWave.start v)
  have he : conj (𝓕⁻ g x) = 𝓕⁻ g x := by
    rw [FreeWave.inverse,← integral_conj]
    refine Eq.trans ?_ (integral_neg_eq_self (fun ξ => phase x ξ * g ξ) volume)
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    have hp : phase x (-ξ) = conj (phase x ξ) := by
      simp [phase,← Complex.exp_conj,map_ofNat]
    simp only [hp,g,times,cosine,FreeWave.freq,norm_neg,start_neg,map_mul,Complex.conj_ofReal]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp he).symm

private theorem wave_ft (hd : 1 ≤ d) (hv : v ∈ testFunctions univ) (t : ℝ) :
    𝓕 (toC (wave (FreeWave.start v) t)) = times (cosine t) (FreeWave.start v) := by
  have hg := (start_moments hv).times (by unfold cosine FreeWave.freq; fun_prop) 0
    (cosine_bound t)
  have hi := input_int (wave_test hd hv t)
  rw [wave_complex] at hi ⊢
  apply hg.cont.fourier_fourierInv_eq hg.int
  simpa only [Real.fourierInv_eq_fourier_neg,neg_neg] using hi.comp_neg

-- Combining the two real phases cancels the translate at -p.
private theorem pulse_combine (hv : v ∈ testFunctions univ) (p ξ : Euc d) :
    FreeWave.start (pulse v p 0) ξ - Complex.I * FreeWave.start (pulse v p (π/2)) ξ =
      FreeWave.start v (ξ-p) := by
  have h₀ : factor 0 = 1 := by simp [factor]
  have hp : factor (π/2) = Complex.I := by
    unfold factor
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hn : factor (-(π/2)) = -Complex.I := by
    unfold factor
    push_cast
    rw [← neg_div]
    exact Complex.exp_neg_pi_div_two_mul_I
  rw [pulse_ft hv,pulse_ft hv,hp,hn,neg_zero,h₀,neg_mul,← sub_eq_add_neg,← mul_sub,
    ← mul_div_assoc,← mul_assoc,Complex.I_mul_I]
  ring

/-- The two real waves combine into a single translated Fourier profile. -/
theorem unbounded_ft (hd : 1 ≤ d) (hv : v ∈ testFunctions univ) (p : Euc d) (t : ℝ)
    (ξ : Euc d) :
    𝓕 (unbounded v p t) ξ = (cosine t ξ : ℂ) * FreeWave.start v (ξ-p) := by
  have ht (b : ℝ) := wave_test hd (pulse_test hv p b) t
  let F (b : ℝ) := (compact_input (ht b)).toSchwartzMap (smooth_input (ht b))
  have hF (b : ℝ) : (𝓕 (F b) : SchwartzMap (Euc d) ℂ) ξ =
      (cosine t ξ : ℂ) * FreeWave.start (pulse v p b) ξ := by
    rw [SchwartzMap.fourier_coe]
    exact congrFun (wave_ft hd (pulse_test hv p b) t) ξ
  change 𝓕 (⇑(F 0 - Complex.I • F (π/2))) ξ = _
  rw [← SchwartzMap.fourier_coe,FourierTransform.fourier_sub,FourierTransform.fourier_smul]
  change (𝓕 (F 0) : SchwartzMap (Euc d) ℂ) ξ -
    Complex.I * (𝓕 (F (π/2)) : SchwartzMap (Euc d) ℂ) ξ = _
  rw [hF,hF,mul_left_comm Complex.I,← mul_sub,pulse_combine hv]

/-- The centered Fourier tail of the initial profile bounds the moving tail at every time. -/
theorem unbounded_tail (hd : 1 ≤ d) (hv : v ∈ testFunctions univ) (w : Euc d)
    {R : ℕ → ℝ} (hr : Tendsto R atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ j t,
      (∫ ξ in (ball (R j • w) (R j * δ))ᶜ, ‖𝓕 (unbounded v (R j • w) t) ξ‖^2) ≤ b j := by
  let f (ξ : Euc d) := ‖FreeWave.start v ξ‖^2
  let A (j : ℕ) : Set (Euc d) := (ball 0 (R j * δ))ᶜ
  have hA (j) : MeasurableSet (A j) := measurableSet_ball.compl
  have hi : Integrable f := start_sq hv
  refine ⟨fun j => ∫ ξ, (A j).indicator f ξ, ?_, fun j t => ?_⟩
  · rw [← integral_zero (Euc d) ℝ (μ := volume)]
    refine tendsto_integral_of_dominated_convergence f (fun j => (hi.indicator (hA j)).1)
      hi (fun j => .of_forall fun ξ => ?_) (.of_forall fun ξ => ?_)
    · have hξ : 0 ≤ f ξ := sq_nonneg _
      by_cases hx : ξ ∈ A j
      · rw [indicator_of_mem hx,Real.norm_of_nonneg hξ]
      rw [indicator_of_notMem hx,norm_zero]
      exact hξ
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hr.atTop_mul_const hδ).eventually_gt_atTop ‖ξ‖] with j hj
      have hx : ξ ∉ A j := not_not.mpr (mem_ball_zero_iff.mpr hj)
      exact (indicator_of_notMem hx f).symm
  · let p := R j • w
    have he : (∫ ξ in (ball p (R j * δ))ᶜ, f (ξ-p)) = ∫ ξ, (A j).indicator f ξ := by
      rw [← integral_indicator measurableSet_ball.compl,← integral_add_right_eq_self _ p]
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      simp [indicator,A,mem_ball,dist_eq_norm]
    refine le_trans ?_ he.le
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (hi.comp_sub_right p).integrableOn (.of_forall fun ξ => ?_)
    dsimp only [f]
    rw [unbounded_ft hd hv,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) 2

end Stacks.Micro
