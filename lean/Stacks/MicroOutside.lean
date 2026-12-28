-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroSmall

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

open Stacks.Short Stacks.Polytope Stacks.Billiard
variable {U : ℕ → Set (Euc d)} {q R : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (q j))

theorem pair_int {u z : Euc d → ℝ} (hu : Integrable u) (hz : Integrable z) :
    Integrable (pair u z) :=
  hu.ofReal.sub (hz.ofReal.const_mul Complex.I)

theorem signal_int (v : Euc d → ℝ) (A : ℝ) (p : Euc d) (t : ℝ) :
    Integrable (signal S A v p t) := by
  have hf (u) : Integrable (part S A u t) :=
    integrable_finsetSum _ fun i _ => (LocalCount.mode_integrable S i).const_mul _
  exact pair_int (hf _) (hf _)

theorem full_int (hd : 1 ≤ d) (hv : v ∈ testFunctions univ) (p : Euc d) (t : ℝ) :
    Integrable (full v p t) := by
  have hf (b : ℝ) := wave_test hd (pulse_test hv p b) t
  exact pair_int ((hf 0).1.continuous.integrable_of_hasCompactSupport (hf 0).2.1)
    ((hf (π/2)).1.continuous.integrable_of_hasCompactSupport (hf _).2.1)

theorem ft_sub {f g : Euc d → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : Euc d) :
    𝓕 (f-g) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  have hi {u : Euc d → ℂ} (hu : Integrable u) :
      Integrable (fun x => FreeWave.phase x (-ξ) * u x) :=
    hu.bdd_mul (c := 1) (by unfold FreeWave.phase;fun_prop) (.of_forall fun x => (phase_unit x _).le)
  have he (u : Euc d → ℂ) : 𝓕 u ξ = ∫ x, FreeWave.phase x (-ξ) * u x := by
    rw [Real.fourier_eq']
    exact integral_congr_ae (.of_forall fun x => by
      simp [FreeWave.phase,inner_neg_left,real_inner_comm x ξ,smul_eq_mul])
  rw [he,he f,he g,← integral_sub (hi hf) (hi hg)]
  exact integral_congr_ae (.of_forall fun x => by simp only [Pi.sub_apply,mul_sub])

theorem remove {f g : Euc d → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hf' : MemLp f 2) (hg' : MemLp g 2) {B C : Set (Euc d)} (h : B ⊆ C) :
    (∫ ξ in B, ‖𝓕 g ξ‖^2) ≤
      2 * (∫ ξ in C, ‖𝓕 f ξ‖^2) + 2 * (∫ x, ‖f x-g x‖^2) := by
  have hi := (plancherel_core hf hf').1
  have hj := (plancherel_core hg hg').1
  have hd := plancherel_core (hf.sub hg) (hf'.sub hg')
  change _ ≤ _ + 2 * (∫ x, ‖(f-g) x‖^2)
  rw [← hd.2]
  have hb := setIntegral_mono_set (hi.integrableOn (s := C)) (.of_forall fun _ => sq_nonneg _)
    (ae_of_all _ h)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hb zero_le_two)
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := B) hd.1
      (.of_forall fun _ => sq_nonneg _)) zero_le_two))
  have h₁ := (hi.integrableOn (s := B)).const_mul (2:ℝ)
  have h₂ := (hd.1.integrableOn (s := B)).const_mul (2:ℝ)
  rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
  apply integral_mono hj.integrableOn (h₁.add h₂)
  intro ξ
  dsimp only [Pi.add_apply]
  rw [ft_sub hf hg]
  nlinarith [norm_sub_norm_le (𝓕 g ξ) (𝓕 f ξ),norm_sub_rev (𝓕 g ξ) (𝓕 f ξ),
    norm_nonneg (𝓕 g ξ),norm_nonneg (𝓕 f ξ),norm_nonneg (𝓕 f ξ - 𝓕 g ξ),
    sq_nonneg (‖𝓕 f ξ‖ - ‖𝓕 f ξ - 𝓕 g ξ‖)]

end Stacks.Micro
