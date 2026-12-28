-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketTime

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}

open scoped ComplexConjugate

theorem conj_start (v : Euc d → ℝ) (ξ : Euc d) :
    conj (FreeWave.start v ξ) = ∫ x, (v x : ℂ) * phase x ξ := by
  rw [FreeWave.start,Real.fourier_eq',← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [toC,phase,smul_eq_mul,map_mul,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,
    real_inner_comm x ξ]
  push_cast
  ring_nf

theorem phase_power (hv : v ∈ testFunctions univ) (ξ : Euc d) :
    (∫ x, v x * (phase x ξ * FreeWave.start v ξ).re) = ‖FreeWave.start v ξ‖^2 := by
  have hi : Integrable (fun x => (v x : ℂ) * phase x ξ) :=
    (input_int hv).mul_bdd (c := 1) (by unfold phase;fun_prop)
      (.of_forall fun x => (phase_unit x ξ).le)
  have he : (∫ x, ((v x : ℂ) * phase x ξ * FreeWave.start v ξ).re) =
      (∫ x, (v x : ℂ) * phase x ξ * FreeWave.start v ξ).re :=
    integral_re (hi.mul_const (FreeWave.start v ξ))
  rw [integral_mul_const,← conj_start,mul_comm,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at he
  refine Eq.trans ?_ he
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [mul_assoc,Complex.re_ofReal_mul]

theorem density (hv : v ∈ testFunctions univ) {m : Euc d → ℝ}
    (hc : Continuous m) {C : ℝ} (hb : ∀ ξ, |m ξ| ≤ C) :
    (∫ x, v x * value (times m (FreeWave.start v)) x) =
      ∫ ξ, m ξ * ‖FreeWave.start v ξ‖ ^ 2 := by
  let g := FreeWave.start v
  have hg : Moments g := start_moments hv
  have hi : Integrable (times m g) :=
    hg.int.bdd_mul (c := C) (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      (.of_forall fun ξ => by rw [Complex.norm_real,Real.norm_eq_abs];exact hb ξ)
  have h := (hv.1.continuous.integrable_of_hasCompactSupport (μ := volume) hv.2.1).mul_prod hi.norm
  let F := fun x ξ => v x * (phase x ξ * times m g ξ).re
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h₁ := hv.1.continuous
    have h₂ := hg.cont
    refine h.norm.mono' (by unfold Function.uncurry F phase times;fun_prop)
      (.of_forall fun p => ?_)
    change ‖v p.1 * (phase p.1 p.2 * times m g p.2).re‖ ≤ ‖v p.1 * ‖times m g p.2‖‖
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (norm_nonneg _),Real.norm_eq_abs (Complex.re _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,phase_unit,one_mul])
  have hx (x) : v x * value (times m g) x = ∫ ξ, F x ξ := by
    have he : (∫ ξ, (phase x ξ * times m g ξ).re) = (∫ ξ, phase x ξ * times m g ξ).re :=
      integral_re (FreeWave.integrable hi x)
    rw [value,inverse,← he]
    exact (integral_const_mul _ _).symm
  change (∫ x, v x * value (times m g) x) = _
  simp_rw [hx]
  rw [integral_integral_swap (f := F) hF]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [← phase_power hv,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [F,times,g]
  rw [mul_left_comm (phase x ξ),Complex.re_ofReal_mul,mul_left_comm (v x)]

end Stacks.Packets
