-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Regular
public import Stacks.SobolevDeriv

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped FourierTransform
namespace Stacks.Sobolev

open scoped Real ComplexConjugate InnerProductSpace

theorem parseval {f g : ℝ → ℂ} (fi : Integrable f) (gi : Integrable g)
    (f2 : MemLp f 2 volume) (g2 : MemLp g 2 volume) :
    (∫ x, g x * conj (f x)) = ∫ k, 𝓕 g k * conj (𝓕 f k) := by
  let u : LineL2 := f2.toLp _
  let v : LineL2 := g2.toLp _
  have hu : ⇑u =ᵐ[volume] f := f2.coeFn_toLp
  have hv : ⇑v =ᵐ[volume] g := g2.coeFn_toLp
  calc
    _ = ⟪u, v⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu,hv] with x hx hy
      rw [RCLike.inner_apply, hx, hy]
    _ = ⟪𝓕 u, 𝓕 v⟫_ℂ := (Lp.inner_fourier_eq u v).symm
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [fourier_coe fi hu, fourier_coe gi hv] with x hx hy
      rw [RCLike.inner_apply, hx, hy]

def modulate (f : ℝ → ℝ) (k x : ℝ) : ℂ := 𝐞 (-(x*k)) • (f x : ℂ)

theorem shift (f : ℝ → ℝ) (k x : ℝ) :
    𝓕 (modulate f k) (-x) = spectrum f (k-x) := by
  rw [Real.fourier_real_eq, spectrum, Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards with y
  rw [modulate, ← mul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- The Fourier transform of the square is a correlation. -/
theorem square_transform {f : ℝ → ℝ} (hi : Integrable f) (h2 : MemLp f 2 volume) (k : ℝ) :
    spectrum (fun x => f x ^ 2) k =
      ∫ x, spectrum f (k-x) * conj (spectrum f (-x)) := by
  have fi : Integrable (fun x => (f x : ℂ)) := hi.ofReal
  have f2 : MemLp (fun x => (f x : ℂ)) 2 volume := h2.ofReal
  have gi : Integrable (modulate f k) := by
    change Integrable (fun x => 𝐞 (-(x*k)) • (f x : ℂ))
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      (Real.fourierIntegral_convergent_iff k).2 fi
  have g2 : MemLp (modulate f k) 2 volume := by
    refine f2.of_le gi.aestronglyMeasurable ?_
    filter_upwards with x
    simp [modulate]
  calc
    _ = ∫ x, modulate f k x * conj (f x : ℂ) := by
      rw [spectrum, Real.fourier_real_eq]
      simp [modulate, Circle.smul_def, pow_two, mul_assoc]
    _ = _ := by
      rw [parseval fi gi f2 g2, ← integral_neg_eq_self
        (fun x => 𝓕 (modulate f k) x * conj (𝓕 (fun t => (f t : ℂ)) x)) volume]
      simp only [shift, spectrum]

theorem four_of_square {f : ℝ → ℝ} (h2 : MemLp f 2 volume)
    (h : MemLp (spectrum (fun x => f x ^ 2)) 2 volume) : MemLp f 4 volume := by
  have i : Integrable (fun x => ((f x ^ 2 : ℝ) : ℂ)) := h2.integrable_sq.ofReal
  have m := memLp_of_fourier i h
  rw [← integrable_norm_rpow_iff h2.aestronglyMeasurable (by norm_num) (by norm_num)]
  have t := m.norm.integrable_sq
  norm_num [Complex.norm_real, norm_pow, ← pow_mul] at t ⊢
  simpa only [(show _root_.Even (4 : ℕ) from ⟨2, rfl⟩).pow_abs] using t

end Stacks.Sobolev
