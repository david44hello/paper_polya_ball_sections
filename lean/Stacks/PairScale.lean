-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Ball
public import Drum.Proofs.ProjectionCompact
public import Drum.Proofs.AxialReal
public import Stacks.PairFrequency
public import Stacks.SolidDecay
@[expose] public noncomputable section

open Drum Drum.Projection MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace Stacks.Pair
open Stationary
variable {n : ℕ} {S : Set (Euc n)} {u v : H n} {a : ℝ}


open Real
variable {F G : ℂ → ℂ}

/-- Multiplication by a fixed complex scalar preserves both the form
domain and the support restriction. -/
theorem scalar_lift (hv : Ball.SupportedH1 S v) (z : ℂ) :
    ∃ w : H n, Supported S w ∧ low w = z • fourierL2 n v := by
  have hh : Ball.SupportedH1 S (z • v) := by
    constructor
    · refine (hv.1.const_mul (‖z‖^2)).congr ?_
      unfold Ball.density
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul z (fourierL2 n v)] with ξ hx
      rw [hx,Pi.smul_apply,norm_smul z,mul_pow,mul_left_comm]
    · filter_upwards [hv.2,ae_restrict_of_ae (Lp.coeFn_smul z v)] with x hx he
      rw [he,Pi.smul_apply,hx,smul_zero]
  obtain ⟨w,hw⟩ := lift hh.1
  refine ⟨w,supp_iff.mpr (hw.symm ▸ hh),?_⟩
  rw [← decoded,hw,map_smul]

def scalar (r A B X Y : ℝ) :=
  (r^2-1)*(A*X) + √(max (1-r^2) 0)*(A*Y + X*B) - B*Y

def phase (c ξ : Euc n) (δ : ℂ) :=
  Complex.exp ((-2 * π * ⟪c,ξ⟫ : ℝ) * Complex.I) * δ

theorem rescale (ha : 0 < a) (p : Euc n) (V Z T : ℂ) (X Y P : ℝ) :
    value a (a • p) V Z ((P*X) • T) ((a*P*Y) • T) =
    a^2 * (P * scalar ‖p‖ ⟪V,T⟫ (⟪Z,T⟫/a) X Y) := by
  have he : hemisphereSymbol a (a • p) = a * √(max (1-‖p‖^2) 0) := by
    rw [hemisphereSymbol,norm_smul,Real.norm_of_nonneg ha.le,mul_pow,
      show a^2 - a^2*‖p‖^2 = a^2*(1-‖p‖^2) by ring,
      show max (a^2*(1-‖p‖^2)) 0 = a^2 * max (1-‖p‖^2) 0 by
        rw [mul_max_of_nonneg _ _ (sq_nonneg a),mul_zero],
      Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
  rw [value,scalar,he,norm_smul,Real.norm_of_nonneg ha.le,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm T Z]
  field_simp

theorem wave_scaled (ha : 0 < a) (c u p : Euc n) (l : ℕ)
    {F : ℂ → ℂ} (hf : ∀ r : ℝ, (F r).im = 0) (δ : ℂ) :
    δ • Solid.wave a c u l F ((a/(2*π)) • p) =
      (⟪u,p⟫^l * (F (‖p‖^2 : ℂ)).re) • phase c ((a/(2*π)) • p) δ := by
  have he : ((2*π/a : ℝ) • ((a/(2*π)) • p)) = p := by
    rw [smul_smul,show 2*π/a * (a/(2*π)) = 1 by field_simp,one_smul]
  have hF : (((F (‖p‖^2 : ℂ)).re : ℝ) : ℂ) = F (‖p‖^2 : ℂ) := by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im,← Complex.ofReal_pow,hf]
  rw [Solid.wave,he,phase,Complex.real_smul,smul_eq_mul]
  push_cast
  rw [hF]
  ring

def row (a : ℝ) (c : Euc n) (δ : ℂ) (v : Euc n → ℂ) (p : Euc n) :=
  ⟪v ((a/(2*π)) • p), phase c ((a/(2*π)) • p) δ⟫

theorem scaled_value (ha : 0 < a) (c u p : Euc n) (l : ℕ)
    (hf : ∀ r : ℝ, (F r).im = 0) (hg : ∀ r : ℝ, (G r).im = 0) (δ : ℂ) (V Z : Euc n → ℂ) :
    let ξ := (a/(2*π)) • p
    value a ((2*π) • ξ) (V ξ) (Z ξ) (δ • Solid.wave a c u l F ξ)
      (((a:ℂ)*δ) • Solid.wave a c u l G ξ) =
    a^2 * (⟪u,p⟫^l * scalar ‖p‖ (row a c δ V p) (row a c δ Z p/a)
      (F (‖p‖^2 : ℂ)).re (G (‖p‖^2 : ℂ)).re) := by
  dsimp only
  have hδ (z : ℂ) : ((a:ℂ)*δ) • z = a • (δ • z) := by
    rw [Complex.real_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  rw [hδ,wave_scaled ha _ _ _ _ hf,
    wave_scaled ha _ _ _ _ hg,smul_smul a,← mul_assoc a,smul_smul (2*π),
    mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]
  exact rescale ha _ _ _ _ _ _ _

end Stacks.Pair
