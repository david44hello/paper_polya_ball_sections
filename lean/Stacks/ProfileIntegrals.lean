-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.ProfileCore
public import Stacks.ProfileInterval
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal ComplexConjugate FourierTransform
namespace Stacks.Radial
open Stationary
variable {R : ℝ} {s m : ℕ} {F G : ℂ → ℂ}


open Drum
variable {η : ℝ → ℝ}

/-- The exponential type bound controls both profiles uniformly on
nonnegative real arguments, independently of the frequency. -/
theorem bounded (h : Data R s F G) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Euc m, ‖F (‖x‖^2 : ℂ)‖ ≤ C ∧ ‖G (‖x‖^2 : ℂ)‖ ≤ C := by
  obtain ⟨C,hc,hg⟩ := h.growth
  exact ⟨C,hc,fun x => by simpa using hg (‖x‖:ℂ)⟩

theorem fast_pair {A W : ℂ → ℂ} (ha : Continuous A) (hw : Fast R W)
    {C : ℝ} (hb : ∀ x : Euc m, ‖A (‖x‖^2 : ℂ)‖ ≤ C)
    (g : Euc m → ℝ) (hg : Continuous g) (hl : ∀ x, ‖g x‖ ≤ (1+‖x‖)^2) :
    Integrable (fun x : Euc m => g x * (A (‖x‖^2 : ℂ) * conj (W (‖x‖^2 : ℂ))).re) := by
  have hc := hw.entire.continuous
  have hi := hw.polynomial (μ := (volume : Measure (Euc m)))
    (a := fun x => ‖x‖^2) (by fun_prop) (fun x => le_rfl) 2
  refine (hi.const_mul C).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs,Complex.ofReal_pow]
  refine le_trans (mul_le_mul (hl x) (Complex.abs_re_le_norm _) (abs_nonneg _)
    (by positivity)) ?_
  rw [norm_mul,RCLike.norm_conj,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb x)
    (norm_nonneg _)) (by positivity)

theorem integrand (h : Data R s F G) (hr : 0 < R) (hη : Even.Test R η) (m : ℕ) :
    Integrable (Ball.integrand m F G η) := by
  obtain ⟨C,_,hb⟩ := bounded (m := m) h
  obtain ⟨hf,hg⟩ := fast hη hr
  have hb₁ x := (hb x).1
  have hb₂ x := (hb x).2
  have hi := fast_pair h.entireF.continuous hf hb₁ (fun x => ‖x‖^2-1) (by fun_prop)
    (by intro x; rw [Real.norm_eq_abs,abs_le]; constructor <;> nlinarith [norm_nonneg x])
  have hm (x : Euc m) : ‖hemisphereSymbol 1 x‖ ≤ (1+‖x‖)^2 := by
    rw [Real.norm_of_nonneg (hemisphereSymbol_nonneg _ _)]
    exact (hemisphereSymbol_le zero_le_one x).trans (by nlinarith [norm_nonneg x])
  have hj := fast_pair h.entireF.continuous hg hb₁ _ (continuous_hemisphereSymbol _) hm
  have hk := fast_pair h.entireG.continuous hf hb₂ _ (continuous_hemisphereSymbol _) hm
  have hn := fast_pair h.entireG.continuous hg hb₂ (fun _ => 1) continuous_const
    (by intro x; rw [norm_one]; nlinarith [norm_nonneg x])
  apply ((hi.add (hj.add hk)).sub hn).congr
  refine ae_of_all _ fun x => ?_
  simp only [Ball.integrand,mul_add,one_mul,Pi.add_apply,Pi.sub_apply]
  have he (a b : ℂ) : (a * conj b).re = (b * conj a).re := by
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [he (G _) (variationF η _)]

/-- The two stationary profiles vanish under the radial Fourier hypotheses
and the variation identity. The integrability for the identity is proved. -/
theorem unique (hr : 0 < R) (hm : 1 ≤ m) (h : Data R (m-1) F G)
    (ht : ∀ η, Even.Test R η →
      spectralVariation m F G (variationF η) (variationG η) = 0) :
    (∀ z, F z = 0) ∧ (∀ z, G z = 0) :=
  rigidity hr hm h fun η hη => ⟨integrand h hr hη _,ht η hη⟩

end Stacks.Radial
