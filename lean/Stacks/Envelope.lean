-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Residual

@[expose] public noncomputable section
open Drum
namespace Stacks.Domain

/-- Non-strict counting with a permitted multiple of the first-mean deficit,
on the entire range through the frequency k. -/
def NearBound (A : Domain) (k η : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ k → -η * A.meanDeficit 1 u ≤ A.deficit u

/-- Two consecutive powers, for the sum on the other factor's modes. -/
def Envelope (A : Domain) (k a b : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ k^2 →
    (dirichletCount A.carrier t : ℝ) ≤ weylConst 0 A.dim *
      (a * t ^ ((A.dim:ℝ)/2) + b * t ^ ((A.dim:ℝ)/2 - 1))

variable {A B U : Domain} {k η a b : ℝ}

/-- Section B7. Convert the bound at every smaller frequency into an envelope
at the product time. The second coefficient scales like k squared. -/
theorem near_envelope (U : Domain) (hk : 0 < k) (hη : 0 ≤ η)
    (h : A.NearBound k η) :
    A.Envelope k (A.size + η * A.loss (U.time k))
      (η * A.loss (U.time k) * (6 * (A.dim + 2) / (U.dim:ℝ)) * k^2) := by
  intro t ht ht'
  have ht0 := Real.sqrt_pos.mpr ht
  have hs := Real.sq_sqrt ht.le
  have hq := h _ ht0 (Real.sqrt_le_iff.mpr ⟨hk.le, ht'⟩)
  have hm := (A.means ht0 le_rfl (U.time_pos hk)).2
  rw [timeScale, hs] at hm
  rw [Domain.deficit, hs] at hq
  have hc := weylConst_pos (le_refl (0:ℝ)) A.dim
  have hp := (div_le_iff₀ (mul_pos hc (pow_pos ht0 A.dim))).mp
    (show (dirichletCount A.carrier t : ℝ) / (weylConst 0 A.dim * Real.sqrt t ^ A.dim) ≤
      A.size + η * ((1 + 6 * (((A.dim:ℝ) + 2 * 1) / (12*t)) / U.time k) *
        A.loss (U.time k)) by nlinarith only [hq, mul_le_mul_of_nonneg_left hm hη])
  apply hp.trans_eq
  have hd : (0:ℝ) < U.dim := by exact_mod_cast U.hd
  have he : Real.sqrt t ^ A.dim = t ^ ((A.dim:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le]
    ring_nf
  rw [he, Real.rpow_sub_one ht.ne']
  unfold time
  field_simp
  ring

/-- Summation over residuals strictly above zero, using a closed count inside
each summand. No endpoint modes are lost. -/
theorem envelope_sum (hs : U.Separated A B) (hk : 0 < k) (h : A.Envelope k a b) :
    (dirichletCount U.carrier (k^2) : ℝ) ≤ weylConst 0 A.dim *
      (a * (∑ j ∈ B.active (k^2), (B.leftOver (k^2) j)^((A.dim:ℝ)/2)) +
       b * (∑ j ∈ B.active (k^2), (B.leftOver (k^2) j)^((A.dim:ℝ)/2 - 1))) := by
  rw [hs.2.2 _ (sq_pos_of_pos hk), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact h _ (B.leftOver_bounds hj).1 (B.leftOver_bounds hj).2

/-- The lower moment can be estimated using a coarse Riesz bound with constant
C. At order at least one C can be replaced by one. -/
def UpperAt (B : Domain) (σ E C : ℝ) : Prop :=
  riesz B.carrier σ E ≤ C * weylConst σ B.dim * E ^ ((B.dim:ℝ)/2 + σ) * B.size

theorem upper_at_one (B : Domain) {σ E : ℝ} (hσ : 1 ≤ σ) (hE : 0 < E) :
    B.UpperAt σ E 1 := by
  have hk := Real.sqrt_pos.mpr hE
  have hg : 0 < σ := by linarith
  have hγ := timeScale_pos B.hd hg.le hk
  have hl := (B.loss_bounds hγ.le).1.trans (B.means hk hσ zero_lt_one).1
  have he : B.meanDeficit σ (Real.sqrt E) = freq B.carrier σ (Real.sqrt E) := by
    simp only [meanDeficit, size, freq, riesz, ite_eq_right hg.ne']
  rw [he, ← deficit_sqrt B.carrier σ hE, Drum.deficit] at hl
  unfold UpperAt
  rw [one_mul, mul_comm]
  exact (div_le_iff₀ (mul_pos (weylConst_pos hg.le B.dim) (Real.rpow_pos_of_pos hE _))).mp
    (sub_nonneg.mp hl)

theorem residual_second {p : ℕ} (hp : 2 ≤ p) (hk : 0 < k) {C : ℝ}
    (hu : B.UpperAt ((p:ℝ)/2-1) (k^2) C) :
    weylConst 0 p * (∑ j ∈ B.active (k^2), (B.leftOver (k^2) j)^((p:ℝ)/2 - 1)) ≤
      weylConst 0 (p+B.dim) * k^(p+B.dim) *
        (C * (((p:ℝ) + B.dim)/p) * B.size / k^2) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hsum := (B.sum_leftOver (by linarith : 0 ≤ (p:ℝ)/2 - 1)).trans hu
  refine (mul_le_mul_of_nonneg_left hsum (weylConst_pos le_rfl p).le).trans_eq ?_
  have hw := weyl_second hp B.dim
  rw [← Real.rpow_natCast_mul hk.le, Nat.cast_ofNat,
    show 2 * ((B.dim:ℝ)/2 + ((p:ℝ)/2 - 1)) = ↑(p+B.dim)- (2:ℕ) by push_cast; ring,
    Real.rpow_sub hk, Real.rpow_natCast, Real.rpow_natCast]
  rw [show ∀ u v w : ℝ, weylConst 0 p * (u * weylConst ((p:ℝ)/2-1) B.dim * v * w) =
      (weylConst 0 p * weylConst ((p:ℝ)/2-1) B.dim) * u * v * w from fun _ _ _ => by ring, hw]
  ring

end Stacks.Domain
