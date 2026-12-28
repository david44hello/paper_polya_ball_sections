-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroTemporalGap

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {ψ : ℝ → ℝ} {A C δ l τ : ℝ}

variable {E : Set (Euc d)} {r : ℝ} {I : Finset ℕ} {L : ℕ → ℝ} {u f : ℕ → Euc d → ℝ}

def sumPower (I : Finset ℕ) (c : ℕ → ℝ) (u : ℕ → Euc d → ℝ) :=
  mass (fun x => ∑ i ∈ I, c i * u i x)

theorem Component.weighted (H : Component E r A C I L u f)
    {M : ℝ} (hM : 0 < M) (c : ℕ → ℝ) (hc : ∀ i ∈ I, |c i| ≤ M) :
    sumPower I c u ≤ C*M^2 ∧ sumPower I c f ≤ C*A^2*M^2 := by
  let a := fun i => c i / M
  have he (v : ℕ → Euc d → ℝ) : sumPower I c v = sumPower I a v * M^2 := by
    unfold sumPower mass
    rw [← integral_mul_const]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    dsimp only
    rw [← mul_pow,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by unfold a;field_simp
  obtain ⟨hu,hf⟩ := H.size a (fun i hi => by
    unfold a; rw [abs_div,abs_of_pos hM,div_le_one hM]; exact hc i hi)
  rw [he u,he f]
  exact ⟨mul_le_mul_of_nonneg_right hu (sq_nonneg _),mul_le_mul_of_nonneg_right hf (sq_nonneg _)⟩

def filteredSize (I : Finset ℕ) (L : ℕ → ℝ) (u f : ℕ → Euc d → ℝ) (A : ℝ) (c : ℕ → ℝ) :=
  A^2 * sumPower I c u + sumPower I (fun i => c i*L i^2) u + sumPower I c f

theorem Component.bounded (H : Component E r A C I L u f)
    (hC : 0 ≤ C) (hA : 1 ≤ A) (hL : ∀ i ∈ I, L i ∈ Icc (A/2) (2*A))
    {M : ℝ} (hM : 0 < M) (c : ℕ → ℝ) (hc : ∀ i ∈ I, A^2 * |c i| ≤ M) :
    filteredSize I L u f A c ≤ 18*C*M^2 := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have h₁ := H.weighted (div_pos hM (by positivity : 0 < A^2)) c
    (fun i hi => (le_div_iff₀' (by positivity : 0 < A^2)).mpr (hc i hi))
  have h₂ : ∀ i ∈ I, |c i*L i^2| ≤ 4*M := by
    intro i hi
    have ht := pow_le_pow_left₀ (le_trans (by positivity) (hL i hi).1) (hL i hi).2 2
    rw [abs_mul,abs_of_nonneg (sq_nonneg (L i))]
    nlinarith only [hc i hi,mul_le_mul_of_nonneg_left ht (abs_nonneg (c i))]
  have h₃ := (H.weighted (by positivity : 0 < 4*M) _ h₂).1
  have he : C*A^2*(M/A^2)^2 ≤ C*M^2 := by
    rw [show C*A^2*(M/A^2)^2 = C*M^2/A^2 by field_simp]
    exact div_le_self (by positivity) (one_le_pow₀ hA)
  have h₄ := mul_le_mul_of_nonneg_left h₁.1 (sq_nonneg A)
  unfold filteredSize
  linarith only [h₄,h₁.2,h₃,he]

theorem Component.uniform_time (H : Component E r A C I L u f)
    (hC : 0 ≤ C) (hA : 1 ≤ A) (hL : ∀ i ∈ I, L i ∈ Icc (A/2) (2*A))
    {M : ℝ} (hM : 0 < M) (ht : ∀ l ∈ Icc (A/2) (2*A), A^2 * ‖toneFT ψ A l τ‖ ≤ M) :
    filteredSize I L u f A (fun i => (toneFT ψ A (L i) τ).re) ≤ 18*C*M^2 ∧
    filteredSize I L u f A (fun i => (toneFT ψ A (L i) τ).im) ≤ 18*C*M^2 := by
  exact ⟨H.bounded hC hA hL hM _ (fun i hi =>
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (sq_nonneg A)).trans (ht _ (hL _ hi))),
    H.bounded hC hA hL hM _ (fun i hi =>
      (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (sq_nonneg A)).trans (ht _ (hL _ hi)))⟩

end Stacks.Micro
