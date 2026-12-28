-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothBand

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}
open Stacks.Polytope Metric
variable {ω : Direction d} {g : ℝ → ℝ} {b : ℝ}

variable {U : ℕ → Set (Euc d)} {Q : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (Q j)) {c : Euc d} {δ A : ℝ}

variable {η : ℕ → Euc d → ℝ}

variable {C K : ℝ} {x : Euc d}

def inverseWidth (n : ℕ) := 1 / (1+(n:ℝ))^2

theorem inverseWidth_sum : Summable inverseWidth := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  unfold inverseWidth
  simpa only [Nat.cast_add,Nat.cast_one,add_comm] using (summable_nat_add_iff 1).mpr hs

theorem UnitBound.one_shell (h : UnitBound S x C) (hc : 0 ≤ C) (hq : 1 ≤ q)
    (n : ℕ) (I : Finset ℕ) (hi : ∀ m ∈ I, shell D q m = n)
    (hk : 0 ≤ K) (hf : ∀ r : ℝ, 0 ≤ r → (1+|r-q|)^(d-1+2) * |edges f q r| ≤ K) :
    ∑ m ∈ I, ‖edges f q (root D m) * S.φ m x ^ 2‖ ≤
      (2*C*2^(d-1)*K*q^(d-1)) * inverseWidth n := by
  have ht : 0 < 1 + (n:ℝ) := by positivity
  have he (m) (hm : m ∈ I) : |edges f q (root D m)| ≤ K/(1+n)^(d-1+2) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    have hv : 1+(n:ℝ) ≤ 1+|root D m-q| := by linarith [(shell_mem (hi m hm)).1]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hv _) (abs_nonneg _)).trans
      (hf _ (Real.sqrt_nonneg _))
  calc
    _ ≤ (K/(1+n)^(d-1+2)) * ∑ m ∈ I, S.φ m x^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (S.φ m x))]
      exact mul_le_mul_of_nonneg_right (he m hm) (sq_nonneg _)
    _ ≤ (K/(1+n)^(d-1+2)) * (2*C*(2*q*(1+n))^(d-1)) :=
      mul_le_mul_of_nonneg_left (h.shell_le S hc hq n I hi) (by positivity)
    _ = _ := by
      rw [inverseWidth,pow_add,mul_pow,mul_pow]
      field_simp

theorem UnitBound.bound (h : UnitBound S x C) (hc : 0 ≤ C) (hq : 1 ≤ q)
    (hk : 0 ≤ K) (hf : ∀ r : ℝ, 0 ≤ r → (1+|r-q|)^(d-1+2) * |edges f q r| ≤ K) :
    |normalized S f q x| ≤ (2*C*2^(d-1)*K) * ∑' n, inverseWidth n := by
  let A := 2*C*2^(d-1)*K*q^(d-1)
  have hp := zero_lt_one.trans_le hq
  have ha : 0 ≤ A := by unfold A;positivity
  let g := fun m => edges f q (root D m) * S.φ m x ^ 2
  have ht (I : Finset ℕ) : ∑ m ∈ I, ‖g m‖ ≤ ∑' n, A * inverseWidth n := by
    let J := I.image (shell D q)
    have hm : ∀ m ∈ I, shell D q m ∈ J := fun _ h => Finset.mem_image_of_mem _ h
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine le_trans (Finset.sum_le_sum (g := fun n => A * inverseWidth n) (fun n _ =>
      h.one_shell S hc hq n _ (fun _ ha => (Finset.mem_filter.mp ha).2) hk hf)) ?_
    exact (inverseWidth_sum.mul_left A).sum_le_tsum J (fun n _ =>
      mul_nonneg ha (by unfold inverseWidth;positivity))
  have hs := summable_of_sum_le (fun _ => norm_nonneg _) ht
  have hh := (norm_tsum_le_tsum_norm hs).trans (le_of_tendsto' hs.hasSum ht)
  rw [Real.norm_eq_abs,tsum_mul_left] at hh
  unfold normalized diagonalTest
  simp only [one_mul,abs_div,abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _)]
  exact hh.trans_eq (by unfold A;ring)

theorem UnitEstimate.cluster (h : UnitEstimate T) (hq : Tendsto Q atTop atTop) :
    Cluster T := by
  obtain ⟨C,hC,hb⟩ := h
  intro f a hf
  obtain ⟨K,hK,hh⟩ := edge_power hf (d-1+2)
  refine ⟨(2*C*2^(d-1)*K) * ∑' n, inverseWidth n,
    mul_nonneg (by positivity) (tsum_nonneg fun n => by unfold inverseWidth;positivity),?_⟩
  filter_upwards [hb,hq.eventually (eventually_ge_atTop 1)] with j hj hq'
  filter_upwards [hj] with x hx hm
  exact (hx hm).bound (T j) hC hq' hK (fun r => hh _ r (zero_le_one.trans hq'))

end Stacks.Packets
