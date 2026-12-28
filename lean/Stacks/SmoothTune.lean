-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothRise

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

def retune (q : ℝ) : Patch.Spectrum D q :=
  ⟨S.dim,S.domain,S.b,S.φ,S.basis⟩

def countAt (v : Euc d → ℝ) (q : ℝ) :=
  (S.frequencies v 1).real (Icc (-q) q)

theorem countAt_eq (hv : v ∈ testFunctions univ) (hb : ∀ x, v x^2 ≤ 1) (hq : 0 ≤ q) :
    countAt S v q = ∫ x in D, v x ^ 2 * (retune S q).ρ x := by
  have he := (retune S q).frequency_trace v hq zero_lt_one hv.1.continuous hb
  rw [mul_one,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
    (fun x hx => by rw [(retune S q).off x hx,mul_zero])] at he
  exact he

theorem countAt_mono (v : Euc d → ℝ) : Monotone (countAt S v) := by
  intro a b hab
  refine measureReal_mono (Icc_subset_Icc (neg_le_neg hab) hab) ?_
  rcases le_or_gt 0 b with h|h
  · have he := (retune S b).frequency_mass v h zero_lt_one
    rw [mul_one] at he
    change (retune S b).frequencies v 1 (Icc (-b) b) ≠ ⊤
    rw [he]
    exact (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top).ne
  rw [Icc_eq_empty_of_lt (by linarith : b < -b),measure_empty]
  exact ENNReal.zero_ne_top

theorem RegularWindow.retune (H : RegularWindow T) (R : ℕ → ℝ) :
    RegularWindow (fun j => Packets.retune (T j) (R j)) := by
  intro a
  filter_upwards [H a] with c hc
  rcases hc with h|h
  · exact Or.inl ⟨h.openBall,h.paths⟩
  exact Or.inr h

theorem denom_shift (hq : Tendsto Q atTop atTop) (s : ℝ) (n : ℕ) :
    Tendsto (fun j => ((Q j+s)/Q j)^n) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := s)).div_atTop hq |>.const_add 1).pow n
  rw [add_zero,one_pow] at h
  refine h.congr' ?_
  filter_upwards [hq.eventually_gt_atTop 0] with j hj
  rw [add_div,div_self hj.ne']

theorem RegularWindow.offset (H : RegularWindow T) (hc : UnitEstimate T) (hη : TestFamily η)
    (hQ : Tendsto Q atTop atTop) (B : Edges.Band) (s : ℝ) :
    Tendsto (fun j => (countAt (T j) (η j) (Q j+s) -
      (∫ y, B.K.smooth 1 (Q j+s) y ∂(T j).frequencies (η j) 1)) / Q j^(d-1))
      atTop (𝓝 0) := by
  let R j := Q j + s
  have hr : Tendsto R atTop atTop := tendsto_atTop_add_const_right _ _ hQ
  let S j := Packets.retune (T j) (R j)
  have hu : UnitEstimate S := hc
  have hl := ((H.retune T R).sharp S (hu.cluster S hr) hη hr B zero_lt_one).mul
    (denom_shift hQ s (d-1))
  rw [zero_mul] at hl
  refine hl.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with j hj
  rw [countAt_eq (T j) (hη.1 j) (hη.bound j) hj.le,div_pow,← mul_div_assoc,div_mul_cancel₀ _
    (pow_ne_zero _ hj.ne')]
  rfl

end Stacks.Packets
