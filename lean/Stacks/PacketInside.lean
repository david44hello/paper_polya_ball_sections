-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketDiagonal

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

variable {M : ℕ} {P : ℕ → Body d M} {Q : ℕ → ℝ} {c : Euc d} {δ A : ℝ}

variable {V : ℕ → Euc d → ℝ} {r : ℕ → ℝ}

variable (T : ∀ j, Patch.Spectrum (P j).region (Q j))


def average (v h : Euc d → ℝ) (c : Euc d) := ∫ x, spot c v x ^ 2 * h x

theorem Shortenable.profile (hf : Shortenable f a) : Profile f a := by
  obtain ⟨_,_,h,_⟩ := hf 1 zero_lt_one
  exact h.test

theorem Inside.diagonal (H : Inside P c a) (hf : Shortenable f a)
    (hV : Focus r V) (hQ : Tendsto Q atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      |average (V n) (normalized (T j) f (Q j)) c - coefficient d f| ≤ ε := by
  intro ε hε
  have hp : 0 < (2*π)⁻¹ ^ d := by positivity
  filter_upwards [H.angular T hf hV hQ _ (div_pos hε hp)] with n hn
  filter_upwards [hn,hQ.eventually_gt_atTop 0] with j hj hq
  have hv := spot_test c (hV.test n)
  have hi := (bundle_trace (T j) hv hf.profile hq).1
  rw [average,localized _ hv hf.profile hq,coefficient,← mul_sub,abs_mul,
    abs_of_pos hp,← integral_sub hi (integrable_const _),mul_comm,← le_div_iff₀ hp]
  exact (abs_integral_le_integral_abs).trans hj

theorem Inside.open_eventual (H : Inside P c a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, closedBall c B ⊆ (P j).region := by
  obtain ⟨B,hB,h⟩ := H.openBall
  exact ⟨B,hB,h.mono fun j hj => (closedBall_subset_closedBall
    (le_add_of_nonneg_right (show 0 ≤ Real.sqrt d*B by positivity))).trans hj⟩

theorem Inside.local_bulk (H : Inside P c a) (hf : Shortenable f a)
    (hV : Focus r V) (hQ : Tendsto Q atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      |average (V n) (normalized (T j) f (Q j)) c -
        (P j).region.indicator (fun _ => coefficient d f) c| ≤ ε := by
  obtain ⟨B,hB,h⟩ := H.open_eventual
  intro ε hε
  filter_upwards [H.diagonal T hf hV hQ ε hε] with n hn
  filter_upwards [h,hn] with j hj he
  rwa [indicator_of_mem (hj (mem_closedBall_self hB.le))]

def Exterior (P : ℕ → Body d M) (c : Euc d) :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, closedBall c B ⊆ (P j).regionᶜ

theorem Exterior.local_bulk (H : Exterior P c) (f : ℝ → ℝ) (hV : Focus r V) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      |average (V n) (normalized (T j) f (Q j)) c -
        (P j).region.indicator (fun _ => coefficient d f) c| ≤ ε := by
  obtain ⟨B,hB,h⟩ := H
  intro ε hε
  filter_upwards [hV.small.eventually (gt_mem_nhds hB)] with n hn
  filter_upwards [h] with j hj
  have hz : average (V n) (normalized (T j) f (Q j)) c = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hm : spot c (V n) x = 0
    · simp [hm]
    have hx := hj (closedBall_subset_closedBall hn.le (spot_support c (hV.support n)
      (subset_tsupport _ hm)))
    simp only [normalized_off (T j) f (Q j) hx,mul_zero,Pi.zero_apply]
  rw [hz,indicator_of_notMem (hj (mem_closedBall_self hB.le)),sub_zero,abs_zero]
  exact hε.le

end Stacks.Packets
