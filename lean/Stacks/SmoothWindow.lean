-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothCorrelation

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

variable {V : ℕ → Euc d → ℝ} {r : ℕ → ℝ}

theorem WindowRays.resolved (H : WindowRays T c a) (hf : Shortenable f a)
    (hV : Focus r V) (hQ : Tendsto Q atTop atTop) : Resolved T c f V := by
  obtain ⟨A,hA,hd⟩ := H.openBall
  obtain ⟨g,b,hg,ha⟩ := hf A hA
  exact H.paths.mono fun ω h => h.limit T hg hV hQ hA ha hd

theorem WindowRays.diagonal (H : WindowRays T c a) (hf : Shortenable f a)
    (hV : Focus r V) (hQ : Tendsto Q atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      |average (V n) (normalized (T j) f (Q j)) c - coefficient d f| ≤ ε := by
  intro ε hε
  have hp : 0 < (2*π)⁻¹ ^ d := by positivity
  have he := H.resolved T hf hV hQ
  filter_upwards [he.angular T H.openBall hf hV hQ _ (div_pos hε hp)] with n hn
  filter_upwards [hn,hQ.eventually_gt_atTop 0] with j hj hq
  have hv := spot_test c (hV.test n)
  have hi := (bundle_trace (T j) hv hf.profile hq).1
  rw [average,localized _ hv hf.profile hq,coefficient,← mul_sub,abs_mul,
    abs_of_pos hp,← integral_sub hi (integrable_const _),mul_comm,← le_div_iff₀ hp]
  exact (abs_integral_le_integral_abs).trans hj

def Outside (U : ℕ → Set (Euc d)) (c : Euc d) :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, closedBall c B ⊆ (U j)ᶜ

def RegularWindow (T : ∀ j, Patch.Spectrum (U j) (Q j)) :=
  ∀ a : ℝ, ∀ᵐ c ∂volume.restrict (closedBall (0 : Euc d) 5), WindowRays T c a ∨ Outside U c

theorem RegularWindow.localZero (H : RegularWindow T) (hf : Shortenable f a)
    (hV : Focus r V) (hQ : Tendsto Q atTop atTop) :
    LocalZero V (fun j => clipped (T j) f (Q j)) 5 := by
  filter_upwards [H a,ae_restrict_mem (isClosed_closedBall (x := (0 : Euc d)) (ε := (5:ℝ))).measurableSet]
    with c hc hu
  intro ε hε
  rcases hc with hi|ho
  · obtain ⟨B,hB,h⟩ := hi.openBall
    filter_upwards [hi.diagonal T hf hV hQ ε hε,near_spot hV hu,
      hV.small.eventually_lt_const hB] with n hn hs hδ
    filter_upwards [hn,h] with j hj he
    have ht : tsupport (spot c (V n)) ⊆ U j := (spot_support c (hV.support n)).trans
      ((closedBall_subset_closedBall (by
        linarith [mul_nonneg (Real.sqrt_nonneg (d:ℝ)) hB.le])).trans he)
    have hy : c ∈ U j := he (mem_closedBall_self (by positivity))
    rw [clip_eq _ _ _ hV hs (fun x hx => iff_of_true (ht hx) hy) hf.profile,indicator_of_mem hy]
    exact hj
  obtain ⟨B,hB,h⟩ := ho
  filter_upwards [hV.small.eventually_lt_const hB] with n hn
  filter_upwards [h] with j hj
  have he : average (V n) (clipped (T j) f (Q j)) c = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hm : spot c (V n) x = 0
    · simp [hm]
    have hx : x ∉ U j := hj (closedBall_subset_closedBall hn.le (spot_support c (hV.support n)
      (subset_tsupport _ hm)))
    by_cases hy : x ∈ closedBall (0 : Euc d) (41/8) <;>
      simp [clipped,hy,hx,normalized_off (T j) f (Q j) hx]
  rw [he,abs_zero]
  exact hε.le

theorem RegularWindow.bulk (H : RegularWindow T) (hf : Shortenable f a) (hQ : Tendsto Q atTop atTop)
    {ψ : ℕ → Euc d → ℝ} (hψ : Tests ψ 5) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ j in atTop, ∀ᵐ x, ‖x‖ ≤ 41/8 → |normalized (T j) f (Q j) x| ≤ C) :
    Tendsto (fun j => (∫ x, ψ j x * normalized (T j) f (Q j) x) -
      (∫ x in U j, ψ j x) * coefficient d f) atTop (𝓝 0) := by
  obtain ⟨r,V,hV⟩ := focus_exists d
  have ht := (H.localZero T hf hV hQ).test hV hψ
    (hb.mono fun j hj => clipping (T j) hC f (Q j) hf.profile hj)
  exact ht.congr' (.of_forall fun j =>
    clipped_pair (T j) hf.profile (Q j) (hψ.continuous j) (hψ.bound j) (hψ.support j))

end Stacks.Packets
