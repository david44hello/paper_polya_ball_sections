-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketClip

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


/-- Almost every center is either uniformly outside the tables, or
admits both time directions of the reflected path for almost every ray. -/
def Paths (P : ℕ → Body d M) :=
  ∀ a : ℝ, ∀ᵐ c ∂volume.restrict (closedBall (0 : Euc d) 5), Inside P c a ∨ Exterior P c

theorem Paths.localZero (H : Paths P) (hf : Shortenable f a)
    (hV : Focus r V) (hQ : Tendsto Q atTop atTop) :
    LocalZero V (fun j => clipped (T j) f (Q j)) 5 := by
  filter_upwards [H a,ae_restrict_mem (isClosed_closedBall (x := (0 : Euc d)) (ε := (5:ℝ))).measurableSet]
    with c hc hu
  have hm : ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, ∀ x ∈ closedBall c B,
      x ∈ (P j).region ↔ c ∈ (P j).region := by
    rcases hc with hi|he
    · obtain ⟨B,hB,h⟩ := hi.open_eventual
      exact ⟨B,hB,h.mono fun j hj => fun x hx => iff_of_true (hj hx)
        (hj (mem_closedBall_self hB.le))⟩
    obtain ⟨B,hB,h⟩ := he
    exact ⟨B,hB,h.mono fun j hj => fun x hx => iff_of_false (hj hx)
      (hj (mem_closedBall_self hB.le))⟩
  obtain ⟨B,hB,h⟩ := hm
  have hl := hc.elim (fun hi => hi.local_bulk T hf hV hQ) (fun he => he.local_bulk T f hV)
  intro ε hε
  filter_upwards [hl ε hε,near_spot hV hu,hV.small.eventually (gt_mem_nhds hB)] with n hn hs hδ
  filter_upwards [hn,h] with j hj he
  have ht := (spot_support c (hV.support n)).trans (closedBall_subset_closedBall hδ.le)
  rw [clip_eq _ _ _ hV hs (fun x hx => he x (ht hx)) hf.profile]
  exact hj

variable {χ : Euc d → ℝ}

theorem clipped_pair (hf : Profile f a) (q : ℝ) (hc : Continuous χ)
    (hb : ∀ x, |χ x| ≤ 1) (hs : tsupport χ ⊆ closedBall 0 5) :
    (∫ x, χ x * clipped S f q x) =
      (∫ x, χ x * normalized S f q x) - (∫ x in D, χ x) * coefficient d f := by
  have hi : Integrable (fun x => χ x * normalized S f q x) :=
    (normalized_int S hf q).bdd_mul hc.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs];exact hb _)
  have hm := S.domain.1.measurableSet
  have hj : Integrable (D.indicator (fun x => χ x * coefficient d f)) := by
    have hh : HasCompactSupport χ :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
    exact ((hc.integrable_of_hasCompactSupport hh).mul_const _).indicator hm
  rw [← integral_mul_const,← integral_indicator hm,← integral_sub hi hj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  by_cases hx : χ x = 0
  · by_cases hd : x ∈ D <;> simp [hx,hd]
  have hu : x ∈ closedBall (0 : Euc d) (41/8) :=
    closedBall_subset_closedBall (by norm_num : (5:ℝ) ≤ 41/8) (hs (subset_tsupport _ hx))
  rw [clipped,indicator_of_mem hu,mul_sub]
  by_cases hd : x ∈ D <;> simp [hd]

theorem Paths.bulk (H : Paths P) (hf : Shortenable f a) (hQ : Tendsto Q atTop atTop)
    {ψ : ℕ → Euc d → ℝ} (hψ : Tests ψ 5) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ j in atTop, ∀ᵐ x, ‖x‖ ≤ 41/8 → |normalized (T j) f (Q j) x| ≤ C) :
    Tendsto (fun j => (∫ x, ψ j x * normalized (T j) f (Q j) x) -
      (∫ x in (P j).region, ψ j x) * coefficient d f) atTop (𝓝 0) := by
  obtain ⟨r,V,hV⟩ := focus_exists d
  have ht := (H.localZero T hf hV hQ).test hV hψ
    (hb.mono fun j hj => clipping (T j) hC f (Q j) hf.profile hj)
  exact ht.congr' (.of_forall fun j =>
    clipped_pair (T j) hf.profile (Q j) (hψ.continuous j) (hψ.bound j) (hψ.support j))

end Stacks.Packets
