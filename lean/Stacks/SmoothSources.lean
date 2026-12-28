-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothUnit

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

variable {D : ℕ → Set (Euc d)} {q : ℕ → ℝ} {v : ℕ → Euc d → ℝ}
  (S : ∀ j, Patch.Spectrum (D j) (q j))

/-- A single uniform graph, with the projector measured in the smaller
ball. The comparison density is that of the frozen reflected wall. -/
def LocalProjectors (d : ℕ) :=
  2 ≤ d → ∀ (a : Euc d) (r : ℝ), 0 < r →
    ∀ (D : ℕ → Set (Euc d)) (q : ℕ → ℝ)
      (S : ∀ j, Patch.Spectrum (D j) (q j)),
    (∀ j, Stretch.Smooth (D j)) →
    (∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, Graph (D j) a r n C) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ᵐ x,
      x ∈ Metric.ball a (r/2) → Projected (S j) x C

/-- The first Riesz mean on the same class of graphs, using the true
spatial and surface densities of each member of the sequence. -/
def LocalMeans (d : ℕ) :=
  2 ≤ d → ∀ (a : Euc d) (r : ℝ), 0 < r →
    ∀ (D : ℕ → Set (Euc d)) (q : ℕ → ℝ)
      (S : ∀ j, Patch.Spectrum (D j) (q j)) (η : ℕ → Euc d → ℝ),
    (∀ j, Stretch.Smooth (D j)) →
    (∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, Graph (D j) a r n C) →
    (∀ j, ContDiff ℝ ∞ (η j)) → (∀ j x, η j x ^ 2 ≤ 1) →
    (∀ j, tsupport (η j) ⊆ ball a (r/2)) → Controlled η univ →
    FirstMean S η

theorem Problem.Uniform.graphs (h : Problem.Uniform P) (hs : 0 < σ) (hl : 20*σ ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : Euc d, ‖a‖ ≤ 21/4 → ∀ n : ℕ, ∃ C : ℝ,
      ∀ᶠ j in atTop, Graph (P j).domainInUnits a r n C := by
  obtain ⟨r,hr,hsize,hdir⟩ := Problem.common_large hs hl h
  refine ⟨r/5,by positivity,fun a ha n => ?_⟩
  have sub : ball a (6*r) ⊆ closedBall (0:Euc d) 6 := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    linarith [norm_sub_norm_le z a,dist_eq_norm z a,mem_ball.mp hz]
  have hc : Controlled (fun j => (P j).defining) (ball a (6*r)) := by
    intro l
    obtain ⟨C,hC⟩ := Problem.control_defining hs hl h l
    exact ⟨C,hC.mono fun j hj x hx => hj x (sub hx)⟩
  obtain ⟨C,hC⟩ := prepare_charts (inverse_jet (d := d)) hr (by positivity : 0 < σ/8)
    (fun j => (P j).smooth_defining) (fun j z _ => (P j).in_domain z)
    (hdir.mono fun j hj => hj _ ha) hc n
  exact ⟨C,hC.mono fun _ => graph_of_prepared hr⟩

theorem LocalProjectors.windows (H : LocalProjectors d) (hd : 2 ≤ d)
    (hs : 0 < σ) (hl : 20*σ ≤ 1) (h : Problem.Uniform P)
    (hD : ∀ j, Stretch.Smooth (P j).domainInUnits)
    (T : ∀ j, Patch.Spectrum (P j).domainInUnits (P j).freq) : UnitEstimate T := by
  obtain ⟨r,hr,hg⟩ := h.graphs hs hl
  let K := closedBall (0 : Euc d) (41/8)
  obtain ⟨N⟩ := Patch.select (K := K) (r := fun _ => r/10) (isCompact_closedBall _ _)
    (fun _ _ => by positivity)
  have he (i : Fin N.n) := H hd (N.c i) r hr _ _ T hD
    (hg _ (by
      have h₁ := mem_closedBall.mp (N.mem i)
      rw [dist_zero_right] at h₁
      linarith))
  choose C hC hB using he
  let B := ∑ i, C i
  have hb : 0 ≤ B := Finset.sum_nonneg (fun i _ => hC i)
  refine ⟨(4*Stretch.c d*d+B+B)*3^(d-1),?_,?_⟩
  · have := Stretch.c_pos d
    positivity
  filter_upwards [eventually_all.mpr hB] with j hj
  filter_upwards [ae_all_iff.mpr hj] with x hx hh
  obtain ⟨i,hi⟩ := N.cover x (by simpa [K,mem_closedBall])
  have hp := hx i (ball_subset_ball (by change 4*(r/10) ≤ r/2;linarith) hi)
  obtain ⟨v,hv⟩ := hp
  have hm : C i ≤ B := Finset.single_le_sum (f := C) (fun l _ => hC l) (Finset.mem_univ _)
  exact Projected.unit (T j) hb ⟨v,fun n => (hv n).trans (mul_le_mul_of_nonneg_right hm
    (by positivity))⟩

end Stacks.Short
