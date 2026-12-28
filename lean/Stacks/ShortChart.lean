-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ShortSum
public import Stacks.ShortDomain

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
open scoped ContDiff
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ}

/-- Local Euclidean phase integral with energy cutoff one. -/
def principal (D : Set (Euc d)) (η : Euc d → ℝ) :=
  (∫ x in D, ∫ _ in closedBall (0 : Euc d) 1, η x ^ 2) / (2*Real.pi)^d

theorem phase (D : Set (Euc d)) (η : Euc d → ℝ) :
    principal D η = Stretch.c d * (∫ x in D, η x ^ 2) := by
  simp only [principal,setIntegral_const,smul_eq_mul,Measure.addHaar_real_closedBall volume _
    zero_le_one,one_pow,one_mul,integral_const_mul]
  change (unitBallVol d * _) / _ = _
  unfold Stretch.c
  ring

/-- A fixed-ball, one-term local Weyl estimate in radius units.
The open input is only for a single fixed pair of concentric balls.
The Laplacian is Euclidean and the boundary condition is Dirichlet.
The semiclassical frequency is the reciprocal of h. -/
def SingleChart (d : ℕ) : Prop :=
  ∀ (a : Euc d) (r m : ℝ), 0 < r → 0 < m →
    ∀ (D : ℕ → Set (Euc d)) (q : ℕ → ℝ)
      (S : ∀ j, Patch.Spectrum (D j) (q j)) (f η : ℕ → Euc d → ℝ),
    (∀ j, Stretch.Smooth (D j)) → (∀ j, 0 < q j) → Tendsto q atTop atTop →
    (∀ j, ContDiff ℝ ∞ (f j)) →
    (∀ j, ∀ x ∈ ball a (6*r), x ∈ D j ↔ 0 < f j x) →
    (∀ᶠ j in atTop, Oriented (D j) (f j) a r m) →
    Controlled f (ball a (6*r)) →
    (∀ j, ContDiff ℝ ∞ (η j)) → (∀ j x, η j x ^ 2 ≤ 1) →
    (∀ j, tsupport (η j) ⊆ ball a (r/10)) → Controlled η univ →
    ∃ C : ℝ, ∀ᶠ j in atTop,
      |(∫ z in D j, η j z ^ 2 * (S j).ρ z) - q j^d * principal (D j) (η j)| ≤
        C * q j^(d-1)

namespace Problem
variable {p : ℕ → Problem d σ}
  (T : ∀ j, Patch.Spectrum (p j).domainInUnits (p j).freq)

theorem normalized_deficit (law : SingleChart d) (hs : 0 < σ) (hl : 20*σ ≤ 1)
    (hD : ∀ j, Stretch.Smooth (p j).domainInUnits) (hu : Uniform p) (hq : Tendsto (fun j => (p j).freq) atTop atTop) :
    ∃ C : ℝ, ∀ᶠ j in atTop,
      |deficit (T j) (p j).cutoff| ≤ C * (p j).freq^(d-1) := by
  obtain ⟨r,hr,hsize,hdir⟩ := common hs hl hu
  obtain ⟨N⟩ := Patch.select (r := fun _ => r/50) (isCompact_closedBall (0 : Euc d) 5)
    (fun _ _ => by positivity)
  let η := fun i j z => N.ψ i z * (p j).cutoff z
  have bound (i : Fin N.n) : ∃ C : ℝ, ∀ᶠ j in atTop,
      |deficit (T j) (η i j)| ≤ C * (p j).freq^(d-1) := by
    have ha : ‖N.c i‖ ≤ 5 := by simpa only [mem_closedBall,dist_zero_right] using N.mem i
    have sub : ball (N.c i) (6*r) ⊆ closedBall (0 : Euc d) 6 := by
      intro z hz
      rw [mem_closedBall,dist_zero_right]
      linarith [norm_sub_norm_le z (N.c i),dist_eq_norm z (N.c i),mem_ball.mp hz]
    have hc : Controlled (fun j => (p j).defining) (ball (N.c i) (6*r)) := by
      intro n
      obtain ⟨C,hC⟩ := control_defining hs hl hu n
      exact ⟨C,hC.mono fun j hj x hx => hj x (sub hx)⟩
    have hb (j) (z) : η i j z ^ 2 ≤ 1 := by
      unfold η
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (N.bound i z)).trans ((p j).bound _)
    have h := law _ r _ hr (by positivity : 0 < σ/8) _ _ T (fun j => (p j).defining) (η i) hD
      (fun j => mul_pos (p j).positive ((p j).length_pos hs)) hq
      (fun j => (p j).smooth_defining) (fun j z _ => (p j).in_domain z)
      (hdir.mono fun j hj => hj _ ha) hc
      (fun j => (N.smooth i).mul (p j).cutoff_smooth) hb
      (fun _ => tsupport_mul_subset_left.trans ((N.support i).trans (Metric.ball_subset_ball
        (by change 5*(r/50) ≤ r/10;linarith))))
      (control_cutoff hs hu (N.smooth i))
    obtain ⟨C,hC⟩ := h
    refine ⟨C,hC.mono fun j hj => ?_⟩
    rwa [phase,← mul_assoc,mul_comm ((p j).freq^d)] at hj
  choose C hC using bound
  refine ⟨∑ i, C i,?_⟩
  filter_upwards [eventually_all.mpr hC] with j hj
  have hb (x) : (p j).cutoff x ^ 2 ≤ 1 := (p j).bound _
  rw [reassemble N _ (p j).cutoff_smooth.continuous hb ((p j).cutoff_support hs),Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hj i)

end Problem
end Stacks.Short
