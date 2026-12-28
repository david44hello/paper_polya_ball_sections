-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchFaces

@[expose] public section

noncomputable section
namespace Stacks.Stretch

open Drum MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal
open Classical

variable {m p d : ℕ} {U : Domain m} {k : ℝ}

def plane (U : Domain m) (ξ : Euc m) (x : U) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ ξ x.val : ℂ))

def kinetic {m : ℕ} (ξ : Euc m) := ‖ξ‖ ^ 2

def cap (U : Domain m) := vol U / (2 * Real.pi) ^ m

/-- Spectral and Fourier inputs to the plane-wave argument, before Jensen.
The probability measure and density are needed only for the finite list.
The span condition records the equality case of Bessel's inequality. -/
structure Waves (U : Domain m) (S : Finset ℕ) (g : ℝ → ℝ) where
  μ : ℕ → Measure (Euc m)
  ρ : ℕ → Euc m → ℝ
  prob : ∀ i ∈ S, IsProbabilityMeasure (μ i)
  moment : ∀ i ∈ S, Integrable kinetic (μ i) ∧
    (∫ ξ, kinetic ξ ∂μ i) = dirichletEig0 U i
  change : ∀ i ∈ S, Integrable (g ∘ kinetic) (μ i) ∧
    Integrable (fun ξ => ρ i ξ * g (kinetic ξ)) ∧
    (∫ ξ, g (kinetic ξ) ∂μ i) = ∫ ξ, ρ i ξ * g (kinetic ξ)
  bessel : ∀ ξ, (∑ i ∈ S, ρ i ξ) ≤ cap U
  span : ∃ L : Finset (U → ℂ), ∀ ξ, (∑ i ∈ S, ρ i ξ) = cap U →
    plane U ξ ∈ Submodule.span ℂ (L : Set (U → ℂ))
  independent : LinearIndependent ℂ (plane U)

def FourierInput (m : ℕ) : Prop :=
  ∀ (U : Domain m), IsBoundedPosOpen U → ∀ (S : Finset ℕ) (g : ℝ → ℝ),
    ContinuousOn g (Ici 0) → (∃ z : ℝ, ∀ t ≥ z, g t = 0) → Nonempty (Waves U S g)

variable {S : Finset ℕ} {g : ℝ → ℝ}

theorem Waves.finite_saturation (w : Waves U S g) :
    {ξ | (∑ i ∈ S, w.ρ i ξ) = cap U}.Finite := by
  let A := {ξ | (∑ i ∈ S, w.ρ i ξ) = cap U}
  obtain ⟨L, hl⟩ := w.span
  have h := w.independent.comp (fun ξ : A => ξ.val) Subtype.val_injective
  apply h.finite_of_le_span_finite (w := (L : Set (U → ℂ)))
  rintro _ ⟨ξ, rfl⟩
  exact hl ξ.val ξ.property

theorem Waves.strict (w : Waves U S g) (hm : 0 < m)
    (hc : ConvexOn ℝ (Ici 0) g) (ht : ContinuousOn g (Ici 0))
    (hn : ∀ t ≥ 0, 0 ≤ g t) (hp : ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ico 0 r, 0 < g t)
    (hi : Integrable (fun ξ : Euc m => g (kinetic ξ))) :
    (∑ i ∈ S, g (dirichletEig0 U i)) < cap U * ∫ ξ : Euc m, g (kinetic ξ) := by
  let f := fun ξ => ∑ i ∈ S, w.ρ i ξ * g (kinetic ξ)
  let H := fun ξ : Euc m => cap U * g (kinetic ξ)
  have hf : Integrable f := integrable_finsetSum _ fun i h => (w.change i h).2.1
  have hH : Integrable H := hi.const_mul _
  have hle : f ≤ᵐ[volume] H := by
    apply Eventually.of_forall
    intro ξ
    unfold f H
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (w.bessel ξ) (hn _ (sq_nonneg _))
  have hj : (∑ i ∈ S, g (dirichletEig0 U i)) ≤ ∫ ξ, f ξ := by
    unfold f
    rw [integral_finsetSum _ (fun i h => (w.change i h).2.1)]
    refine Finset.sum_le_sum fun i h => ?_
    let _ := w.prob i h
    rw [← (w.change i h).2.2, ← (w.moment i h).2]
    exact hc.map_integral_le ht isClosed_Ici
      (Eventually.of_forall fun _ => sq_nonneg _) (w.moment i h).1 (w.change i h).1
  rw [← integral_const_mul]
  refine hj.trans_lt (lt_of_le_of_ne (integral_mono_ae hf hH hle) ?_)
  intro he
  obtain ⟨r, hr, hpos⟩ := hp
  have hb := (integral_eq_iff_of_ae_le hf hH hle).mp he
  let _ : NeZero m := ⟨hm.ne'⟩
  have hsat := w.finite_saturation.measure_zero volume
  have hne : ∀ᵐ ξ, (∑ i ∈ S, w.ρ i ξ) ≠ cap U := by
    rw [ae_iff]
    simpa using hsat
  apply (Metric.measure_ball_pos volume (0 : Euc m) (Real.sqrt_pos.mpr hr)).ne'
  apply measure_mono_null _ (ae_iff.mp (hb.and hne))
  intro ξ hξ
  rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)] at hξ
  rintro ⟨hh, hh'⟩
  unfold f H at hh
  rw [← Finset.sum_mul] at hh
  exact hh' (mul_right_cancel₀ (hpos (kinetic ξ) ⟨sq_nonneg _, hξ⟩).ne' hh)

def powerWeight (k : ℝ) (p : ℕ) (t : ℝ) := (max (k^2 - t) 0) ^ ((p : ℝ)/2)

theorem convex_powerWeight (k : ℝ) (hp : 2 ≤ p) :
    ConvexOn ℝ (Ici 0) (powerWeight k p) := by
  have h : ConvexOn ℝ (Ici (0 : ℝ)) (fun t => max (k^2-t) 0) :=
    ((convexOn_const (k^2) (convex_Ici _)).sub (concaveOn_id (convex_Ici _))).sup
      (convexOn_const 0 (convex_Ici _))
  have he : (1 : ℝ) ≤ (p : ℝ)/2 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  refine ⟨h.1, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (Real.rpow_le_rpow (le_max_right _ _) (h.2 hx hy ha hb hab) (by positivity)).trans
    ((convexOn_rpow he).2 (le_max_right _ _) (le_max_right _ _) ha hb hab)

/-- Frequency-ball slicing and integrability, without any spectral estimate. -/
def PowerIntegral (m p : ℕ) : Prop :=
  ∀ k : ℝ, 0 < k →
    Integrable (fun ξ : Euc m => powerWeight k p (kinetic ξ)) ∧
    c p * (∫ ξ : Euc m, powerWeight k p (kinetic ξ)) =
      (2 * Real.pi) ^ m * (c (m+p) * k ^ (m+p))

theorem strict_many (hm : 0 < m) (hp : 2 ≤ p) (hu : IsBoundedPosOpen U) (hk : 0 < k)
    (dis : Discrete m) (fw : FourierInput m) (hpi : PowerIntegral m p) :
    sectionSum p U k < phase (m+p) U k := by
  let S := (dis U hu (k^2)).toFinset
  have ht : ContinuousOn (powerWeight k p) (Ici 0) :=
    ((continuous_const.sub continuous_id |>.max continuous_const).rpow_const
      (fun _ => Or.inr (by positivity))).continuousOn
  have hz : ∀ t ≥ k^2, powerWeight k p t = 0 := by
    intro t h
    rw [powerWeight, max_eq_right (sub_nonpos.mpr h), Real.zero_rpow]
    have hp' : 0 < p := by omega
    positivity
  obtain ⟨w⟩ := fw U hu S _ ht ⟨_, hz⟩
  obtain ⟨hi, he⟩ := hpi k hk
  have hlt := w.strict hm (convex_powerWeight k hp) ht
    (fun _ _ => Real.rpow_nonneg (le_max_right _ _) _)
    ⟨k^2, by positivity, fun _ h => Real.rpow_pos_of_pos (lt_max_of_lt_left (sub_pos.mpr h.2)) _⟩ hi
  have hne := (nonempty_of_measure_ne_zero hu.2.2.ne').ne_empty
  rw [sectionSum, rieszMean, ite_eq_right hne, tsum_eq_sum (s := S)]
  · refine (mul_lt_mul_of_pos_left hlt (c_pos p)).trans_eq ?_
    rw [mul_left_comm, he, cap, phase]
    have := Real.pi_pos
    field_simp
  · intro i hi'
    apply hz
    exact le_of_not_gt fun h => hi' (Finite.mem_toFinset _ |>.mpr h.le)

end Stacks.Stretch
end
