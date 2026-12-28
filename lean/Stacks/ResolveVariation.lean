-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PatchTrace
public import Drum.Analysis

@[expose] public noncomputable section

open Drum MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Stacks.Resolve

variable {d : ℕ} {U : Set (Euc d)}

open Drum.Projection Drum.UpperTrial

/-- The smooth-core minimization problem for one resolvent step. -/
def objective (t : ℝ) (f u : testFunctions U) : ℝ :=
  t * energy u.val + mass (u-f).val

def Near (t δ : ℝ) (f u : testFunctions U) : Prop :=
  ∀ w : testFunctions U, objective t f u ≤ objective t f w + δ^2

variable {t δ : ℝ} {f u : testFunctions U}

theorem exists_near (ht : 0 < t) (hδ : 0 < δ) (f : testFunctions U) :
    ∃ u : testFunctions U, Near t δ f u := by
  have hb : BddBelow (range (objective t f)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact add_nonneg (mul_nonneg ht.le (energy_nonneg _)) (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt (range_nonempty (objective t f))
    (lt_add_of_pos_right _ (sq_pos_of_pos hδ))
  exact ⟨u, fun w => hu.le.trans (add_le_add_left (csInf_le hb (mem_range_self w)) _)⟩

theorem Near.energy_bound (h : Near t δ f u) : t * energy u.val ≤ mass f.val + δ^2 := by
  have hz := h 0
  have he : energy (0 : testFunctions U).val = 0 := by simp [energy, gradSq, pd]
  have hm : mass (0 - f).val = mass f.val := by simp [mass]
  unfold objective at hz
  rw [he, hm, mul_zero, zero_add] at hz
  exact (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans hz

private def lifted (t : ℝ) (F X : H d) :=
  t * (‖X‖^2 - ‖low X‖^2) + ‖low X - low F‖^2

private theorem lifted_core (t : ℝ) (f u : testFunctions U) :
    lifted t (liftCore U f) (liftCore U u) = objective t f u := by
  have hl (x y : H d) : low (x - y) = low x - low y := (lowL d).map_sub _ _
  rw [lifted, ← hl, ← map_sub, liftMass, liftMass, liftNorm, objective]
  ring

/-- By density the same comparison is available against any form vector. -/
private theorem Near.compare (h : Near t δ f u) {z : H d} (hz : z ∈ form U) :
    lifted t (liftCore U f) (liftCore U u) ≤ lifted t (liftCore U f) z + δ^2 := by
  obtain ⟨v, hv⟩ := formSeq hz
  have hc : Continuous (fun x : H d => lifted t (liftCore U f) x + δ^2) := by
    unfold lifted
    have hl : Continuous (low (d := d)) := lowCont
    fun_prop
  refine ge_of_tendsto ((hc.tendsto z).comp hv) (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, lifted_core]
  exact h (v n)

/-- Variation by a scalar multiple of a normalized weak eigenvector. -/
private theorem mode_change (t s ev : ℝ) (F X b : H d)
    (hb : ‖low b‖^2 = 1) (hn : ‖b‖^2 = 1 + ev)
    (he : ⟪b, X⟫ = (1 + ev) * ⟪low b, low X⟫) :
    lifted t F (X + s • b) = lifted t F X +
      2 * s * ((1 + t * ev) * ⟪low b, low X⟫ - ⟪low b, low F⟫) +
      (1 + t * ev) * s^2 := by
  simp only [lifted, low_add_scale, norm_sub_sq_real, norm_add_sq_real,
    inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, hb, hn]
  rw [real_inner_comm b X, real_inner_comm (low b) (low X), he]
  ring

/-- Testing at both signs of δ suffices since the quadratic coefficient is at least one. -/
private theorem two_sided {a x y : ℝ} (ha : 1 ≤ a) (hδ : 0 < δ)
    (h : ∀ s : ℝ, 0 ≤ 2 * s * (a * x - y) + a * s^2 + δ^2) :
    |x - y / a| ≤ δ := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hs := mul_le_mul_of_nonneg_right ha (sq_nonneg δ)
  rw [abs_le]
  constructor
  · rw [le_sub_comm, div_le_iff₀ hp]
    apply le_of_mul_le_mul_left _ hδ
    linarith only [h δ, hs]
  · rw [sub_le_comm, le_div_iff₀ hp]
    apply le_of_mul_le_mul_left _ hδ
    linarith only [h (-δ), hs]

/-- The error bound is uniform over the whole real eigenbasis. -/
theorem Near.coefficient {k : ℝ} (S : Stacks.Patch.Spectrum U k) (ht : 0 < t)
    (hδ : 0 < δ) (h : Near t δ f u) (j : ℕ) :
    |l2Inner (S.φ j) u.val - l2Inner (S.φ j) f.val / (1+t*dirichletEig0 U j)| ≤ δ := by
  have he := (Drum.UpperTrial.spectral S.basis.toModes j).2
  have hn := he _ (S.basis.mem j)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, S.basis.unit, mul_one] at hn
  have hu := (Represents.core u).mem
  rw [(S.basis.rep j).inner (Represents.core u), (S.basis.rep j).inner (Represents.core f)]
  refine two_sided (le_add_of_nonneg_right
    (mul_nonneg ht.le (dirichletEig0_nonneg U j))) hδ fun s => ?_
  have hc := h.compare ((form U).add_mem hu ((form U).smul_mem s (S.basis.mem j)))
  rw [mode_change t s _ _ _ _ (S.basis.unit j) hn (he _ hu)] at hc
  linarith only [hc]

end Stacks.Resolve
