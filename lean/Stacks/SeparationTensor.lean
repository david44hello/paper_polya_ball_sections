-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.SeparationParseval

@[expose] public section

open Drum Drum.Projection Drum.UpperTrial MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section
namespace Stacks.Separation

variable {U A B : Domain}

namespace Chart

variable (c : Chart U A B)

/-- Products of tests approximate products of form vectors. -/
def testTensor (u : testFunctions A.carrier) (v : testFunctions B.carrier) :
    testFunctions U.carrier := ⟨_, c.tensor_test u v⟩

variable (u u' : testFunctions A.carrier) (v v' : testFunctions B.carrier)

theorem tensor_mass (f : Euc A.dim → ℝ) (g : Euc B.dim → ℝ) :
    mass (c.tensor f g) = mass f * mass g := by
  simpa only [mass, l2Inner, sq] using c.tensor_inner f f g g

theorem tensor_part :
    (∫ z, c.part (c.testTensor u v) z) = mass u.val * energy v.val := by
  rw [← (c.part_slices _).2, mass, ← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he : c.slice (c.testTensor u v).val x = u.val x • v.val := by
    funext y
    simp only [testTensor, slice, tensor, c.split.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only
  rw [he, energy_mul v.property]

theorem tensor_energy :
    energy (c.testTensor u v).val = mass v.val * energy u.val + mass u.val * energy v.val := by
  have he : c.testTensor u v = c.flip.testTensor v u :=
    Subtype.ext (c.tensor_flip _ _).symm
  rw [c.energy_split, c.tensor_part]
  rw [he, c.flip.tensor_part]

def lifted (u : testFunctions A.carrier) (v : testFunctions B.carrier) :=
  liftCore U.carrier (c.testTensor u v)

theorem lifted_norm :
    ‖c.lifted u v‖ ^ 2 = ‖liftCore A.carrier u‖ ^ 2 * mass v.val +
      mass u.val * ‖liftCore B.carrier v‖ ^ 2 - mass u.val * mass v.val := by
  rw [lifted, liftNorm, c.tensor_energy, liftNorm, liftNorm]
  change mass (c.tensor u.val v.val) + _ = _
  rw [c.tensor_mass]
  ring

theorem lifted_bound :
    ‖c.lifted u v‖ ≤ ‖liftCore A.carrier u‖ * ‖liftCore B.carrier v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [c.lifted_norm, mul_pow, liftNorm, liftNorm]
  linarith only [mul_nonneg (energy_nonneg u.val) (energy_nonneg v.val)]

theorem lifted_dist :
    dist (c.lifted u v) (c.lifted u' v') ≤
      dist (liftCore A.carrier u) (liftCore A.carrier u') * ‖liftCore B.carrier v‖ +
      ‖liftCore A.carrier u'‖ * dist (liftCore B.carrier v) (liftCore B.carrier v') := by
  apply (dist_triangle _ (c.lifted u' v) _).trans
  have h₁ : c.testTensor u v - c.testTensor u' v = c.testTensor (u - u') v := by
    apply Subtype.ext
    funext z
    exact (sub_mul _ _ _).symm
  have h₂ : c.testTensor u' v - c.testTensor u' v' = c.testTensor u' (v - v') := by
    apply Subtype.ext
    funext z
    exact (mul_sub _ _ _).symm
  simp only [dist_eq_norm, lifted, ← map_sub, h₁, h₂]
  exact add_le_add (c.lifted_bound _ _) (c.lifted_bound _ _)

theorem lifted_cauchy {s : ℕ → testFunctions A.carrier} {t : ℕ → testFunctions B.carrier}
    {x : H A.dim} {y : H B.dim}
    (hx : Tendsto (fun n => liftCore A.carrier (s n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => liftCore B.carrier (t n)) atTop (𝓝 y)) :
    CauchySeq (fun n => c.lifted (s n) (t n)) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have hx₁ := hx.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have hx₂ := hx.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have hy₁ := hy.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have hy₂ := hy.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have h := ((hx₁.dist hx₂).mul hy₁.norm).add (hx₂.norm.mul (hy₁.dist hy₂))
  rw [dist_self, dist_self, zero_mul, mul_zero, add_zero] at h
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => c.lifted_dist _ _ _ _) h

end Chart

end Stacks.Separation
end
