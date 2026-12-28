-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.SeparationTensor

@[expose] public section

open Drum Drum.Projection Drum.UpperTrial MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section
namespace Stacks.Separation

variable {U A B : Domain}
variable {a : ℕ → H A.dim} {b : ℕ → H B.dim}
variable {f : ℕ → Euc A.dim → ℝ} {g : ℕ → Euc B.dim → ℝ}

theorem physical_converges {s : ℕ → testFunctions U.carrier}
    {φ : Euc U.dim → ℝ} (hφ : MemLp φ 2)
    (hm : Tendsto (fun n => mass (s n).val) atTop (𝓝 (mass φ)))
    (hi : Tendsto (fun n => l2Inner φ (s n).val) atTop (𝓝 (mass φ))) :
    Tendsto (fun n => physical (s n)) atTop (𝓝 (hφ.toLp φ)) := by
  let F := hφ.toLp φ
  have he (n) : ⟪F, physical (s n)⟫ = l2Inner φ (s n).val := by
    rw [L2.inner_def, l2Inner]
    apply integral_congr_ae
    filter_upwards [hφ.coeFn_toLp, physicalAE (s n)] with x hx h
    rw [Real.inner_apply, h]
    exact congrArg (fun r => r * (s n).val x) hx
  have hF : ‖F‖ ^ 2 = mass φ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, mass]
    apply integral_congr_ae
    filter_upwards [hφ.coeFn_toLp] with x hx
    rw [Real.inner_apply, sq]
    exact congrArg (fun r : ℝ => r * r) hx
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := ((hm.sub (hi.const_mul 2)).add (tendsto_const_nhds (x := mass φ))).sqrt
  rw [show mass φ - 2 * mass φ + mass φ = 0 by ring, Real.sqrt_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change Real.sqrt (mass (s n).val - 2 * l2Inner φ (s n).val + mass φ) =
    dist (physical (s n)) F
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (_ - _)), norm_sub_sq_real,
    physicalMass, liftMass, real_inner_comm F, he, hF]

theorem core_limits {D : Domain} {φ : Euc D.dim → ℝ} {z : H D.dim}
    (h : Represents D.carrier z φ) {s : ℕ → testFunctions D.carrier}
    (hs : Tendsto (fun n => liftCore D.carrier (s n)) atTop (𝓝 z)) :
    Tendsto (fun n => mass (s n).val) atTop (𝓝 (mass φ)) ∧
    Tendsto (fun n => l2Inner φ (s n).val) atTop (𝓝 (mass φ)) := by
  have ht : Tendsto (fun n => low (liftCore D.carrier (s n))) atTop (𝓝 (low z)) :=
    (lowCont.tendsto _).comp hs
  rw [h.mass_eq]
  refine ⟨(ht.norm.pow 2).congr' (Eventually.of_forall fun n => liftMass _), ?_⟩
  rw [← real_inner_self_eq_norm_sq]
  exact (tendsto_const_nhds.inner ht).congr'
    (Eventually.of_forall fun n => (h.inner (Represents.core _)).symm)

namespace Chart

variable (c : Chart U A B)

theorem mode_lp (ha : RealModes A.carrier a f) (hb : RealModes B.carrier b g)
    (p : ℕ × ℕ) : MemLp (c.modes f g p) 2 := by
  have hi : Integrable (c.modes f g p) :=
    c.vol.integrable_comp_of_integrable
      ((mode_integrable ha p.2).mul_prod (mode_integrable hb p.1))
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  change mass (c.tensor (f p.2) (g p.1)) ≠ 0
  rw [c.tensor_mass, (ha.rep p.2).mass_eq, (hb.rep p.1).mass_eq, ha.unit, hb.unit, one_mul]
  exact one_ne_zero

/-- Finite linear combinations of smooth compact tensors in form coordinates. -/
def smoothTensors : Submodule ℝ (H U.dim) :=
  Submodule.span ℝ {z | ∃ u v, c.lifted u v = z}

/-- A product of actual modes is a form vector on the product. Its norm
includes the mass term, as in the companion's Fourier representation. -/
theorem mode_rep (ha : RealModes A.carrier a f) (hb : RealModes B.carrier b g)
    (p : ℕ × ℕ) :
    ∃ z : H U.dim, Represents U.carrier z (c.modes f g p) ∧
      ‖z‖ ^ 2 = 1 + level A B p ∧ z ∈ c.smoothTensors.topologicalClosure := by
  obtain ⟨s, hs⟩ := formSeq (ha.mem p.2)
  obtain ⟨t, ht⟩ := formSeq (hb.mem p.1)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (c.lifted_cauchy hs ht)
  obtain ⟨ms, his⟩ := core_limits (ha.rep p.2) hs
  obtain ⟨mt, it⟩ := core_limits (hb.rep p.1) ht
  let w := fun n => c.testTensor (s n) (t n)
  have hm : Tendsto (fun n => mass (w n).val) atTop (𝓝 (mass (c.modes f g p))) := by
    rw [modes, c.tensor_mass]
    exact (ms.mul mt).congr' (Eventually.of_forall fun n => (c.tensor_mass _ _).symm)
  have hi : Tendsto (fun n => l2Inner (c.modes f g p) (w n).val)
      atTop (𝓝 (mass (c.modes f g p))) := by
    rw [modes, c.tensor_mass]
    exact (his.mul it).congr' (Eventually.of_forall fun n => (c.tensor_inner _ _ _ _).symm)
  have hl := c.mode_lp ha hb p
  have hcl : z ∈ c.smoothTensors.topologicalClosure := by
    apply mem_closure_of_tendsto hz
    exact Eventually.of_forall fun n => Submodule.subset_span ⟨s n, t n, rfl⟩
  refine ⟨z, ⟨w, _, hl.coeFn_toLp, hz, physical_converges hl hm hi⟩, ?_, hcl⟩
  have he := ((((hs.norm.pow 2).mul mt).add (ms.mul (ht.norm.pow 2))).sub (ms.mul mt))
  rw [(ha.rep p.2).mass_eq, (hb.rep p.1).mass_eq, ha.unit, hb.unit,
    normMode ha.toModes, normMode hb.toModes] at he
  have hn := tendsto_nhds_unique (hz.norm.pow 2)
    (he.congr' (Eventually.of_forall fun n => (c.lifted_norm (s n) (t n)).symm))
  rw [hn, level]
  ring

end Chart

end Stacks.Separation
end
