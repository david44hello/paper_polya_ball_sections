-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.TensorCoords

@[expose] public section

open Drum MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section
namespace Stacks.Tensor

namespace Split

variable {U A B : Domain} (c : Split U A B) {u : Euc U.dim → ℝ}

/-- Projection of the topological support onto the first block. -/
def projection (u : Euc U.dim → ℝ) : Set (Euc A.dim) :=
  (fun z => (c.coords z).1) '' tsupport u

theorem compact_projection (hu : u ∈ testFunctions U.carrier) :
    IsCompact (c.projection u) :=
  IsCompact.image hu.2.1 c.coords.continuous.fst

/-- Average in the second block. -/
def marginal (u : Euc U.dim → ℝ) (x : Euc A.dim) : ℝ :=
  ∫ y, u (c.coords.symm (x, y)) ∂prob B

theorem projection_mem {x : Euc A.dim} {y : Euc B.dim}
    (h : c.coords.symm (x, y) ∈ tsupport u) : x ∈ c.projection u :=
  ⟨_, h, by simp⟩

theorem marginal_support (hu : u ∈ testFunctions U.carrier) :
    tsupport (c.marginal u) ⊆ c.projection u := by
  apply closure_minimal _ (c.compact_projection hu).isClosed
  intro x hx
  by_contra h
  have hz (y : Euc B.dim) : u (c.coords.symm (x, y)) = 0 := by
    by_contra hy
    exact h (c.projection_mem (subset_tsupport _ hy))
  exact hx (by simp [marginal, hz])

/-- All slices can be integrated over the same compact set, also after
taking partial derivatives of the trial. -/
theorem marginal_restrict {v : Euc U.dim → ℝ} (h : tsupport v ⊆ tsupport u) :
    c.marginal v = fun x => ∫ y in c.flip.projection u,
      v (c.coords.symm (x, y)) ∂prob B := by
  funext x
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  by_contra hne
  apply hy
  exact ⟨_, h (subset_tsupport v hne), by simp [flip_coords]⟩

theorem marginal_test (hu : u ∈ testFunctions U.carrier) :
    c.marginal u ∈ testFunctions A.carrier := by
  have ht := c.marginal_support hu
  refine ⟨?_, (c.compact_projection hu).of_isClosed_subset (isClosed_tsupport _) ht, ?_⟩
  · rw [c.marginal_restrict (Subset.rfl : tsupport u ⊆ tsupport u)]
    exact ContDiff.parametric_integral
      (f := fun x y => u (c.coords.symm (x, y)))
      (c.flip.compact_projection hu) Subset.rfl (measure_ne_top _ _)
      (hu.1.comp c.coords.symm.contDiff)
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := ht hx
    exact ((c.mem_iff z).mp (hu.2.2 hz)).1

set_option synthInstance.maxHeartbeats 80000 in
theorem pd_slice (hu : u ∈ testFunctions U.carrier)
    (i : Fin A.dim) (x : Euc A.dim) (y : Euc B.dim) :
    pd i (fun a => u (c.coords.symm (a, y))) x =
      pd (c.left i) u (c.coords.symm (x, y)) := by
  have h := (hu.1.differentiable (by simp) (c.coords.symm (x, y))).hasFDerivAt.comp x
    (c.coords.symm.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y))
  have h' := h.fderiv
  change fderiv ℝ (fun a => u (c.coords.symm (a, y))) x = _ at h'
  rw [pd, h', ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]
  change fderiv ℝ u _ (c.coords.symm (EuclideanSpace.single i (1 : ℝ), 0)) = _
  rw [← c.coords_single, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The compact projection allows differentiation under the integral even
when the factor itself is unbounded. -/
theorem pd_marginal (hu : u ∈ testFunctions U.carrier) (i : Fin A.dim) :
    pd i (c.marginal u) = c.marginal (pd (c.left i) u) := by
  let f := fun (a : Euc A.dim) (b : Euc B.dim) => u (c.coords.symm (a, b))
  let K := c.flip.projection u
  have hk : IsCompact K := c.flip.compact_projection hu
  have hf : ContDiffOn ℝ 1 (Function.uncurry f) (univ ×ˢ K) :=
    ((hu.1.comp c.coords.symm.contDiff).of_le (by simp)).contDiffOn
  funext x
  have hx := hasFDerivAt_integral_of_contDiffOn (μ := prob B) (x₀ := x)
    (f := f) Filter.univ_mem hk (measure_ne_top _ K) Subset.rfl hf
  have hi : IntegrableOn (fun b => fderiv ℝ (fun a => f a b) x) K (prob B) := by
    apply ContinuousOn.integrableOn_compact hk
    have hf' : ContDiffOn ℝ (0 + 1) (Function.uncurry f) (univ ×ˢ K) := by simpa using hf
    exact (hf'.fderiv_left isOpen_univ).continuousOn.comp
      (show ContinuousOn (fun b => (x, b)) K from
        (continuous_const.prodMk continuous_id).continuousOn)
      (fun b hb => ⟨mem_univ _, hb⟩)
  have ht : tsupport (pd (c.left i) u) ⊆ tsupport u := tsupport_fderiv_apply_subset ℝ _
  rw [c.marginal_restrict (Subset.rfl : tsupport u ⊆ tsupport u), c.marginal_restrict ht]
  change fderiv ℝ (fun a => ∫ b in K, f a b ∂prob B) x (EuclideanSpace.single i 1) = _
  rw [hx.fderiv, ContinuousLinearMap.integral_apply hi]
  exact integral_congr_ae (ae_of_all _ fun y => c.pd_slice hu i x y)

end Split

end Stacks.Tensor
end
