-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.SeparationSlices

@[expose] public section

open Drum Drum.Projection Drum.UpperTrial MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section
namespace Stacks.Separation

variable {U A B : Domain}

theorem mode_integrable {a : ℕ → H A.dim} {f : ℕ → Euc A.dim → ℝ}
    (ha : RealModes A.carrier a f) (i : ℕ) : Integrable (f i) := by
  have hs : Function.support (f i) ⊆ A.carrier := by
    intro x hx
    by_contra h
    exact hx (ha.off _ x h)
  have : IsFiniteMeasure (volume.restrict A.carrier) := by
    exact ⟨by simpa using A.good.2.2⟩
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (((ha.rep i).lp.restrict _).integrable (by norm_num))

namespace Chart

variable (c : Chart U A B) (w : testFunctions U.carrier)

/-- Contraction of a smooth test against a zero-extended factor mode. -/
def contract (g : Euc B.dim → ℝ) (x : Euc A.dim) :=
  l2Inner g (c.slice w.val x)

/-- Absorb the weight in the measure, so only the smooth test is differentiated. -/
theorem contract_nonneg_smooth {g : Euc B.dim → ℝ} (hg : Integrable g)
    (hn : ∀ y, 0 ≤ g y) : ContDiff ℝ ∞ (c.contract w g) := by
  let μ := (volume : Measure (Euc B.dim)).withDensity (fun y => ENNReal.ofReal (g y))
  have hm : μ (c.shadow w) ≠ ⊤ := by
    unfold μ
    rw [withDensity_apply _ (c.shadow_compact w).measurableSet]
    exact hg.integrableOn.setLIntegral_lt_top.ne
  have he : c.contract w g = fun x => ∫ y in c.shadow w, c.slice w.val x y ∂μ := by
    funext x
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => c.slice_zero w x hy)]
    unfold μ
    rw [integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [contract, l2Inner, ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  rw [he]
  exact ContDiff.parametric_integral (f := c.slice w.val) (n := ⊤)
    (c.shadow_compact w) (Subset.refl _) hm (w.property.1.comp c.split.symm.contDiff)

/-- Signed modes are handled by their positive and negative parts. The projection
of the test support controls the support of both contractions. -/
theorem contract_test {g : Euc B.dim → ℝ} (hg : Integrable g) :
    c.contract w g ∈ testFunctions A.carrier := by
  let p := fun y => max (g y) 0
  let n := fun y => max (-g y) 0
  have h : tsupport (c.contract w g) ⊆ c.flip.shadow w := by
    apply closure_minimal _ (c.flip.shadow_compact w).isClosed
    intro x hx
    by_contra hn
    apply hx
    have hs : c.slice w.val x = 0 := funext fun y => c.flip.slice_zero w y hn
    simp [contract, hs, l2Inner]
  refine ⟨?_, (c.flip.shadow_compact w).of_isClosed_subset (isClosed_tsupport _) h,
    h.trans (c.flip.shadow_subset w)⟩
  have he : c.contract w g = c.contract w p - c.contract w n := by
    funext x
    have hh := c.slice_test w x
    have hl : MemLp (c.slice w.val x) ⊤ volume :=
      hh.1.continuous.memLp_of_hasCompactSupport hh.2.1
    simp only [contract, l2Inner, Pi.sub_apply]
    refine Eq.trans ?_
      (integral_sub (hg.pos_part.mul_of_top_left hl) (hg.neg_part.mul_of_top_left hl))
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change g y * c.slice w.val x y = p y * c.slice w.val x y - n y * c.slice w.val x y
    rw [← sub_mul]
    congr 1
    unfold p n
    grind
  rw [he]
  exact (c.contract_nonneg_smooth w hg.pos_part (fun _ => le_max_right _ _)).sub
    (c.contract_nonneg_smooth w hg.neg_part (fun _ => le_max_right _ _))

theorem tensor_inner (f f' : Euc A.dim → ℝ) (g g' : Euc B.dim → ℝ) :
    l2Inner (c.tensor f g) (c.tensor f' g') = l2Inner f f' * l2Inner g g' := by
  unfold l2Inner
  rw [← integral_prod_mul (fun x => f x * f' x) (fun y => g y * g' y)]
  exact (integral_congr_ae (Eventually.of_forall fun z =>
    mul_mul_mul_comm (f (c.split z).1) (g (c.split z).2) (f' (c.split z).1)
      (g' (c.split z).2))).trans
    (c.vol.integral_comp c.split.toHomeomorph.measurableEmbedding
      (fun p => (f p.1 * f' p.1) * (g p.2 * g' p.2)))

theorem tensor_inner_test {f : Euc A.dim → ℝ} {g : Euc B.dim → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    l2Inner (c.tensor f g) w.val = l2Inner f (c.contract w g) := by
  let F := fun p : Euc A.dim × Euc B.dim => (f p.1 * g p.2) * w.val (c.split.symm p)
  have hi : Integrable F (volume.prod volume) :=
    (hf.mul_prod hg).mul_of_top_left
      ((w.property.1.continuous.memLp_of_hasCompactSupport w.property.2.1
        (p := ∞)).comp_measurePreserving c.unsplit)
  have he : l2Inner (c.tensor f g) w.val = ∫ p, F p ∂(volume.prod volume) := by
    refine Eq.trans ?_ (c.vol.integral_comp c.split.toHomeomorph.measurableEmbedding F)
    simp only [l2Inner, F, tensor, c.split.symm_apply_apply]
  rw [he, integral_prod _ hi]
  simp only [l2Inner, contract, F, slice, mul_assoc, integral_const_mul]

end Chart

end Stacks.Separation
end
