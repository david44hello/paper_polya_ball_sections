-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.SeparationModes

@[expose] public section

open Drum Drum.Projection Drum.UpperTrial MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section
namespace Stacks.Separation

/-- Data verified on the smooth core. Norms refer to the shifted form,
and `low` removes the Fourier weight to recover the mass inner product. -/
structure CoreExpansion {ι : Type} (U : Domain) (r : ι → ℝ) (z : ι → H U.dim) : Prop where
  mem : ∀ i, z i ∈ form U.carrier
  orth : Orthonormal ℝ (fun i => low (z i))
  norm_sq : ∀ i, ‖z i‖ ^ 2 = 1 + r i
  mass_sum : ∀ w : testFunctions U.carrier,
    HasSum (fun i => ⟪low (z i), low (liftCore U.carrier w)⟫ ^ 2)
      (‖low (liftCore U.carrier w)‖ ^ 2)
  form_sum : ∀ w : testFunctions U.carrier,
    HasSum (fun i => (1 + r i) * ⟪low (z i), low (liftCore U.carrier w)⟫ ^ 2)
      (‖liftCore U.carrier w‖ ^ 2)

variable {U A B : Domain}
variable {a : ℕ → H A.dim} {b : ℕ → H B.dim}
variable {f : ℕ → Euc A.dim → ℝ} {g : ℕ → Euc B.dim → ℝ}

theorem Chart.product_expansion (c : Chart U A B) (ha : RealModes A.carrier a f)
    (hb : RealModes B.carrier b g) :
    ∃ z : ℕ × ℕ → H U.dim, (∀ p, Represents U.carrier (z p) (c.modes f g p)) ∧
      CoreExpansion U (level A B) z ∧ ∀ p, z p ∈ c.smoothTensors.topologicalClosure := by
  choose z hz hn hm using c.mode_rep ha hb
  refine ⟨z, hz, ⟨fun p => (hz p).mem, ?_, hn, ?_, ?_⟩, hm⟩
  · rw [orthonormal_iff_ite]
    intro p q
    change ⟪low (z p), low (z q)⟫ = _
    rw [← (hz p).inner (hz q), Chart.modes, Chart.modes, c.tensor_inner,
      ha.orth_real, hb.orth_real]
    by_cases h : p = q
    · simp [h]
    · rw [ite_eq_right h]
      by_cases h₁ : p.1 = q.1
      · rw [ite_eq_right (show p.2 ≠ q.2 from fun h₂ => h (Prod.ext h₁ h₂)), zero_mul]
      · rw [ite_eq_right h₁, mul_zero]
  · intro w
    rw [liftMass]
    exact (c.mass_series ha hb w).congr_fun fun p => by
      rw [← (hz p).inner (Represents.core w)]
  · intro w
    rw [liftNorm]
    exact ((c.mass_series ha hb w).add (c.energy_series ha hb w)).congr_fun fun p => by
      rw [← (hz p).inner (Represents.core w), add_mul, one_mul]

namespace CoreExpansion

variable {ι : Type} {r : ι → ℝ} {z : ι → H U.dim} (h : CoreExpansion U r z)
include h

theorem unit (i : ι) : ‖low (z i)‖ = 1 := h.orth.norm_eq_one i

theorem pos (i : ι) : 0 < ‖z i‖ := by
  have hl := lowLE (z i)
  rw [h.unit] at hl
  exact zero_lt_one.trans_le hl

theorem bound (i : ι) {y : H U.dim} (hy : y ∈ form U.carrier) :
    (1 + r i) * ⟪low (z i), low y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
  classical
  obtain ⟨w, hw⟩ := formSeq hy
  have hl : Tendsto (fun n => low (liftCore U.carrier (w n))) atTop (𝓝 (low y)) :=
    (lowCont.tendsto _).comp hw
  refine le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x := low (z i))).inner hl).pow 2 |>.const_mul (1 + r i))
    (hw.norm.pow 2) (Eventually.of_forall fun n => ?_)
  have he := sum_le_hasSum ({i} : Finset ι)
    (fun k _ => mul_nonneg (show 0 ≤ 1 + r k by rw [← h.norm_sq]; exact sq_nonneg _)
      (sq_nonneg _)) (h.form_sum (w n))
  rwa [Finset.sum_singleton] at he

/-- The single-coordinate form bound is sharp on the corresponding product.
Its first variation gives the weak eigenvalue equation for every form test. -/
theorem eigen (i : ι) (y : H U.dim) (hy : y ∈ form U.carrier) :
    ⟪z i, y⟫ = (1 + r i) * ⟪low (z i), low y⟫ := by
  let u := ⟪low (z i), low y⟫
  let a := ‖y‖ ^ 2 - (1 + r i) * u ^ 2
  let b := 2 * (⟪z i, y⟫ - (1 + r i) * u)
  have hq (t : ℝ) : 0 ≤ a * (t * t) + b * t + 0 := by
    have he := h.bound i ((form U.carrier).add_mem (h.mem i) ((form U.carrier).smul_mem t hy))
    rw [low_add_scale, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      h.unit, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, h.norm_sq] at he
    unfold a b u
    linarith only [he]
  have hd := discrim_le_zero hq
  simp only [discrim, mul_zero, sub_zero] at hd
  have hz : b = 0 := sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))
  unfold b u at hz
  linarith only [hz]

/-- Bessel applied to the approximation error leaves no missing directions. -/
theorem total {y : H U.dim} (hy : y ∈ form U.carrier)
    (ho : ∀ i, ⟪z i, y⟫ = 0) : y = 0 := by
  have hz (i) : ⟪low (z i), low y⟫ = 0 := by
    have he := (h.eigen i y hy).symm.trans (ho i)
    rw [← h.norm_sq] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (h.pos i).ne')
  obtain ⟨w, hw⟩ := formSeq hy
  have hl : Tendsto (fun n => low (liftCore U.carrier (w n))) atTop (𝓝 (low y)) :=
    (lowCont.tendsto _).comp hw
  have hb : ‖low y‖ ^ 2 ≤ ‖low y - low y‖ ^ 2 := by
    refine le_of_tendsto_of_tendsto (hl.norm.pow 2) ((hl.sub tendsto_const_nhds).norm.pow 2)
      (Eventually.of_forall fun n => ?_)
    have he := h.orth.tsum_inner_products_le (low (liftCore U.carrier (w n)) - low y)
    simp only [inner_sub_right, hz, sub_zero, Real.norm_eq_abs, sq_abs,
      (h.mass_sum (w n)).tsum_eq] at he
    exact he
  rw [sub_self, norm_zero, zero_pow (by decide)] at hb
  exact low_injective_zero (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))))

/-- Normalizing for the shifted form gives a Hilbert basis of its domain. -/
theorem basis :
    ∃ D : HilbertBasis ι ℝ (form U.carrier),
      ∀ i, (D i).val = ‖z i‖⁻¹ • z i := by
  classical
  let v : ι → form U.carrier := fun i =>
    ⟨‖z i‖⁻¹ • z i, (form U.carrier).smul_mem _ (h.mem i)⟩
  have hc : CompleteSpace (form U.carrier) :=
    (LinearMap.range (liftCore U.carrier)).isClosed_topologicalClosure.completeSpace_coe
  have hor : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪‖z i‖⁻¹ • z i, ‖z j‖⁻¹ • z j⟫ = _
    split_ifs with hij
    · subst j
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (h.pos i)).le,
        inv_mul_cancel₀ (h.pos i).ne', one_pow]
    · have he : ⟪low (z i), low (z j)⟫ = 0 := h.orth.inner_eq_zero hij
      rw [real_inner_smul_left, real_inner_smul_right, h.eigen i _ (h.mem j), he]
      simp
  have hd : ⊤ ≤ (Submodule.span ℝ (range v)).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    intro x _
    rw [Submodule.mem_orthogonal]
    intro y hy
    have h0 : y.val = 0 := by
      apply h.total y.property
      intro i
      have he := (Submodule.mem_orthogonal _ _).mp hy _ (Submodule.subset_span (mem_range_self i))
      change ⟪‖z i‖⁻¹ • z i, y.val⟫ = 0 at he
      rw [real_inner_smul_left] at he
      exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (h.pos i).ne')
    rw [show y = 0 from Subtype.ext h0, inner_zero_left]
  exact ⟨HilbertBasis.mk hor hd, fun i => by rw [HilbertBasis.coe_mk]⟩

theorem sum_form {y : H U.dim} (hy : y ∈ form U.carrier) :
    HasSum (fun i => ⟪low (z i), low y⟫ • z i) y := by
  obtain ⟨D, hD⟩ := h.basis
  have hs := (form U.carrier).subtypeL.hasSum (D.hasSum_repr ⟨y, hy⟩)
  apply hs.congr_fun
  intro i
  rw [D.repr_apply_apply]
  change _ = ⟪(D i).val, y⟫ • (D i).val
  rw [hD, smul_smul, real_inner_smul_left, h.eigen i _ hy, ← h.norm_sq]
  congr 1
  have hp := (h.pos i).ne'
  field_simp

theorem parseval {y : H U.dim} (hy : y ∈ form U.carrier) :
    HasSum (fun i => ⟪low (z i), low y⟫ ^ 2) (‖low y‖ ^ 2) ∧
    HasSum (fun i => r i * ⟪low (z i), low y⟫ ^ 2) (‖y‖ ^ 2 - ‖low y‖ ^ 2) := by
  have hs := h.sum_form hy
  have hm : HasSum (fun i => ⟪low (z i), low y⟫ ^ 2) (‖low y‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    apply ((innerSL ℝ (low y)).hasSum ((lowL U.dim).hasSum hs)).congr_fun
    intro i
    rw [map_smul, map_smul, innerSL_apply_apply, smul_eq_mul]
    change _ = _ * ⟪low y, low (z i)⟫
    rw [real_inner_comm (low (z i)), sq]
  refine ⟨hm, ?_⟩
  rw [← real_inner_self_eq_norm_sq]
  apply (((innerSL ℝ y).hasSum hs).sub hm).congr_fun
  intro i
  rw [map_smul, innerSL_apply_apply, smul_eq_mul, real_inner_comm (z i), h.eigen i _ hy]
  ring

end CoreExpansion

/-- The smooth compact tensors span a dense subspace of the product form
domain. This follows from the two slice expansions and the approximation
of the product modes by smooth tensors. -/
theorem Chart.smooth_tensor_density (c : Chart U A B) :
    c.smoothTensors.topologicalClosure = form U.carrier := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨u, v, rfl⟩
    exact LinearMap.mem_range_self _ (c.testTensor u v)
  obtain ⟨a, f, ha⟩ := makeRealModes A.hd A.good
  obtain ⟨b, g, hb⟩ := makeRealModes B.hd B.good
  obtain ⟨z, _, hz, hm⟩ := c.product_expansion ha hb
  intro y hy
  have hsum := hz.sum_form hy
  apply c.smoothTensors.isClosed_topologicalClosure.mem_of_tendsto hsum
  exact Eventually.of_forall fun s =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm i)

end Stacks.Separation
end
