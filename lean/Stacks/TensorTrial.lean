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

variable {U A B : Domain} (c : Split U A B)
  {v : Euc A.dim → ℝ} {w : Euc B.dim → ℝ}

/-- Product trial transported to the original coordinate order. -/
def tensor (v : Euc A.dim → ℝ) (w : Euc B.dim → ℝ) (z : Euc U.dim) : ℝ :=
  v (c.coords z).1 * w (c.coords z).2

theorem tensor_flip : c.tensor v w = c.flip.tensor w v := by
  funext z
  simp only [tensor, flip_coords, Prod.fst_swap, Prod.snd_swap, mul_comm]

theorem tensor_test (hv : v ∈ testFunctions A.carrier) (hw : w ∈ testFunctions B.carrier) :
    c.tensor v w ∈ testFunctions U.carrier := by
  have hk : IsCompact (c.coords.symm '' (tsupport v ×ˢ tsupport w)) :=
    (IsCompact.prod hv.2.1 hw.2.1).image c.coords.symm.continuous
  have ht : tsupport (c.tensor v w) ⊆ c.coords.symm '' (tsupport v ×ˢ tsupport w) := by
    apply closure_minimal _ hk.isClosed
    intro z hz
    change v (c.coords z).1 * w (c.coords z).2 ≠ 0 at hz
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hz
    exact ⟨c.coords z, ⟨subset_tsupport v h1, subset_tsupport w h2⟩,
      c.coords.symm_apply_apply z⟩
  refine ⟨(hv.1.comp c.coords.contDiff.fst).mul (hw.1.comp c.coords.contDiff.snd),
    hk.of_isClosed_subset (isClosed_tsupport _) ht, ?_⟩
  intro z hz
  obtain ⟨p, hp, rfl⟩ := ht hz
  rw [c.mem_iff, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨hv.2.2 hp.1, hw.2.2 hp.2⟩

theorem integral_tensor (v : Euc A.dim → ℝ) (w : Euc B.dim → ℝ) :
    (∫ z, c.tensor v w z ∂prob U) = (∫ x, v x ∂prob A) * ∫ y, w y ∂prob B :=
  (c.integral_coords fun p => v p.1 * w p.2).trans (integral_prod_mul v w)

theorem square_tensor (v : Euc A.dim → ℝ) (w : Euc B.dim → ℝ) :
    square U (c.tensor v w) = square A v * square B w := by
  simpa only [square, tensor, mul_pow] using c.integral_tensor (fun x => v x ^ 2) (fun y => w y ^ 2)

theorem pd_tensor (hv : v ∈ testFunctions A.carrier) (hw : w ∈ testFunctions B.carrier)
    (i : Fin A.dim) :
    pd (c.left i) (c.tensor v w) = c.tensor (pd i v) w := by
  ext z
  have h1 := (hv.1.differentiable (by simp) (c.coords z).1).hasFDerivAt.comp z
    (c.coords.hasFDerivAt.fst)
  have h2 := (hw.1.differentiable (by simp) (c.coords z).2).hasFDerivAt.comp z
    (c.coords.hasFDerivAt.snd)
  have h := (h1.mul h2).fderiv
  change fderiv ℝ (c.tensor v w) z = _ at h
  rw [pd, h]
  simp [ContinuousLinearMap.comp_apply, c.coords_single, tensor, pd, mul_comm]

theorem kinetic_tensor (hv : v ∈ testFunctions A.carrier) (hw : w ∈ testFunctions B.carrier) :
    kinetic U (c.tensor v w) = kinetic A v * square B w + square A v * kinetic B w := by
  rw [c.kinetic_split, kinetic, kinetic, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [c.pd_tensor hv hw, square_tensor]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [c.tensor_flip, c.flip.pd_tensor hw hv, square_tensor, mul_comm]

/-- The product of the two forms contains an extra nonnegative product of energies. -/
theorem form_tensor_le (hv : v ∈ testFunctions A.carrier) (hw : w ∈ testFunctions B.carrier)
    (s : ℝ) : form U s (c.tensor v w) ≤ form A s v * form B s w := by
  unfold form
  rw [c.kinetic_tensor hv hw, square_tensor]
  linarith [mul_nonneg (sq_nonneg s)
    (mul_nonneg (kinetic_nonneg A v) (kinetic_nonneg B w))]

end Split

variable {U A B : Domain} {s : ℝ}

/-- Products of mean-one trials give the multiplicative comparison of reciprocals. -/
theorem reciprocal_mul (h : U.Splits A B) (hs : 0 ≤ s) :
    1 / (1 - U.fraction s) ≤ (1 / (1 - A.fraction s)) * (1 / (1 - B.fraction s)) := by
  obtain ⟨c⟩ := split_nonempty h
  have hA := fraction_lt A hs
  have hB := fraction_lt B hs
  rw [← div_le_iff₀ (div_pos one_pos (sub_pos.mpr hB))]
  apply le_reciprocal hs hA
  intro v hv hm
  have hvp := (div_pos one_pos (sub_pos.mpr hA)).trans_le (reciprocal_le_form hs hA hv hm)
  rw [div_le_iff₀ (div_pos one_pos (sub_pos.mpr hB)), mul_comm, ← div_le_iff₀ hvp]
  apply le_reciprocal hs hB
  intro w hw hn
  rw [div_le_iff₀ hvp, mul_comm]
  refine (reciprocal_le_form hs (fraction_lt U hs) (c.tensor_test hv hw) ?_).trans
    (c.form_tensor_le hv hw s)
  rw [c.integral_tensor, hm, hn, one_mul]

/-- A lower bound on the fraction remaining in a product. -/
theorem remaining_mul (h : U.Splits A B) (hs : 0 ≤ s) :
    (1 - A.fraction s) * (1 - B.fraction s) ≤ 1 - U.fraction s := by
  have hi := reciprocal_mul h hs
  rw [div_mul_div_comm, one_mul] at hi
  exact (one_div_le_one_div (sub_pos.mpr (fraction_lt U hs))
    (mul_pos (sub_pos.mpr (fraction_lt A hs)) (sub_pos.mpr (fraction_lt B hs)))).mp hi

end Stacks.Tensor
end
