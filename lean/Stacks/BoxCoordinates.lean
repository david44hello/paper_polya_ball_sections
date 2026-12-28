-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxProduct
public import Stacks.BoxChange
public import Stacks.BoxDiagonal

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Boxes
open Stretch Infimum
variable {d m p : ℕ}

def undo (h : m+p=d) (A : Stretch.Map p) : Euc d ≃L[ℝ] Euc m × Euc p :=
  (coords h).trans ((ContinuousLinearEquiv.refl ℝ (Euc m)).prodCongr A.symm)

def region (h : m+p=d) (A : Stretch.Map p) (V : Set (Euc m × Euc p)) :=
  undo h A ⁻¹' V

theorem region_prod (h : m+p=d) (A : Stretch.Map p) (X : Set (Euc m)) (O : Set (Euc p)) :
    region h A (X ×ˢ O) = rect h X (A '' O) := by
  rw [rect,A.image_eq_preimage_symm]
  rfl

theorem region_good (h : m+p=d) (A : Stretch.Map p) {V : Set (Euc m × Euc p)}
    (ho : IsOpen V) (hb : Bornology.IsBounded V) (hn : V.Nonempty) :
    IsBoundedPosOpen (region h A V) := by
  have hh := ho.preimage (undo h A).continuous
  refine ⟨hh,?_,hh.measure_pos _ (hn.preimage (undo h A).surjective)⟩
  have he : region h A V = (undo h A).symm '' V := ((undo h A).symm.image_eq_preimage_symm V).symm
  rw [he]
  exact (undo h A).symm.toContinuousLinearMap.lipschitzWith.isBounded_image hb

def Fit (h : m+p=d) (a : Test d) (C : (Euc m × Euc p) ≃L[ℝ] Euc d)
    (A : Stretch.Map p) := ∀ z, ‖Bounded.normalized a (C (undo h A z))‖ = ‖z‖

theorem fit_diagonal (h : m+p=d) (a : Test d) (C : (Euc m × Euc p) ≃L[ℝ] Euc d)
    {L : Fin p → ℝ} (hl : ∀ i, 0 < L i)
    (hc : ∀ v w, ‖Bounded.normalized a (C (v,w))‖^2 =
      ‖v‖^2 + ∑ i : Fin p, L i ^ 2 * (w i)^2) :
    Fit h a C (diagonal L) := by
  intro z
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖Bounded.normalized a (C ((coords h z).1,(diagonal L).symm (coords h z).2))‖^2 = _
  rw [hc,coords_norm h,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal_symm hl,div_pow,mul_div_cancel₀ _ (pow_pos (hl i) 2).ne']

theorem normalize (h : m+p=d) (a : Test d) (C : (Euc m × Euc p) ≃L[ℝ] Euc d)
    (A : Stretch.Map p) (hf : Fit h a C A) :
    count a.D a.k = count (region h A (C ⁻¹' a.U)) a.freq := by
  let B := (undo h A).trans C
  let T : Euc d →ₗᵢ[ℝ] Euc d := ⟨(Bounded.normalized a).toLinearMap.comp
    B.toLinearEquiv.toLinearMap,hf⟩
  let Q := LinearIsometryEquiv.ofSurjective T (LinearMap.injective_iff_surjective.mp T.injective)
  let W := region h A (C ⁻¹' a.U)
  have hw : IsBoundedPosOpen W := by
    have he : W = B.symm '' a.U := (B.symm.image_eq_preimage_symm a.U).symm
    rw [he]
    exact good_map _ a.hU
  have he : Q '' W = dilateSet a.short⁻¹ a.D := by
    ext z
    obtain ⟨y,rfl⟩ := Q.surjective z
    rw [Q.injective.mem_set_image,Test.D,a.A.image_eq_preimage_symm]
    change B y ∈ a.U ↔ a.A.symm (a.short⁻¹⁻¹ • a.short⁻¹ • a.A (B y)) ∈ a.U
    rw [inv_inv,smul_inv_smul₀ a.short_pos.ne',a.A.symm_apply_apply]
  have hp := a.short_pos
  have hd := a.hd
  unfold count
  rw [← isometry (by omega) hw Q,he,dirichletCount_dilateSet (inv_pos.mpr hp)]
  rw [Test.freq,mul_pow,← mul_assoc,inv_pow,inv_mul_cancel₀ (pow_pos hp _).ne',one_mul]

end Stacks.Boxes
