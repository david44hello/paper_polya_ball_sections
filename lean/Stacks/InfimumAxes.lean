-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StretchAxes
public import Stacks.RegroupVolume
public import Drum.Proofs.Spectrum

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ENNReal ContDiff
open Classical

open scoped RealInnerProductSpace

/-!
## Scalar stretches in the coordinates of a frame

After reading the output coordinates in two blocks, the inverse
map is the chart applied to the short coordinates and the rescaled
long coordinates. The inverse metric determines the entire singular
spectrum. Fubini supplies the exact volume normalization.
-/

variable {d m p : ℕ}

def order (h : m + p = d) : Fin d ≃ Fin m ⊕ Fin p :=
  (finCongr h.symm).trans finSumFinEquiv.symm

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
def coords (h : m + p = d) : Euc d ≃L[ℝ] Euc m × Euc p :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (WithLp.toLp 2 fun i => z ((order h).symm (.inl i)),
        WithLp.toLp 2 fun j => z ((order h).symm (.inr j)))
      invFun := fun t => WithLp.toLp 2 fun i => Sum.elim t.1 t.2 (order h i)
      left_inv := by
        intro z
        ext i
        obtain ⟨s, rfl⟩ := (order h).symm.surjective i
        cases s <;> simp
      right_inv := by intro t; ext i <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem coords_vol (h : m + p = d) : MeasurePreserving (coords h) :=
  Regroup.volume_preserving_split (order h)

theorem coords_norm (h : m + p = d) (z : Euc d) :
    ‖z‖ ^ 2 = (∑ i, (coords h z).1 i ^ 2) + ‖(coords h z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← (order h).symm.sum_comp (fun i => ‖z i‖ ^ 2), Fintype.sum_sum_type]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

def plain (h : m + p = d) (hm : 0 < m) (hp : 0 < p) : Frame d where
  m := m
  p := p
  hm := hm
  hp := hp
  dim := h
  B := fun _ => 1
  sorted := monotone_const
  first := rfl
  chart := (coords h).symm
  metric x y := by
    rw [coords_norm h, ContinuousLinearEquiv.apply_symm_apply]
    simp

theorem frame_exists {q : ℕ} (hq : 1 ≤ q) (hd : q < d) : ∃ F : Frame d, q ≤ F.p :=
  ⟨plain (Nat.sub_add_cancel hd.le) (by omega) hq, le_rfl⟩

theorem weighted_inner (A : Stretch.Map d) (w : Fin d → ℝ)
    (h : ∀ z, ‖A.symm z‖ ^ 2 = ∑ i, (z i / w i) ^ 2) (x y : Euc d) :
    ⟪A.symm x, A.symm y⟫ = ∑ i, x i * y i / w i ^ 2 := by
  have hs : ∑ i, ((x+y) i / w i)^2 =
      (∑ i, (x i / w i)^2) + 2 * (∑ i, x i * y i / w i^2) + (∑ i, (y i / w i)^2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change ((x i + y i) / w i) ^ 2 = _
    simp only [div_eq_mul_inv]
    ring
  rw [← h, ← h, ← h, map_add, norm_add_sq_real] at hs
  linarith

/-- Identification of the singular values by an orthogonal inverse metric.
The input weights are in increasing order, whereas axis 1 is the largest. -/
theorem sorted_axis (A : Stretch.Map d) (w : Fin d → ℝ) (hw : Monotone w)
    (hp : ∀ i, 0 < w i) (h : ∀ z, ‖A.symm z‖ ^ 2 = ∑ i, (z i / w i) ^ 2)
    (i : Fin d) : axis A (i.val + 1) = w i.rev := by
  let T := A.toLinearEquiv.toLinearMap
  let G := (LinearMap.adjoint T).comp T
  have hG : G.IsSymmetric := T.isSymmetric_adjoint_comp_self
  let b := ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map A.symm.toLinearEquiv).reindex
    Fin.revPerm
  let μ := fun j : Fin d => w j.rev ^ 2
  have hm : Antitone μ := fun j l hjl =>
    pow_le_pow_left₀ (hp _).le (hw (Fin.rev_le_rev.mpr hjl)) 2
  have he (j : Fin d) : G (b j) = μ j • b j := by
    apply ext_inner_right ℝ
    intro y
    obtain ⟨z, rfl⟩ := A.symm.surjective y
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    let v := EuclideanSpace.single j.rev (1 : ℝ)
    change ⟪LinearMap.adjoint T (T (A.symm v)), A.symm z⟫ = ⟪μ j • A.symm v, A.symm z⟫
    rw [LinearMap.adjoint_inner_left, real_inner_smul_left, weighted_inner A w h]
    change ⟪A (A.symm v), A (A.symm z)⟫ = _
    rw [A.apply_symm_apply, A.apply_symm_apply, Finset.sum_eq_single j.rev]
    · simp [v, μ, EuclideanSpace.inner_single_left]
      field_simp [(hp j.rev).ne']
    · intro l _ hl
      simp [v, EuclideanSpace.single, hl]
    · simp
  have hdiag : LinearMap.toMatrix b b G = Matrix.diagonal μ := by
    ext j l
    by_cases hjl : j = l
    · subst l
      simp [LinearMap.toMatrix_apply, he]
    · simp [LinearMap.toMatrix_apply, he, hjl]
  have hr : G.charpoly.roots = Finset.univ.val.map μ := by
    rw [← G.charpoly_toMatrix b, hdiag, Matrix.charpoly_diagonal,
      Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have hl : (List.ofFn (hG.eigenvalues finrank_euclideanSpace_fin)).Perm (List.ofFn μ) := by
    apply Multiset.coe_eq_coe.mp
    rw [hG.roots_charpoly_eq_eigenvalues finrank_euclideanSpace_fin,
      Fin.univ_val_map, Fin.univ_val_map] at hr
    exact hr
  have eq : hG.eigenvalues finrank_euclideanSpace_fin = μ :=
    List.ofFn_injective (hl.eq_of_pairwise'
      (hG.eigenvalues_antitone _).sortedGE_ofFn.pairwise hm.sortedGE_ofFn.pairwise)
  change T.singularValues i.val = _
  apply (sq_eq_sq₀ (T.singularValues_nonneg _) (hp _).le).mp
  rw [T.sq_singularValues_fin finrank_euclideanSpace_fin i]
  exact congrFun eq i

def magnify (p : ℕ) (r : ℝ) (hr : 0 < r) : Stretch.Map p :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => r • x
      invFun := fun x => r⁻¹ • x
      left_inv := fun _ => inv_smul_smul₀ hr.ne' _
      right_inv := fun _ => smul_inv_smul₀ hr.ne' _
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun _ _ => smul_comm _ _ _ }

def stretch (F : Frame d) (r : ℝ) (hr : 0 < r) : Stretch.Map d :=
  F.chart.symm.trans (((ContinuousLinearEquiv.refl ℝ (Euc F.m)).prodCongr
    (magnify F.p r hr)).trans
      (coords F.dim).symm)

theorem stretch_symm (F : Frame d) {r : ℝ} (hr : 0 < r) (z : Euc d) :
    (stretch F r hr).symm z = F.chart ((coords F.dim z).1, r⁻¹ • (coords F.dim z).2) := rfl

theorem block_spectrum {A : Stretch.Map d} (h : m + p = d) {B : Fin m → ℝ}
    (hm : 0 < m) (hb : Monotone B) (h1 : B ⟨0, hm⟩ = 1)
    {r : ℝ} (hB : ∀ i, B i ≤ r)
    (ha : ∀ z, ‖A.symm z‖ ^ 2 = (∑ i, ((coords h z).1 i / B i)^2) +
      ‖r⁻¹ • (coords h z).2‖ ^ 2) :
    (axis A d = 1 ∧ ∀ q, 1 ≤ q → q ≤ p → axis A q = r) ∧
      ∀ j : Fin m, axis A (d-j.val) = B j := by
  subst d
  let w : Fin (m+p) → ℝ := Sum.elim B (fun _ => r) ∘ (order rfl : Fin (m+p) ≃ Fin m ⊕ Fin p)
  have wl (i : Fin m) : w (Fin.castAdd p i) = B i := by simp [w, order]
  have wr (i : Fin p) : w (Fin.natAdd m i) = r := by simp [w, order]
  have hw : Monotone w := by
    intro i j hij
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp only [wl, wr]
    · apply hb
      exact hij
    · exact hB _
    · simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at hij
      omega
    · exact le_rfl
  have h0 : w ⟨0, by omega⟩ = 1 := (wl ⟨0, hm⟩).trans h1
  have hp (i) : 0 < w i := lt_of_lt_of_le (by rw [h0]; norm_num : 0 < w ⟨0, by omega⟩)
    (hw (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have he (z : Euc (m+p)) : ‖A.symm z‖ ^ 2 = ∑ i, (z i / w i) ^ 2 := by
    rw [ha z, Fin.sum_univ_add, EuclideanSpace.norm_sq_eq]
    simp only [wl, wr, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      div_eq_inv_mul]
    rfl
  constructor
  case right =>
    intro j
    let i : Fin (m+p) := (Fin.castAdd p j).rev
    have hi : i.val + 1 = m+p-j.val := by simp [i]; omega
    have hj : i.rev = Fin.castAdd p j := Fin.rev_rev _
    simpa only [hi, hj, wl] using sorted_axis A w hw hp he i
  constructor
  · let i : Fin (m+p) := ⟨m+p - 1, by omega⟩
    have hi : i.val + 1 = m+p := by dsimp [i]; omega
    have hj : i.rev = ⟨0, by omega⟩ := by ext; simp [i]; omega
    simpa only [hi, hj, h0] using sorted_axis A w hw hp he i
  intro q hq hqp
  let i : Fin (m+p) := ⟨q - 1, by omega⟩
  have hi : i.val + 1 = q := by dsimp [i]; omega
  have hj : i.rev = Fin.natAdd m (⟨p-q, by omega⟩ : Fin p) := by ext; simp [i]; omega
  simpa only [hi, hj, wr] using sorted_axis A w hw hp he i

theorem stretch_axis (F : Frame d) {r : ℝ} (hr : 0 < r) (hB : ∀ i, F.B i ≤ r) :
    axis (stretch F r hr) d = 1 ∧
      ∀ q, 1 ≤ q → q ≤ F.p → axis (stretch F r hr) q = r :=
  (block_spectrum F.dim F.hm F.sorted F.first hB
    (A := stretch F r hr) fun _ => F.metric _ _).1

theorem finite_axis (F : Frame d) {r : ℝ} (hr : 0 < r) (hB : ∀ i, F.B i ≤ r) :
    ∀ j : Fin F.m, axis (stretch F r hr) (d-j.val) = F.B j :=
  (block_spectrum F.dim F.hm F.sorted F.first hB
    (A := stretch F r hr) fun _ => F.metric _ _).2

theorem stretch_vol (F : Frame d) {U : Stretch.Domain d} (hu : IsBoundedPosOpen U)
    {r : ℝ} (hr : 0 < r) : vol (stretch F r hr '' U) = r^F.p * F.size U := by
  let S := {t : Euc F.m × Euc F.p | (t.1, r⁻¹ • t.2) ∈ F.body U}
  have hs : MeasurableSet S :=
    (F.body_open hu).measurableSet.preimage (by fun_prop : Measurable
      (fun t : Euc F.m × Euc F.p => (t.1, r⁻¹ • t.2)))
  have eq : stretch F r hr '' U = coords F.dim ⁻¹' S := by
    ext z
    rw [ContinuousLinearEquiv.image_eq_preimage_symm]
    rfl
  rw [vol, eq, (coords_vol F.dim).measure_preimage hs.nullMeasurableSet, Frame.size,
    Measure.volume_eq_prod, Measure.prod_apply hs, Measure.prod_apply (F.body_open hu).measurableSet]
  have hl (x : Euc F.m) :
      volume (Prod.mk x ⁻¹' S) =
        ENNReal.ofReal (r^F.p) * volume (Prod.mk x ⁻¹' F.body U) := by
    change volume ((fun y : Euc F.p => r⁻¹ • y) ⁻¹' (Prod.mk x ⁻¹' F.body U)) = _
    rw [Measure.addHaar_preimage_smul _ (inv_ne_zero hr.ne'), inv_pow, inv_inv, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hr _)]
  simp_rw [hl]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

end Stacks.Infimum
end
