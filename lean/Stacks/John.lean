-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.StretchDefs
public import Drum.Analysis

@[expose] public noncomputable section

namespace Stacks.John

open Drum Set

variable {d : ℕ}

/-- Replacing one column by a linear combination extracts its coefficient. -/
private theorem det_replace (e : Module.Basis (Fin d) ℝ (Euc d))
    (v : Fin d → Euc d) (c : Fin d → ℝ) (i : Fin d) :
    e.det (Function.update v i (∑ j, c j • v j)) = c i * e.det v := by
  rw [e.det.map_update_sum, Finset.sum_eq_single i]
  · rw [e.det.map_update_smul, Function.update_eq_self, smul_eq_mul]
  · intro j _ hji
    rw [e.det.map_update_smul, e.det.map_update_self v hji.symm, smul_zero]
  · simp

private theorem continuous_det (e : Module.Basis (Fin d) ℝ (Euc d)) :
    Continuous fun v : Fin d → Euc d => e.det v := by
  simp only [Module.Basis.det_apply]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Module.Basis.toMatrix_apply, ← Module.Basis.equivFun_apply]
  exact (continuous_apply i).comp (e.equivFun.toContinuousLinearEquiv.continuous.comp
    (continuous_apply j))

/-- With the vertex at the origin fixed, maximize the absolute determinant of
the remaining vertices. Every point of the body has coefficients bounded by one. -/
private theorem maximal_columns (e : OrthonormalBasis (Fin d) ℝ (Euc d))
    {K : Set (Euc d)} (ho : IsOpen K) (hb : Bornology.IsBounded K) (h0 : 0 ∈ K) :
    ∃ v : Fin d → Euc d, (∀ i, v i ∈ closure K) ∧ e.toBasis.det v ≠ 0 ∧
      ∀ c : Fin d → ℝ, (∑ j, c j • v j) ∈ K → ∀ i, |c i| ≤ 1 := by
  let P := Set.univ.pi (fun _ : Fin d => closure K)
  have hP : IsCompact P := isCompact_univ_pi fun _ => hb.isCompact_closure
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  let w := fun i => (r / 2) • e.toBasis i
  have hw : w ∈ P := by
    intro i _
    apply subset_closure
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    simp only [w, norm_smul, OrthonormalBasis.coe_toBasis, e.norm_eq_one, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hwpos : 0 < |e.toBasis.det w| := by
    unfold w
    rw [e.toBasis.det.map_smul_univ, e.toBasis.det_self, smul_eq_mul, mul_one,
      Finset.prod_const]
    positivity
  obtain ⟨v, hv, hmax⟩ := hP.exists_isMaxOn ⟨w, hw⟩
    (continuous_det e.toBasis).abs.continuousOn
  have hpos : 0 < |e.toBasis.det v| := hwpos.trans_le (hmax hw)
  refine ⟨v, fun i => hv i (mem_univ _), abs_pos.mp hpos, ?_⟩
  intro c hc i
  have hmem : Function.update v i (∑ j, c j • v j) ∈ P := by
    intro j hj
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact subset_closure hc
    · rw [Function.update_of_ne h]
      exact hv j hj
  have hle : |e.toBasis.det (Function.update v i (∑ j, c j • v j))| ≤
      |e.toBasis.det v| := hmax hmem
  rw [det_replace, abs_mul] at hle
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle :
    |c i| * |e.toBasis.det v| ≤ 1 * |e.toBasis.det v|) hpos

/-- Use the maximizing columns as a coordinate system, scaled by `1 / (2d)`. -/
private theorem scaled_map (hd : 0 < (d : ℝ)) (e : Module.Basis (Fin d) ℝ (Euc d))
    (v : Fin d → Euc d) (hv : e.det v ≠ 0) :
    ∃ A : Stretch.Map d, ∀ x, A x = ∑ i, (x i / (2 * (d : ℝ))) • v i := by
  let L : Euc d →ₗ[ℝ] Euc d :=
    { toFun := fun x => ∑ i, (x i / (2 * (d : ℝ))) • v i
      map_add' := by
        intro x y
        simp only [PiLp.add_apply, add_div, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc,
          Finset.smul_sum, smul_smul] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change (∑ i, (x i / (2 * (d : ℝ))) • v i) = 0 at hx
    ext i
    have h := det_replace e v (fun j => x j / (2 * (d : ℝ))) i
    rw [hx, e.det.map_update_zero] at h
    have hi := (mul_eq_zero.mp h.symm).resolve_right hv
    exact (div_eq_zero_iff.mp hi).resolve_right (by positivity)
  exact ⟨(LinearEquiv.ofBijective L
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, fun _ => rfl⟩

/-- Inside the unit ball, the shifted and scaled coordinates give an average
of points strictly short of the chosen vertices. -/
private theorem inner_ball (hd : 0 < (d : ℝ)) {K : Set (Euc d)}
    (ho : IsOpen K) (hc : Convex ℝ K) (h0 : 0 ∈ K)
    {v : Fin d → Euc d} (hv : ∀ i, v i ∈ closure K)
    {x : Euc d} (hx : x ∈ Metric.ball (0 : Euc d) 1) :
    (∑ i, ((x i + 1) / (2 * (d : ℝ))) • v i) ∈ K := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hp (i : Fin d) : ((x i + 1) / 2) • v i ∈ K := by
    have hi : |x i| < 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans_lt hx
    obtain ⟨hl, hu⟩ := abs_lt.mp hi
    have hi0 : (0 : Euc d) ∈ interior K := by rwa [ho.interior_eq]
    have hm := hc.combo_interior_closure_mem_interior hi0 (hv i)
      (a := 1 - (x i + 1) / 2) (b := (x i + 1) / 2)
      (by linarith) (by linarith) (by ring)
    simpa only [smul_zero, zero_add] using interior_subset hm
  have hs : ∑ _ : Fin d, (d : ℝ)⁻¹ = 1 := by
    simp [hd.ne']
  have hm := hc.sum_mem (w := fun _ : Fin d => (d : ℝ)⁻¹)
    (z := fun i => ((x i + 1) / 2) • v i)
    (fun _ _ => by positivity) hs (fun i _ => hp i)
  convert hm using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  ring

/-- A coordinate bound gives a uniform outer ball for the normalized body. -/
private theorem outer_ball (hd : 0 < (d : ℝ)) {x : Euc d}
    (hx : ∀ i, |(x i + 1) / (2 * (d : ℝ))| ≤ 1) :
    x ∈ Metric.ball (0 : Euc d) (Real.sqrt (d * (2 * (d : ℝ) + 1) ^ 2) + 1) := by
  have hcoord (i : Fin d) : ‖x i‖ ≤ 2 * (d : ℝ) + 1 := by
    have hi := hx i
    have hpos : 0 < 2 * (d : ℝ) := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul, abs_le] at hi
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  apply lt_add_of_le_of_pos _ one_pos
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin d, (2 * (d : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    _ = _ := by simp

/-- Affine normalization of bounded open convex domains by two concentric
balls, with the outer radius depending only on the dimension. -/
theorem normalize (d : ℕ) (hd : 2 ≤ d) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ D : Set (Euc d), IsBoundedPosOpen D → Convex ℝ D →
      ∃ (A : Stacks.Stretch.Map d) (z : Euc d) (U : Set (Euc d)),
        IsBoundedPosOpen U ∧ Convex ℝ U ∧ Metric.ball (0 : Euc d) 1 ⊆ U ∧
        U ⊆ Metric.ball 0 R ∧ D = translateSet (A '' U) z := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let R := Real.sqrt (d * (2 * (d : ℝ) + 1) ^ 2) + 1
  refine ⟨R, le_add_of_nonneg_left (Real.sqrt_nonneg _), ?_⟩
  intro D hD hc
  obtain ⟨p, hp⟩ := MeasureTheory.nonempty_of_measure_ne_zero hD.2.2.ne'
  let K := (fun x => x + p) ⁻¹' D
  have h0 : 0 ∈ K := by simpa [K]
  have hKo : IsOpen K := hD.1.preimage (continuous_id.add continuous_const)
  have hKb : Bornology.IsBounded K := by
    apply ((Homeomorph.addRight p).isCompact_preimage.mpr
      hD.2.1.isCompact_closure).isBounded.subset
    exact fun _ hx => subset_closure hx
  have hKc : Convex ℝ K := hc.translate_preimage_left p
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  obtain ⟨v, hv, hdet, hbound⟩ := maximal_columns e hKo hKb h0
  obtain ⟨A, hA⟩ := scaled_map hd' e.toBasis v hdet
  let w : Euc d := WithLp.toLp 2 (fun _ => 1)
  let z := A w + p
  let U := (fun x => A x + z) ⁻¹' D
  have hU (x : Euc d) : x ∈ U ↔ (∑ i, ((x i + 1) / (2 * (d : ℝ))) • v i) ∈ K := by
    change A x + (A w + p) ∈ D ↔ _
    rw [← add_assoc, ← map_add, hA]
    rfl
  have hi : Metric.ball (0 : Euc d) 1 ⊆ U :=
    fun x hx => (hU x).mpr (inner_ball hd' hKo hKc h0 hv hx)
  have hu : U ⊆ Metric.ball (0 : Euc d) R :=
    fun x hx => outer_ball hd' (hbound (fun i => (x i + 1) / (2 * (d : ℝ))) ((hU x).mp hx))
  have ho : IsOpen U := hD.1.preimage (A.continuous.add continuous_const)
  refine ⟨A, z, U, ⟨ho, Metric.isBounded_ball.subset hu, ho.measure_pos _
    ⟨0, hi (Metric.mem_ball_self one_pos)⟩⟩, ?_, hi, hu, ?_⟩
  · exact (hc.translate_preimage_left z).linear_preimage A.toLinearEquiv.toLinearMap
  · ext y
    change y ∈ D ↔ y - z ∈ A '' U
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := A.surjective (y - z)
      refine ⟨x, ?_, hx⟩
      change A x + z ∈ D
      rwa [hx, sub_add_cancel]
    · rintro ⟨x, hx, heq⟩
      change A x + z ∈ D at hx
      rwa [heq, sub_add_cancel] at hx

end Stacks.John
