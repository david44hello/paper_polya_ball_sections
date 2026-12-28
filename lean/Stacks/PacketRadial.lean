-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PolytopeReturns
public import Drum.Analysis

@[expose] public noncomputable section

open Drum Real Stacks.Polytope MeasureTheory Set Filter Topology

namespace Stacks.Packets

variable {d : ℕ}

/-- The radial integrand in Fourier cycles, at offset `s` from wave number `q`. -/
def byAngle (f : Euc d → ℝ) (q : ℝ) (w : Direction d) (s : ℝ) :=
  if 0 < q+s then ((q+s)/q)^(d-1) * f (((q+s)/(2*π)) • w.val) else 0

/-- Extend the polar integrand by zero to allow translations on the full real line. -/
private def ray (g : Euc d → ℝ) (y : Direction d × ℝ) :=
  if 0 < y.2 then y.2^(d-1) * g (y.2 • y.1.val) else 0

private theorem radial (hd : 1 ≤ d) {g : Euc d → ℝ} (hg : Integrable g) :
    Integrable (ray g) ((volume : Measure (Euc d)).toSphere.prod volume) ∧
      (∫ x, g x) = ∫ y, ray g y ∂(volume : Measure (Euc d)).toSphere.prod volume := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let σ := (volume : Measure (Euc d)).toSphere
  let U := homeomorphUnitSphereProd (Euc d)
  let H := fun y : Direction d × Ioi (0 : ℝ) => g (y.2.val • y.1.val)
  have hm := (volume : Measure (Euc d)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hm
  have he : H ∘ U = g ∘ (Subtype.val : ({0}ᶜ : Set (Euc d)) → Euc d) := by
    funext x
    exact congrArg g (congrArg Subtype.val (U.symm_apply_apply x))
  have hi : Integrable H (σ.prod (Measure.volumeIoiPow (d-1))) := by
    apply (hm.integrable_comp_emb U.measurableEmbedding).mp
    rw [he]
    exact (integrableOn_iff_comap_subtypeVal (by measurability)).mp hg.integrableOn
  have hr : (∫ x, g x) = ∫ y, H y ∂σ.prod (Measure.volumeIoiPow (d-1)) := by
    rw [← hm.integral_comp U.measurableEmbedding H]
    change _ = ∫ x, (H ∘ U) x ∂(volume : Measure (Euc d)).comap (↑)
    rw [he, Function.comp_def, integral_subtype_comap (measurableSet_singleton _).compl g,
      restrict_compl_singleton]
  -- Remove the radial weight from the measure before passing to the full line.
  let ν := (volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)
  let ρ := fun y : Direction d × Ioi (0 : ℝ) => ENNReal.ofReal (y.2.val^(d-1))
  have hρ : Measurable ρ := by unfold ρ; fun_prop
  have hfin : ∀ᵐ y ∂σ.prod ν, ρ y < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hmeasure : σ.prod (Measure.volumeIoiPow (d-1)) = (σ.prod ν).withDensity ρ := by
    unfold Measure.volumeIoiPow
    rw [prod_withDensity_right (by fun_prop)]
  rw [hmeasure, integrable_withDensity_iff_integrable_smul' hρ hfin] at hi
  rw [hmeasure, integral_withDensity_eq_integral_toReal_smul hρ hfin] at hr
  -- Include positive radii into the line with its restricted Lebesgue measure.
  let i := Prod.map (id : Direction d → Direction d) (Subtype.val : Ioi (0 : ℝ) → ℝ)
  have hi_emb : MeasurableEmbedding i :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal measurableSet_Ioi)
  have hi_mp : MeasurePreserving i (σ.prod ν) (σ.prod (volume.restrict (Ioi 0))) :=
    (MeasurePreserving.id σ).prod (measurePreserving_subtypeVal measurableSet_Ioi)
  have hFi : (fun y => (ρ y).toReal • H y) = ray g ∘ i := by
    funext y
    simp only [ρ, H, ray, i, ENNReal.toReal_ofReal (pow_nonneg y.2.property.out.le _),
      smul_eq_mul, Function.comp_apply, Prod.map, id_eq, ite_eq_left y.2.property.out]
  rw [hFi] at hi hr
  have hres := (hi_mp.integrable_comp_emb hi_emb).mp hi
  have heq := hr.trans (hi_mp.integral_comp hi_emb (ray g))
  -- The extension vanishes off this set, including at the origin when d = 1.
  have hs : MeasurableSet ((univ : Set (Direction d)) ×ˢ Ioi (0 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have hrest : σ.prod (volume.restrict (Ioi (0 : ℝ))) =
      (σ.prod volume).restrict (univ ×ˢ Ioi 0) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hF : (univ ×ˢ Ioi (0 : ℝ)).indicator (ray g) = ray g := by
    funext y
    by_cases hy : 0 < y.2 <;> simp [Set.indicator, ray, hy]
  rw [hrest] at hres
  have hfull := (integrable_indicator_iff hs).mpr hres
  rw [hF] at hfull
  rw [hrest, ← integral_indicator hs, hF] at heq
  exact ⟨hfull, heq⟩

/-- Polar integration in Fourier cycles, with wave number `q + s` and normalization
by the radial density at `q`. -/
theorem polar (hd : 1 ≤ d) {f : Euc d → ℝ} (hi : Integrable f) {q : ℝ} (hq : 0 < q) :
    Integrable (Function.uncurry (byAngle f q)) ((volume : Measure (Euc d)).toSphere.prod volume) ∧
    (∫ p, f p) / q^(d-1) = (2*π)⁻¹ ^ d *
      ∫ w : Direction d, (∫ s, byAngle f q w s) ∂(volume : Measure (Euc d)).toSphere := by
  let σ := (volume : Measure (Euc d)).toSphere
  let g := fun x : Euc d => f ((2*π)⁻¹ • x) / q^(d-1)
  have hg : Integrable g := (hi.comp_smul (by positivity : (2*π)⁻¹ ≠ 0)).div_const _
  obtain ⟨hr, he⟩ := radial hd hg
  let T := Prod.map (id : Direction d → Direction d) (fun s => q + s)
  have hT : MeasurePreserving T (σ.prod volume) (σ.prod volume) :=
    (MeasurePreserving.id σ).prod (measurePreserving_add_left volume q)
  have hEmb : MeasurableEmbedding T :=
    MeasurableEmbedding.id.prodMap (Homeomorph.addLeft q).measurableEmbedding
  have hshift : Function.uncurry (byAngle f q) = ray g ∘ T := by
    funext y
    simp only [Function.uncurry, Function.comp_apply, T, Prod.map, id_eq, byAngle,
      ray, g, smul_smul, inv_mul_eq_div, div_pow]
    split
    · field_simp
    · rfl
  have hj : Integrable (Function.uncurry (byAngle f q)) (σ.prod volume) := by
    rw [hshift]
    exact (hT.integrable_comp_emb hEmb).mpr hr
  refine ⟨hj, ?_⟩
  calc
    _ = (2*π)⁻¹ ^ d * ∫ x, g x := by
      unfold g
      rw [integral_div, Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin,
        abs_of_pos (by positivity), smul_eq_mul, inv_pow, ← mul_div_assoc,
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    _ = (2*π)⁻¹ ^ d * ∫ y, Function.uncurry (byAngle f q) y ∂σ.prod volume := by
      rw [he, hshift]
      exact congrArg (_ * ·) (hT.integral_comp hEmb (ray g)).symm
    _ = _ := congrArg (_ * ·) (integral_prod _ hj)

end Stacks.Packets
