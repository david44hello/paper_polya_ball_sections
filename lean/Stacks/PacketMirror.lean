-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketDiagonal

@[expose] public noncomputable section

open Drum Real Stacks.Edges Stacks.Edges.Band Stacks.Polytope MeasureTheory Set Filter Topology

namespace Stacks.Packets

variable {d : ℕ} {f : ℝ → ℝ} {a : ℝ}

private theorem mirror_integrable (hd : 1 ≤ d) (hf : Profile f a) (q : ℝ)
    {H : Euc d → ℝ} (hc : Continuous H) {C : ℝ} (hb : ∀ ξ, |H ξ| ≤ C) :
    Integrable (fun ξ => H ξ * edges f q ‖ξ‖) := by
  have : NeZero d := ⟨by omega⟩
  have he : Integrable (fun ξ : Euc d => edges f q ‖ξ‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure (Euc d))]
    simp only [smul_eq_mul, finrank_euclideanSpace_fin]
    apply (hf.edge_rapid q (d-1)).integrableOn.congr_fun _ measurableSet_Ioi
    intro x hx
    simp only [abs_of_pos (mem_Ioi.mp hx)]
  exact he.bdd_mul (c := C) hc.aestronglyMeasurable (.of_forall fun ξ => by
    rw [Real.norm_eq_abs]
    exact hb ξ)

/-- Radial weight times the two edges, extended by zero below the origin. -/
private def mirrorWeight (n : ℕ) (f : ℝ → ℝ) (q s : ℝ) :=
  radialWeight n q s * edges f q (q+s)

private theorem mirror_weight_bound (hf : Profile f a) (n : ℕ) :
    ∃ B : ℝ, ∀ q : ℝ, 1 ≤ q → ∀ s : ℝ,
      |mirrorWeight n f q s| ≤ B * (1+s^2)⁻¹ := by
  obtain ⟨B, hB, h⟩ := edge_power hf (n+2)
  refine ⟨B, fun q hq s => ?_⟩
  by_cases hs : 0 < q+s
  · have hp := zero_lt_one.trans_le hq
    have he := h q (q+s) hp.le hs.le
    rw [add_sub_cancel_left] at he
    rw [mirrorWeight, abs_mul, abs_of_nonneg (radial_nonneg _ hp _), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity : 0 < 1+s^2), mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (weight_cost _ hq hs) (abs_nonneg _)).trans he
  rw [mirrorWeight, radialWeight, ite_eq_right hs, zero_mul, abs_zero]
  positivity

private theorem mirror_weight_limit (hf : Profile f a) (n : ℕ) {Q : ℕ → ℝ}
    (hQ : Tendsto Q atTop atTop) (s : ℝ) :
    Tendsto (fun j => mirrorWeight n f (Q j) s) atTop (𝓝 (f s)) := by
  have hfar : Tendsto (fun j => -(Q j+s) - Q j) atTop atBot := by
    refine tendsto_atBot.mpr fun x => ?_
    filter_upwards [hQ.eventually (eventually_ge_atTop ((-x-s)/2))] with j hj
    linarith
  have he := (tendsto_const_nhds (x := f s)).add (hf.decay_zero.comp hfar)
  simpa only [mirrorWeight, edges, add_sub_cancel_left, Function.comp_apply, add_zero, one_mul]
    using (weight_tendsto n hQ s).mul he

private def mirrorRay (H : Euc d → ℝ) (f : ℝ → ℝ) (q : ℝ) (y : Direction d × ℝ) :=
  mirrorWeight (d-1) f q y.2 * H ((q+y.2) • y.1.val)

/-- Rescale the frequency variable in `polar` so that the radius is measured in wave numbers. -/
private theorem mirror_polar (hd : 1 ≤ d) (hf : Profile f a) {q : ℝ} (hq : 0 < q)
    {H : Euc d → ℝ} (hc : Continuous H) {C : ℝ} (hb : ∀ ξ, |H ξ| ≤ C) :
    Integrable (mirrorRay H f q) ((volume : Measure (Euc d)).toSphere.prod volume) ∧
    (∫ ξ, H ξ * edges f q ‖ξ‖) / q^(d-1) =
      ∫ y, mirrorRay H f q y ∂(volume : Measure (Euc d)).toSphere.prod volume := by
  let g := fun ξ => H ξ * edges f q ‖ξ‖
  let G := fun ξ : Euc d => g ((2*π) • ξ)
  have hG : Integrable G :=
    (mirror_integrable hd hf q hc hb).comp_smul (by positivity : 2*π ≠ 0)
  obtain ⟨hi, he⟩ := polar hd hG hq
  have hr : Function.uncurry (byAngle G q) = mirrorRay H f q := by
    funext y
    change byAngle G q y.1 y.2 = _
    rw [angle_eq]
    simp only [G, g, centerFreq, smul_smul, mirrorRay, mirrorWeight,
      show 2*π * ((q+y.2)/(2*π)) = q+y.2 by field_simp]
    by_cases h : 0 < q+y.2
    · rw [norm_smul, unit, mul_one, Real.norm_of_nonneg h.le, mul_assoc, mul_comm (H _)]
    simp only [radialWeight, ite_eq_right h, zero_mul]
  refine ⟨hr ▸ hi, ?_⟩
  rw [← hr, integral_prod _ hi]
  apply mul_left_cancel₀ (show (2*π)⁻¹ ^ d ≠ 0 by positivity)
  unfold G at he
  rw [Measure.integral_comp_smul volume g (2*π), finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), smul_eq_mul, ← inv_pow, mul_div_assoc] at he
  exact he

/-- Only the difference of the two densities needs a limit. -/
private theorem mirror_ray_limit {Q V : ℕ → ℝ} (hQ : Tendsto Q atTop atTop)
    {H : ℕ → Euc d → ℝ} {C : ℝ} (hb : ∀ j ξ, |H j ξ| ≤ C)
    (hf : Profile f a) (y : Direction d × ℝ)
    (hl : Tendsto (fun j => H j ((Q j+y.2) • y.1.val) - V j / (2*π)^d) atTop (𝓝 0)) :
    Tendsto (fun j => mirrorRay (H j) f (Q j) y - V j / (2*π)^d * f y.2)
      atTop (𝓝 0) := by
  have hw := (mirror_weight_limit hf (d-1) hQ y.2).sub_const (f y.2)
  rw [sub_self] at hw
  have h₁ : Tendsto (fun j => (mirrorWeight (d-1) f (Q j) y.2 - f y.2) *
      H j ((Q j+y.2) • y.1.val)) atTop (𝓝 0) := by
    apply Tendsto.zero_mul_isBoundedUnder_le hw
    refine ⟨C, ?_⟩
    rw [eventually_map]
    exact .of_forall fun j => (Real.norm_eq_abs _).trans_le (hb j _)
  have h := h₁.add (hl.mul_const (f y.2))
  rw [zero_mul, add_zero] at h
  refine h.congr' (.of_forall fun j => ?_)
  dsimp only [mirrorRay]
  ring

/-- A bounded raywise correction to the volume density contributes zero in the limit
after normalization by the radial density. The volume itself can vary with the model. -/
theorem model_limit {d : ℕ} (hd : 1 ≤ d) {Q V : ℕ → ℝ} (hQ : Tendsto Q atTop atTop)
    {H : ℕ → Euc d → ℝ} (hc : ∀ j, Continuous (H j)) {C : ℝ}
    (hb : ∀ j ξ, |H j ξ| ≤ C) (hv : ∀ j, |V j| ≤ C)
    (hl : ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere, ∀ s : ℝ,
      Tendsto (fun j => H j ((Q j+s) • ω.val) - V j / (2*π)^d) atTop (𝓝 0))
    {f : ℝ → ℝ} {a : ℝ} (hf : Profile f a) :
    Tendsto (fun j => (∫ ξ, H j ξ * edges f (Q j) ‖ξ‖) / (Q j)^(d-1) -
      V j * coefficient d f) atTop (𝓝 0) := by
  let σ := (volume : Measure (Euc d)).toSphere
  let F := fun j (y : Direction d × ℝ) =>
    mirrorRay (H j) f (Q j) y - V j / (2*π)^d * f y.2
  have hi : Integrable (fun y : Direction d × ℝ => f y.2) (σ.prod volume) :=
    hf.integrable.comp_snd σ
  have hq := hQ.eventually (eventually_ge_atTop 1)
  have hp (j) (hj : 1 ≤ Q j) :=
    mirror_polar hd hf (zero_lt_one.trans_le hj) (hc j) (hb j)
  obtain ⟨B, hB⟩ := mirror_weight_bound hf (d-1)
  have hbound : Integrable (fun y : Direction d × ℝ =>
      B * (1+y.2^2)⁻¹ * C + C / (2*π)^d * |f y.2|) (σ.prod volume) :=
    (((integrable_inv_one_add_sq.const_mul B).mul_const C).add
      (hf.integrable.abs.const_mul (C / (2*π)^d))).comp_snd σ
  have ht : Tendsto (fun j => ∫ y, F j y ∂σ.prod volume) atTop (𝓝 0) := by
    rw [← integral_zero (Direction d × ℝ) ℝ (μ := σ.prod volume)]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbound ?_
    · filter_upwards [hq] with j hj
      exact ((hp j hj).1.sub (hi.const_mul (V j / (2*π)^d))).aestronglyMeasurable
    · filter_upwards [hq] with j hj
      refine .of_forall fun y => ?_
      simp only [F, mirrorRay, Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul (hB (Q j) hj y.2) (hb j _) (abs_nonneg _)
          ((abs_nonneg _).trans (hB (Q j) hj y.2))
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < (2*π)^d)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hv j) (by positivity)) (abs_nonneg _)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl] with y hy
      exact mirror_ray_limit hQ hb hf y (hy y.2)
  refine ht.congr' ?_
  filter_upwards [hq] with j hj
  unfold F
  rw [integral_sub (hp j hj).1 (hi.const_mul (V j / (2*π)^d)), ← (hp j hj).2,
    integral_const_mul, integral_prod _ hi, coefficient, div_eq_mul_inv (V j), inv_pow,
    mul_assoc]

end Stacks.Packets
