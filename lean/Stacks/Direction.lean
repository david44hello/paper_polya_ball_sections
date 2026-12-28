-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.TrialLimit

@[expose] public noncomputable section
open MeasureTheory Set Drum Drum.Axial Real Stacks.Scalar
open scoped RealInnerProductSpace
namespace Stacks.Moment

/-- The fixed-axis alternative in Lemma B4.2 uses the scale of the
transverse factor in ceB and the scale of the full product in ell. -/
def convert (A : Domain) (q : ℕ) :=
  √((q:ℝ)/(q-1)) * √((d A q/12) / (((q:ℝ)+2)/12))

theorem convert_pos (A : Domain) {q : ℕ} (hq : 2 ≤ q) : 0 < convert A q := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0:ℝ) < q := by linarith
  have h1 : (0:ℝ) < q-1 := by linarith
  have := dim_pos A q
  unfold convert
  positivity

theorem scale_kernel (A : Domain) {q : ℕ} (hq : 2 ≤ q)
    {t h r : ℝ} (ht : 0 < t) (hh : 0 < h) (hr : 0 < r) (z : ℝ) :
    multiplier t (z^2) (h,r) = ceK q (convert A q * ell A q t h r * z) := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by linarith
  have h1 : 0 < (q:ℝ)-1 := by linarith
  have hd := dim_pos A q
  rw [multiplier,abs_of_nonneg (sq_nonneg z)]
  have hscale : (((q:ℝ)+2)/12) * (convert A q * ell A q t h r * z)^2 =
      z^2 / (t * h^2 * r) := by
    unfold convert ell
    simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (q:ℝ)/(q-1)),
      Real.sq_sqrt (by positivity : 0 ≤ (d A q/12) / (((q:ℝ)+2)/12)),
      Real.sq_sqrt (by positivity : 0 ≤ ((q:ℝ)-1)/(q*t*(d A q/12)*h^2*r))]
    field_simp
  simp only [ceK, hscale, abs_of_pos ht, abs_of_pos hr]
  field_simp
  ring

theorem fixed_identity (A B : Domain) (hq : 2 ≤ B.dim) (e : Euc B.dim)
    {t : ℝ} (ht : 0 < t) :
    (∫ ξ, mixed B.dim t (ceR e ξ ^ 2) ∂power B) =
      errorAt A B.dim (fun l => ceB B.carrier e (convert A B.dim*l)) t := by
  let f := fun z : Euc B.dim × (ℝ × ℝ) => multiplier t (ceR e z.1 ^ 2) z.2
  have hi : Integrable f ((power B).prod (scales B.dim)) :=
    multiplier_int (by unfold ceR; fun_prop) measurable_snd t
  have hswap := (integral_prod f hi).symm.trans (integral_prod_symm f hi)
  unfold mixed
  refine hswap.trans ?_
  unfold scales
  rw [integral_prod _ hi.integral_prod_right]
  unfold errorAt
  refine integral_congr_ae ?_
  filter_upwards [chordLaw_ae_pos B.dim] with h hh
  refine integral_congr_ae ?_
  filter_upwards [rho_ae_pos] with r hr
  rw [power_integral]
  exact integral_congr_ae (ae_of_all _ fun ξ => congrArg (· * ‖ceP B.carrier ξ‖^2)
    (scale_kernel A hq ht hh hr (ceR e ξ)))

theorem fixed_bound (A B : Domain) (hq : 2 ≤ B.dim) {e : Euc B.dim} (he : ‖e‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    -B.deficit (√t) ≤
      errorAt A B.dim (fun l => ceB B.carrier e (convert A B.dim*l)) t := by
  obtain ⟨_,hi,hc⟩ := Drum.sharpCount_proof _ hq _ B.good.1 B.good.2.2 e he t ht
  have hw := weylConst_pos le_rfl B.dim
  have hp := mul_pos hw (Real.rpow_pos_of_pos ht ((B.dim:ℝ)/2))
  rw [← fixed_identity A B hq e ht]
  let g := fun ξ => mixed B.dim t (ceR e ξ ^ 2)
  have hg : Integrable g (power B) := mixed_integrable _ (by unfold ceR; fun_prop) _ _
  have hgm : Measurable g := by
    have hm : Measurable (fun z : Euc B.dim × (ℝ × ℝ) => multiplier t (ceR e z.1 ^ 2) z.2) := by
      unfold multiplier ceR
      fun_prop
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := scales B.dim)).measurable
  have hgb (ξ : Euc B.dim) : g ξ ≤ 5.5192 := by
    have hi' : Integrable (multiplier t (ceR e ξ^2)) (scales B.dim) :=
      multiplier_int measurable_const measurable_id t
    have hm := integral_mono hi' (integrable_const 1) (fun w => (multiplier_bounds _ _ w).2)
    apply hm.trans_eq
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, scales,
      ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, rho_univ,
      ENNReal.toReal_ofReal (by norm_num)]
  have hgn (ξ : Euc B.dim) : 0 ≤ g ξ :=
    integral_nonneg fun _ => (multiplier_bounds _ _ _).1
  have hI : Integrable (fun ξ => g ξ * ‖ceP B.carrier ξ‖^2) := by
    have hj := (cePlancherel B.good.1.measurableSet B.good.2.2).1
    refine (hj.const_mul 5.5192).mono' (hgm.aestronglyMeasurable.mul hj.aestronglyMeasurable)
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hgn _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hgb _) (sq_nonneg _)
  rw [power_integral]
  refine le_trans ?_ (integral_mono hi hI fun ξ => ?_)
  · rw [Domain.deficit, Real.sq_sqrt ht.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le,
      show (1:ℝ)/2 * B.dim = (B.dim:ℝ)/2 by ring, neg_sub, sub_le_iff_le_add,
      div_le_iff₀ hp]
    unfold countGap at hc
    rw [Real.sqrt_eq_rpow] at hc
    unfold Domain.size
    linarith only [hc]
  · have hn : 0 ≤ ceR e ξ := by unfold ceR; positivity
    have hh := weight_majorized hq ht (sq_nonneg (ceR e ξ))
    rw [weight,representative,Real.sqrt_sq hn] at hh
    rw [sharpWeight, dite_eq_left (by omega : 0 < B.dim-1)]
    have heq : (√t)⁻¹ • (EuclideanSpace.single ⟨0,by omega⟩ (ceR e ξ) : Euc (B.dim-1)) =
        EuclideanSpace.single ⟨0,by omega⟩ (ceR e ξ/√t) := by
      ext i
      by_cases h : i = ⟨0,by omega⟩ <;> simp [h,inv_mul_eq_div]
    rw [heq] at hh
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

theorem ceB_scale {q : ℕ} (S : Set (Euc q)) (e : Euc q) (l : ℝ)
    {k : ℝ} (hk : 0 < k) :
    ceB (dilateSet k S) e l = k^q * ceB S e (l/k) := by
  let g := fun ξ => ceK q (l/k * ceR e ξ) * ‖ceP S ξ‖^2
  have h := Measure.integral_comp_smul volume g k
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hk _)), smul_eq_mul] at h
  calc
    _ = (k^q)^2 * ∫ ξ : Euc q, g (k • ξ) := by
      rw [ceB, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only [g]
      rw [ceP_scale S hk,ceR_scale hk, ← mul_assoc (l/k) k, div_mul_cancel₀ _ hk.ne',
        norm_smul, Real.norm_eq_abs,abs_of_pos (pow_pos hk _)]
      ring
    _ = _ := by
      rw [h]
      change _ = k ^ q * ∫ ξ, g ξ
      field_simp

end Stacks.Moment
