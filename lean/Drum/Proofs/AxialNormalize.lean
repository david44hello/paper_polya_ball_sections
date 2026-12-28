-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialModel

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical
namespace Axial

variable {d : ℕ} {U : Set (Euc d)} {e : Euc d} {E r : ℝ}

theorem ball_split (R : Direction d) : unitBallVol d = 2 * J (d-1) := by
  let f := (Metric.ball (0:Euc d) 1).indicator (fun _ => (1:ℝ))
  have hi : Integrable f :=
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne).integrable_indicator
      measurableSet_ball
  have hp : Integrable (fun x => f (coords R x)) (volume.prod volume) :=
    ((coords_mp R).integrable_comp_emb (coords R).toHomeomorph.measurableEmbedding).mpr hi
  have he : unitBallVol d = ∫ x, f x := by
    unfold unitBallVol f
    rw [integral_indicator measurableSet_ball,setIntegral_const,Measure.real,smul_eq_mul,mul_one]
  rw [he,← (coords_mp R).integral_comp (coords R).toHomeomorph.measurableEmbedding f,
    integral_prod_symm _ hp,J,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  let a := √(1 - ‖z‖^2)
  have heq (s : ℝ) : coords R (s,z) ∈ Metric.ball (0:Euc d) 1 ↔ s ∈ Ioo (-a) a := by
    rw [Metric.mem_ball,dist_zero_right,Set.mem_Ioo,← abs_lt,Real.lt_sqrt (abs_nonneg _),sq_abs]
    constructor <;> intro h <;> nlinarith [coords_norm R s z,norm_nonneg (coords R (s,z))]
  have hc : (fun s : ℝ => f (coords R (s,z))) = (Ioo (-a) a).indicator (fun _ => (1:ℝ)) :=
    funext fun s => by simp only [f,indicator,heq]
  dsimp only
  rw [hc,integral_indicator measurableSet_Ioo,setIntegral_const,Real.volume_real_Ioo,
    max_eq_left (by unfold a; linarith [Real.sqrt_nonneg (1-‖z‖^2)] : 0 ≤ a- -a),smul_eq_mul]
  unfold a; ring

theorem weyl_ball (hd : 2 ≤ d) : unitBallVol d = (2*π)^d * weylConst 0 d := by
  have : NeZero d := ⟨by omega⟩
  have hg : 0 < Real.Gamma ((d:ℝ)/2+1) := Real.Gamma_pos_of_pos (by positivity)
  unfold unitBallVol weylConst
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity),add_zero,Real.Gamma_one, add_comm 1 ((d:ℝ)/2)]
  have hc : (4*π)^((d:ℝ)/2) = (2*√π)^d := by
    rw [show (d:ℝ)/2 = (1:ℝ)/2*d by ring,Real.rpow_mul (by positivity), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num)]
    norm_num
  rw [hc, mul_pow, mul_pow]
  have hp : π^d = (√π)^d * (√π)^d := by
    rw [← mul_pow,← sq,Real.sq_sqrt Real.pi_pos.le]
  rw [hp]
  field_simp

theorem norm_constant (hd : 2 ≤ d) (R : Direction d) :
    J (d-1) = π * weylConst 0 d * (2*π)^(d-1) := by
  have h := (ball_split R).symm.trans (weyl_ball hd)
  rw [show (2*π)^d = (2*π)^(d-1)*(2*π) by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]] at h
  linarith

theorem ceI_rotate {m : ℕ} (R : Euc m ≃ₗᵢ[ℝ] Euc m) (z : Euc m)
    (s : Set (Euc m)) (hs : MeasurableSet s) (he : ∀ p, R p ∈ s ↔ p ∈ s) :
    ceI (R z) s = ceI z s := by
  rw [ceI_eq,ceI_eq,← integral_indicator hs,← integral_indicator hs]
  conv_lhs => rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Set.indicator,he,diff,radial,← map_add,R.norm_map]

theorem normalized (hd : 2 ≤ d) (z : Plane d) :
    sharpWeight d ‖z‖ = Stacks.Chord.W z / J (d-1) := by
  have h : 0 < d-1 := by omega
  rw [sharpWeight, dite_eq_left h]
  exact congrArg (fun t => t / J (d-1)) (Stacks.Chord.W_isRadial (by simp))

theorem costI_int {m : ℕ} (hm : 1 ≤ m) {S : Set (Euc m)}
    (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (A : Set (Euc m)) :
    Integrable (fun ξ => ceI ((2*π) • ξ) A * ‖ceP S ξ‖^2) := by
  have hi := (cePlancherel ho.measurableSet hb.measure_lt_top).1
  have hc : Continuous (fun ξ : Euc m => ceI ((2*π) • ξ) A) :=
    (ceI_cont hm A).comp (by fun_prop)
  refine (hi.const_mul (cap m)).mono'
    (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  obtain ⟨h1,h2⟩ := ceI_bounds hm ((2*π) • ξ) A
  rw [Real.norm_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

theorem costI_zero_int {m : ℕ} (hm : 1 ≤ m) {S : Set (Euc m)}
    (ho : IsOpen S) (hb : Bornology.IsBounded S) :
    Integrable (fun ξ => Stacks.Chord.Izero ((2*π) • ξ) * ‖ceP S ξ‖^2) := by
  have hi : Integrable (fun ξ => ceMinus ((2*π) • ξ) * ‖ceP S ξ‖^2) := costI_int hm ho hb _
  have hc : Continuous (fun ξ : Euc m => Stacks.Chord.Izero ((2*π) • ξ)) :=
    (Stacks.WeightFacts.zero_cont hm).comp (by fun_prop)
  refine hi.mono' (hc.aestronglyMeasurable.mul
    (cePlancherel ho.measurableSet hb.measure_lt_top).1.aestronglyMeasurable)
    (ae_of_all _ fun ξ => ?_)
  have hn : 0 ≤ Stacks.Chord.Izero ((2*π) • ξ) := integral_nonneg fun _ => Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hn (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (Stacks.WeightFacts.zero_le_minus hm _) (sq_nonneg _)

theorem costI_expand {m : ℕ} (hm : 1 ≤ m) {S : Set (Euc m)}
    (ho : IsOpen S) (hb : Bornology.IsBounded S) :
    costI S Stacks.Chord.W = 5/2 * costI S ceMinus - 3/2 * costI S Stacks.Chord.Izero +
      5*π/(3*√2) * costI S cePlus := by
  have hi : Integrable (fun ξ => ceMinus ((2*π) • ξ) * ‖ceP S ξ‖^2) := costI_int hm ho hb _
  have hj : Integrable (fun ξ => cePlus ((2*π) • ξ) * ‖ceP S ξ‖^2) := costI_int hm ho hb _
  have hz := costI_zero_int hm ho hb
  have he (z : Euc m) : Stacks.Chord.W z = 5/2*ceMinus z - 3/2*Stacks.Chord.Izero z +
      5*π/(3*√2)*cePlus z := rfl
  unfold costI
  simp_rw [he,add_mul,sub_mul,mul_assoc]
  have hl : Integrable (fun ξ => 5/2 * (ceMinus ((2*π) • ξ) * ‖ceP S ξ‖^2) -
      3/2 * (Stacks.Chord.Izero ((2*π) • ξ) * ‖ceP S ξ‖^2)) :=
    (hi.const_mul _).sub (hz.const_mul _)
  rw [integral_add hl (hj.const_mul _),
    integral_sub (hi.const_mul _) (hz.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul]
  ring

theorem density_normalized (hd : 2 ≤ d) (R : Direction d) {S : Set (Plane d)}
    (_ho : IsOpen S) (_hb : Bornology.IsBounded S) :
    density d S = π * weylConst 0 d *
      (vol S + ∫ z, sharpWeight d (2*π*‖z‖) * ‖ceP S z‖^2) := by
  have hw := weylConst_pos (le_refl (0:ℝ)) d
  rw [density,mul_add]
  apply congrArg (π * weylConst 0 d * vol S + ·)
  rw [costI, ← integral_div, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have he : sharpWeight d (2*π*‖ξ‖) = Stacks.Chord.W ((2*π) • ξ) / J (d-1) := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*π)] using
      normalized hd ((2*π) • ξ)
  dsimp only
  rw [he,norm_constant hd R]
  field_simp

end Axial
end Drum
end
