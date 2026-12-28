-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxIntegral

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ENNReal

namespace Stacks.Boxes.Run
open Stretch Infimum
variable {d m p : ℕ} {K : Set (Euc p)} {f e : Euc p → ℝ} {R : Run d m p}

def Local (R : Run d m p) (f : Euc p → ℝ) (y : Euc p) :=
  ∀ ε : ℝ, 0 < ε → ∃ P : Band R f (fun _ => ε), y ∈ P.O

theorem absorb {y : Euc p} (h : R.Local f y) {δ : ℝ} (hd : 0 < δ)
    (he : ∀ z, δ ≤ e z) : ∃ P : Band R f e, y ∈ P.O := by
  obtain ⟨P,hP⟩ := h δ hd
  refine ⟨⟨P.O,P.X,P.Y,P.ho,P.hb,P.xo,P.xb,P.yo,P.yb,P.lower,P.upper,?_,?_⟩,hP⟩
  · exact fun z hz => (sub_le_sub_left (he z) _).trans (P.lo z hz)
  exact fun z hz => (P.hi z hz).trans (add_le_add le_rfl (he z))

structure Enclosure (R : Run d m p) (K : Set (Euc p)) (f : Euc p → ℝ) where
  X : Set (Euc m)
  xo : IsOpen X
  xb : Bornology.IsBounded X
  compact : IsCompact K
  include_all : ∀ᶠ j in atTop, R.V j ⊆ X ×ˢ K
  integral : Integrable f
  outside : ∀ z ∉ K, f z = 0
  bounded : ∀ z, 0 ≤ f z ∧ f z ≤ sectionSum p X R.h

namespace Enclosure
variable (H : Enclosure R K f)
include H

/-- Regular patches need only pointwise accuracy. All other heights are
handled together on a small open set with the full enclosing cross-section. -/
theorem bands (hl : ∀ᵐ y, R.Local f y) {ε : ℝ} (he : 0 < ε) :
    ∃ e : Euc p → ℝ, IntegrableOn e K ∧ (∫ y in K, e y) < ε ∧
      ∀ y ∈ K, ∃ P : Band R f e, y ∈ P.O := by
  classical
  let M := sectionSum p H.X R.h
  have hm : 0 ≤ M := sections_nonneg _ _ _
  have hv : 0 ≤ vol K := ENNReal.toReal_nonneg
  let δ := ε / (vol K + M + 1)
  have hd : 0 < δ := by unfold δ; positivity
  rw [ae_iff] at hl
  obtain ⟨W,hw,ho,hb⟩ := {z | ¬ R.Local f z}.exists_isOpen_lt_of_lt (μ := volume)
    (ENNReal.ofReal δ) (by rw [hl]; exact ENNReal.ofReal_pos.mpr hd)
  have hW : volume W < ⊤ := hb.trans ENNReal.ofReal_lt_top
  have hw' : vol W ≤ δ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb.le).trans_eq
    (ENNReal.toReal_ofReal hd.le)
  let e := fun z => δ + W.indicator (fun _ => M) z
  have i₁ : IntegrableOn (fun _ => δ) K := integrableOn_const H.compact.measure_lt_top.ne
  have i₂ : IntegrableOn (W.indicator (fun _ => M)) K :=
    ((integrable_indicator_iff ho.measurableSet).mpr (integrableOn_const hW.ne)).integrableOn
  refine ⟨e,i₁.add i₂,?_,?_⟩
  · unfold e
    rw [integral_add i₁ i₂,setIntegral_indicator ho.measurableSet,setIntegral_const,
      setIntegral_const,smul_eq_mul,smul_eq_mul]
    have hh : vol (K ∩ W) ≤ δ := (measureReal_mono inter_subset_right hW.ne).trans hw'
    have heq : δ * (vol K + M + 1) = ε := div_mul_cancel₀ _ (by positivity)
    change vol K * δ + vol (K ∩ W) * M < ε
    linarith [mul_le_mul_of_nonneg_right hh hm]
  intro y _
  by_cases h : R.Local f y
  · exact absorb h hd fun z => le_add_of_nonneg_right (indicator_nonneg (fun _ _ => hm) z)
  refine ⟨⟨W ∩ Metric.ball y 1,∅,H.X,ho.inter Metric.isOpen_ball,
    Metric.isBounded_ball.subset inter_subset_right,isOpen_empty,Bornology.isBounded_empty,
    H.xo,H.xb,Eventually.of_forall fun _ => by simp,?_,?_,?_⟩,
    hw h,Metric.mem_ball_self one_pos⟩
  · filter_upwards [H.include_all] with j hj
    exact fun z hz _ => (hj hz).1
  · intro z hz
    have hx := (H.bounded z).2
    change f z ≤ M at hx
    simp only [e,indicator_of_mem hz.1,sectionSum,rieszMean,ite_true,mul_zero]
    linarith
  intro z hz
  change M ≤ _
  rw [show e z = δ + M by simp [e,hz.1]]
  linarith [(H.bounded z).1]

theorem converge (hl : ∀ᵐ y, R.Local f y) :
    Tendsto R.seq atTop (𝓝 (∫ z, f z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨e,hi,he',h⟩ := H.bands hl he
  have hk : ∀ᶠ j in atTop, ∀ z ∈ R.V j, z.2 ∈ K :=
    H.include_all.mono fun _ hj _ hz => (hj hz).2
  have h₁ : (∫ z, f z) - ε < (∫ z in K, f z - e z) := by
    rw [integral_sub H.integral.integrableOn hi,
      setIntegral_eq_integral_of_forall_compl_eq_zero H.outside]
    exact sub_lt_sub_left he' _
  have h₂ : (∫ z in K, f z + e z) < (∫ z, f z) + ε := by
    rw [integral_add H.integral.integrableOn hi,
      setIntegral_eq_integral_of_forall_compl_eq_zero H.outside]
    exact add_lt_add_right he' _
  filter_upwards [bounds H.compact hk H.integral hi h h₁ h₂] with j hj
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hj.1,hj.2]

end Enclosure

theorem brackets {q : ℕ → ℝ} (hf : Integrable f)
    (ht : Tendsto q atTop (𝓝 (∫ z, f z))) : Nonempty (Brackets q f) := by
  refine ⟨⟨fun _ => f,fun _ => f,fun z => ‖f z‖,hf.norm,fun _ =>
    ⟨hf.aestronglyMeasurable,hf.aestronglyMeasurable⟩,
    fun _ => Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩,
    Eventually.of_forall fun _ => ⟨tendsto_const_nhds,tendsto_const_nhds⟩,?_⟩⟩
  intro _ ε he
  exact (ht.eventually_const_lt (sub_lt_self _ he)).and
      (ht.eventually_lt_const (lt_add_of_pos_right _ he)) |>.mono fun _ h => ⟨h.1.le,h.2.le⟩

end Stacks.Boxes.Run
