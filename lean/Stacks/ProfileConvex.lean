-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.ProfileMany

@[expose] public section

noncomputable section
namespace Stacks.Profile

open Drum hiding cap
open MeasureTheory Set Stretch

variable {m : ℕ} {U : Stretch.Domain m} {g : ℝ → ℝ} {a b E : ℝ}

/-- Order one in momentum coordinates, for any finite list of modes. -/
theorem strict_first (hm : 0 < m) (hu : IsBoundedPosOpen U) (S : Finset ℕ) (hE : 0 < E) :
    Integrable (fun ξ : Euc m => max (E - kinetic ξ) 0) ∧
    (∑ i ∈ S, max (E - dirichletEig0 U i) 0) <
      cap U * ∫ ξ : Euc m, max (E - kinetic ξ) 0 := by
  have hr := Real.sqrt_pos.mpr hE
  obtain ⟨hi, he⟩ := power_integral m (p := 2) (by decide) _ hr
  have h := strict_many hm (le_refl 2) hu hr
  have e : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  simp only [sectionSum, phase, powerWeight, e, Real.rpow_one, Real.sq_sqrt hE.le] at hi he h
  refine ⟨hi, ?_⟩
  have hs : (∑ i ∈ S, max (E - dirichletEig0 U i) 0) ≤ rieszMean 1 U E := by
    let T := (discrete hm U hu E).toFinset
    rw [rieszMean, ite_eq_right (nonempty_of_measure_ne_zero hu.2.2.ne').ne_empty,
      tsum_eq_sum (s := S ∪ T)]
    · simp only [Real.rpow_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun _ _ _ => le_max_right _ _
    · intro i hi'
      have hl : E ≤ dirichletEig0 U i := le_of_not_gt fun hlt =>
        hi' (Finset.mem_union_right _ (Finite.mem_toFinset _ |>.mpr hlt.le))
      rw [Real.rpow_one, max_eq_right (sub_nonpos.mpr hl)]
  apply hs.trans_lt
  apply lt_of_mul_lt_mul_left _ (c_pos 2).le
  refine h.trans_eq ?_
  rw [mul_left_comm, he, cap]
  have := Real.pi_pos
  field_simp

/-- A supporting line at a positive argument where the weight is
positive has strictly negative slope if the weight eventually vanishes. -/
theorem supporting_line (hc : ConvexOn ℝ (Ici 0) g)
    (hz : ∃ z, ∀ t ≥ z, g t = 0) (ha : 0 < a) (hg : 0 < g a) :
    ∃ b E : ℝ, 0 < b ∧ a < E ∧ b * (E - a) = g a ∧
      ∀ t ≥ 0, b * (E - t) ≤ g t := by
  let s := derivWithin g (Ioi a) a
  have hai : a ∈ interior (Ici (0 : ℝ)) := by rwa [interior_Ici, mem_Ioi]
  have hl (t : ℝ) (ht : 0 ≤ t) : g a + s * (t - a) ≤ g t := by
    rcases lt_trichotomy a t with h | rfl | h
    · have h' : s ≤ slope g a t := hc.rightDeriv_le_slope_of_mem_interior hai ht h
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at h'
      linarith
    · simp
    · have h' : slope g t a ≤ s := (hc.slope_le_leftDeriv_of_mem_interior ht hai h).trans
        (hc.leftDeriv_le_rightDeriv_of_mem_interior hai)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at h'
      linarith
  have hs : s < 0 := by
    obtain ⟨z, hz⟩ := hz
    have h := hl (max a z) (ha.le.trans (le_max_left _ _))
    rw [hz _ (le_max_right _ _)] at h
    exact lt_of_not_ge fun hn => (add_pos_of_pos_of_nonneg hg
      (mul_nonneg hn (sub_nonneg.mpr (le_max_left a z)))).not_ge h
  refine ⟨-s, g a / (-s) + a, neg_pos.mpr hs,
    lt_add_of_pos_left _ (div_pos hg (neg_pos.mpr hs)), ?_, ?_⟩
  · rw [add_sub_cancel_right, mul_div_cancel₀ _ (neg_ne_zero.mpr hs.ne)]
  · intro t ht
    rw [mul_sub, mul_add, mul_div_cancel₀ _ (neg_ne_zero.mpr hs.ne)]
    linarith [hl t ht]

/-- Subtract the supporting line on the left of contact and continue by
zero on the right. The difference decreases up to its minimum at a. -/
theorem convex_remainder (hc : ConvexOn ℝ (Ici 0) g) (ha : 0 < a) (hb : 0 < b)
    (he : b * (E - a) = g a) (hl : ∀ t ≥ 0, b * (E - t) ≤ g t) :
    ConvexOn ℝ (Ici 0) (fun t => g (min t a) - b * (E - min t a)) := by
  let f := fun t => g t - b * (E - t)
  have hf : ConvexOn ℝ (Ici 0) f :=
    hc.sub (((concaveOn_const E (convex_Ici _)).sub (convexOn_id (convex_Ici _))).smul hb.le)
  have ha' : f a = 0 := sub_eq_zero.mpr he.symm
  have hm : ConcaveOn ℝ (Ici 0) (fun t => min t a) :=
    (concaveOn_id (convex_Ici _)).inf (concaveOn_const a (convex_Ici _))
  have hset : (fun t => min t a) '' Ici 0 = Icc 0 a := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨le_min hx ha.le, min_le_right _ _⟩
    · exact fun ht => ⟨t, ht.1, min_eq_left ht.2⟩
  have hanti : AntitoneOn f (Icc 0 a) := by
    intro x hx y hy hxy
    have hn : f a ≤ f y := ha' ▸ sub_nonneg.mpr (hl y hy.1)
    rcases hy.2.eq_or_lt with rfl | hy'
    · rw [ha']
      exact sub_nonneg.mpr (hl _ hx.1)
    exact hf.le_left_of_right_le'' hx.1 ha.le hxy hy' hn
  have hf' := hf.subset (show Icc 0 a ⊆ Ici 0 from fun _ h => h.1) (convex_Icc _ _)
  rw [← hset] at hf' hanti
  exact hf'.comp_concaveOn hm hanti

/-- A scalar weight on nonnegative energies with a finite upper cutoff. -/
structure ConvexWeight (g : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Ici 0) g
  cont : ContinuousOn g (Ici 0)
  nonneg : ∀ t ≥ 0, 0 ≤ g t
  cutoff : ∃ z, ∀ t ≥ z, g t = 0

theorem ConvexWeight.continuous (hg : ConvexWeight g) (m : ℕ) :
    Continuous (fun ξ : Euc m => g (kinetic ξ)) :=
  hg.cont.comp_continuous (by unfold kinetic; fun_prop) fun _ => sq_nonneg _

theorem ConvexWeight.integrable (hg : ConvexWeight g) (m : ℕ) :
    Integrable (fun ξ : Euc m => g (kinetic ξ)) := by
  apply (hg.continuous m).integrable_of_hasCompactSupport
  obtain ⟨z, hz⟩ := hg.cutoff
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc m) (√z))
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Real.lt_sqrt (norm_nonneg _)).mpr (lt_of_not_ge fun h => hξ (hz _ h)) |>.le

/-- Split off a positive multiple of the first Riesz weight. The resulting
minorant agrees with the original at every energy up through contact. -/
theorem ConvexWeight.split (hg : ConvexWeight g) (ha : 0 < a) (hga : 0 < g a) :
    ∃ (f : ℝ → ℝ) (b E : ℝ), ConvexWeight f ∧ 0 < b ∧ 0 < E ∧ f a = 0 ∧
      (∀ t, t ≤ a → g t = f t + b * max (E - t) 0) ∧
      ∀ t ≥ 0, f t + b * max (E - t) 0 ≤ g t := by
  obtain ⟨b, E, hb, he, heq, hl⟩ := supporting_line hg.convex hg.cutoff ha hga
  let f := fun t => g (min t a) - b * (E - min t a)
  have hz (t : ℝ) (ht : a ≤ t) : f t = 0 := by
    unfold f
    rw [min_eq_right ht, heq, sub_self]
  have hleft (t : ℝ) (ht : t ≤ a) : g t = f t + b * max (E - t) 0 := by
    unfold f
    rw [min_eq_left ht, max_eq_left (sub_nonneg.mpr (ht.trans he.le)), sub_add_cancel]
  refine ⟨f, b, E, ⟨convex_remainder hg.convex ha hb heq hl, ?_, ?_, a, hz⟩,
    hb, ha.trans he, hz a le_rfl, hleft, ?_⟩
  · have hmin : ContinuousOn (fun t => min t a) (Ici (0 : ℝ)) := by fun_prop
    exact (hg.cont.comp' hmin (fun _ ht => le_min ht ha.le)).sub
      (continuousOn_const.mul (continuousOn_const.sub hmin))
  · exact fun t ht => sub_nonneg.mpr (hl _ (le_min ht ha.le))
  · intro t ht
    rcases le_total t a with h | h
    · exact (hleft t h).ge
    rw [hz t h, zero_add, mul_max_of_nonneg _ _ hb.le, mul_zero]
    exact max_le (hl t ht) (hg.nonneg t ht)

/-- At the largest sampled eigenvalue, either the weight already vanishes
or splitting off one first-order Riesz weight makes it vanish. The rest of
the comparison thus uses one fewer mode, including for repeated eigenvalues. -/
theorem strict_of_sum_pos (hm : 0 < m) (hu : IsBoundedPosOpen U)
    (S : Finset ℕ) (hg : ConvexWeight g)
    (hs : 0 < ∑ i ∈ S, g (dirichletEig0 U i)) :
    (∑ i ∈ S, g (dirichletEig0 U i)) < cap U * ∫ ξ : Euc m, g (kinetic ξ) := by
  have hcap : 0 < cap U := div_pos (vol_pos hu) (by positivity)
  induction S using Finset.induction_on_max_value (dirichletEig0 U) generalizing g with
  | empty => simp at hs
  | insert j S hj hmax ih =>
    have ha := positive_spectrum hm U hu j
    rcases (hg.nonneg _ ha.le).eq_or_lt with hzero | hpos
    · rw [Finset.sum_insert hj, ← hzero, zero_add] at hs ⊢
      exact ih hg hs
    obtain ⟨f, b, E, hf, hb, he, hz, heq, hle⟩ := hg.split ha hpos
    have hrest : (∑ i ∈ S, f (dirichletEig0 U i)) ≤
        cap U * ∫ ξ : Euc m, f (kinetic ξ) := by
      rcases le_or_gt (∑ i ∈ S, f (dirichletEig0 U i)) 0 with h | h
      · exact h.trans (mul_nonneg hcap.le (integral_nonneg fun _ => hf.nonneg _ (sq_nonneg _)))
      exact (ih hf h).le
    have hsum : (∑ i ∈ insert j S, g (dirichletEig0 U i)) =
        (∑ i ∈ S, f (dirichletEig0 U i)) +
          b * ∑ i ∈ insert j S, max (E - dirichletEig0 U i) 0 := by
      have eq : (∑ i ∈ insert j S, f (dirichletEig0 U i)) =
          ∑ i ∈ S, f (dirichletEig0 U i) := by rw [Finset.sum_insert hj, hz, zero_add]
      rw [← eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => heq _ ?_
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_rfl
      exact hmax i hi
    obtain ⟨hi, hstrict⟩ := strict_first hm hu (insert j S) he
    rw [hsum]
    refine (add_lt_add_of_le_of_lt hrest (mul_lt_mul_of_pos_left hstrict hb)).trans_le ?_
    rw [mul_left_comm b, ← mul_add, ← integral_const_mul, ← integral_add
      (hf.integrable m) (hi.const_mul b)]
    exact mul_le_mul_of_nonneg_left (integral_mono
      ((hf.integrable m).add (hi.const_mul b)) (hg.integrable m)
      (fun _ => hle _ (sq_nonneg _))) hcap.le

/-- Strict convex-weight comparison from the first Riesz mean. A weight
positive at zero has positive phase integral even when no mode contributes. -/
theorem strict_convex (hm : 0 < m) (hu : IsBoundedPosOpen U)
    (S : Finset ℕ) (hg : ConvexWeight g) (hzero : 0 < g 0) :
    (∑ i ∈ S, g (dirichletEig0 U i)) < cap U * ∫ ξ : Euc m, g (kinetic ξ) := by
  rcases le_or_gt (∑ i ∈ S, g (dirichletEig0 U i)) 0 with hs | hs
  · refine hs.trans_lt (mul_pos (div_pos (vol_pos hu) (by positivity)) ?_)
    apply integral_pos_of_integrable_nonneg_ne_zero (x := 0) (hg.continuous m)
      (hg.integrable m) (fun _ => hg.nonneg _ (sq_nonneg _))
    simpa [kinetic] using hzero.ne'
  exact strict_of_sum_pos hm hu S hg hs

end Stacks.Profile
end
