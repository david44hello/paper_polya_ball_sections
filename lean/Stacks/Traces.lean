-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.EvenTests
public import Stacks.EvenWeak

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Stacks.Traces

open Stacks.Even

variable {R : ℝ} {T : (ℝ → ℝ) → ℝ} {f b u φ : ℝ → ℝ}

private theorem adj_zero (φ : ℝ → ℝ) : adj 0 φ = deriv φ := by
  ext x
  simp [adj]

private theorem ae_of_action (hf : LocallyIntegrable f volume) (hu : LocallyIntegrable u volume)
    (ha : ∀ φ, Test R φ → action f φ = action u φ) :
    ∀ᵐ x, x ∈ Ioo (-R) R → f x = u x := by
  have heq : ∀ᵐ x, x ∈ Ioo (-R) R → (f - u) x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.sub hu).locallyIntegrableOn _)
    intro φ hφ _ hs
    have ht : Test R φ := ⟨hφ, hs⟩
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub (ht.integrable hf) (ht.integrable hu), sub_eq_zero]
    exact ha φ ht
  filter_upwards [heq] with x hx h
  exact sub_eq_zero.mp (hx h)

private theorem test_integral (hr : 0 < R) (hφ : Test R φ) (u : ℝ → ℝ) :
    action u φ = ∫ x in (-R)..R, φ x * u x := by
  rw [action, intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    integral_Ioc_eq_integral_Ioo]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hφ.2 ht)), zero_mul]

private def prim (b : ℝ → ℝ) (x : ℝ) := ∫ y in (0 : ℝ)..x, b y

private theorem interval_int (hb : LocallyIntegrable b volume) (a c : ℝ) :
    IntervalIntegrable b volume a c :=
  (hb.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private theorem prim_continuous (hb : LocallyIntegrable b volume) : Continuous (prim b) :=
  intervalIntegral.continuous_primitive (interval_int hb) 0

private theorem prim_deriv (hb : Continuous b) (x : ℝ) : HasDerivAt (prim b) (b x) x :=
  intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
    (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt

/-- The primitive of a locally integrable function realizes its distributional
antiderivative, by absolute continuity on the test interval. -/
private theorem prim_action (hr : 0 < R) (hb : LocallyIntegrable b volume) (hφ : Test R φ) :
    action b φ = -action (prim b) (deriv φ) := by
  have hp : AbsolutelyContinuousOnInterval (prim b) (-R) R :=
    (interval_int hb _ _).absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by rw [uIcc_of_le (by linarith : -R ≤ R)]; exact ⟨by linarith, hr.le⟩)
  have ht : AbsolutelyContinuousOnInterval φ (-R) R :=
    (hφ.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have hleft : φ (-R) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl _) (hφ.2 h).1
  have hright : φ R = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl _) (hφ.2 h).2
  rw [test_integral hr hφ, test_integral hr hφ.deriv_test]
  calc
    _ = ∫ x in (-R)..R, φ x * deriv (prim b) x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hb] with x hx _
      rw [show deriv (prim b) x = b x from (hx 0).deriv]
    _ = _ := by rw [ht.integral_mul_deriv_eq_deriv_mul hp, hleft, hright]; ring

/-- The weak derivative determines the action up to an additive constant. -/
private theorem lift_action (hr : 0 < R) (hT : TestLinear R T) (hb : LocallyIntegrable b volume)
    (he : ∀ φ, Test R φ → T (deriv φ) = -action b φ) :
    ∃ d : ℝ, ∀ φ, Test R φ → T φ = action (fun x => prim b x + d) φ := by
  have hi : LocallyIntegrable (prim b) volume := (prim_continuous hb).locallyIntegrable
  have hz (φ : ℝ → ℝ) (hφ : Test R φ) : (T - action (prim b)) (adj 0 φ) = 0 := by
    rw [Pi.sub_apply, adj_zero, he φ hφ, prim_action hr hb hφ, neg_neg, sub_eq_zero]
  obtain ⟨d, hd'⟩ := (hT.sub (testLinear_action hi R)).first_order hr 0 hz
  refine ⟨d, fun φ hφ => ?_⟩
  have h := hd' φ hφ
  simp only [Pi.sub_apply, action, zero_mul, Real.exp_zero, mul_one] at h
  have hφi : Integrable φ volume := hφ.1.continuous.integrable_of_hasCompactSupport hφ.compact
  simp only [action, mul_add]
  rw [integral_add (hφ.integrable hi) (hφi.mul_const d), integral_mul_const]
  linarith

private theorem deriv_support (n : ℕ) (hs : tsupport φ ⊆ Iio R) :
    tsupport (iteratedDeriv n φ) ⊆ Iio R := by
  induction n with
  | zero => simpa using hs
  | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

/-- Invert the derivative on interior tests. At each step integration by parts records
one more left endpoint value, while all right endpoint values vanish. -/
private theorem solve (n : ℕ) (hr : 0 < R) (hT : TestLinear R T)
    (he : ∀ φ, Test R φ → T (iteratedDeriv n φ) = 0) :
    ∃ (u : ℝ → ℝ) (c : Fin n → ℝ), Continuous u ∧
      (∀ φ, Test R φ → T φ = action u φ) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Iio R →
        (∫ x in (-R)..R, u x * iteratedDeriv n φ x) =
          ∑ i, c i * iteratedDeriv i.val φ (-R) := by
  induction n generalizing T with
  | zero =>
    refine ⟨fun _ => 0, 0, continuous_const, fun φ hφ => ?_, fun φ _ _ => ?_⟩
    · simpa [action] using he φ hφ
    · simp
  | succ n ih =>
    have he' (φ : ℝ → ℝ) (hφ : Test R φ) : (T ∘ adj 0) (iteratedDeriv n φ) = 0 := by
      rw [Function.comp_apply, adj_zero, ← iteratedDeriv_succ, he φ hφ]
    obtain ⟨u, c, hu, ha, hc⟩ := ih (hT.comp_adj 0) he'
    simp only [Function.comp_apply, adj_zero] at ha
    obtain ⟨d, hv⟩ := lift_action hr hT (b := fun x => -u x) hu.neg.locallyIntegrable
      (fun φ hφ => by simp only [ha φ hφ, action, mul_neg, integral_neg, neg_neg])
    let v (x : ℝ) := prim (fun y => -u y) x + d
    have hd (x : ℝ) : HasDerivAt v (-u x) x := (prim_deriv hu.neg x).add_const d
    refine ⟨v, Fin.snoc c (-v (-R)), continuous_iff_continuousAt.mpr
      (fun x => (hd x).continuousAt), hv, fun φ hφ hs => ?_⟩
    have hz : iteratedDeriv n φ R = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl R) (deriv_support n hs h)
    have hdφ (x : ℝ) : HasDerivAt (iteratedDeriv n φ) (iteratedDeriv (n + 1) φ x) x := by
      rw [iteratedDeriv_succ]
      exact (hφ.differentiable_iteratedDeriv n (by simp) x).hasDerivAt
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u' := fun x => -u x) (v := iteratedDeriv n φ)
      (fun x _ => hd x) (fun x _ => hdφ x) (hu.neg.intervalIntegrable _ _)
      ((hφ.continuous_iteratedDeriv (n + 1) (by simp)).intervalIntegrable _ _)]
    simp only [hz, neg_mul, intervalIntegral.integral_neg, hc φ hφ hs,
      Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    ring

/-- If the order-`L` distributional derivative vanishes in the interior and `b`
vanishes on the left, testing below `R` depends only on the jet of order `L - 1`
at `-R`. The coefficients include the sign from differentiating the test. -/
theorem boundary {L : ℕ} (hL : 1 ≤ L) {R : ℝ} (hr : 0 < R) {b : ℝ → ℝ}
    (hb : LocallyIntegrable b volume) (hz : ∀ᵐ x, x < -R → b x = 0)
    (he : ∀ φ, Even.Test R φ → (∫ x, b x * iteratedDeriv L φ x) = 0) :
    ∃ c : Fin L → ℝ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Iio R →
      (∫ x, b x * iteratedDeriv L φ x) = ∑ i, c i * iteratedDeriv i.val φ (-R) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  have he' (φ : ℝ → ℝ) (hφ : Test R φ) : action b (iteratedDeriv (n + 1) φ) = 0 := by
    simpa only [action, mul_comm] using he φ hφ
  obtain ⟨u, c, hu, ha, hc⟩ := solve (n + 1) hr (testLinear_action hb R) he'
  have heq := ae_of_action hb hu.locallyIntegrable ha
  refine ⟨c, fun φ hφ _ hs => ?_⟩
  rw [← hc φ hφ hs, intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ x in Icc (-R) R, b x * iteratedDeriv (n + 1) φ x := by
      symm
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hz] with x hx hx'
      rcases lt_or_ge x (-R) with h | h
      · rw [hx h, zero_mul]
      · have hn : x ∉ tsupport (iteratedDeriv (n + 1) φ) :=
          fun ht => hx' ⟨h, le_of_lt (deriv_support (n + 1) hs ht)⟩
        rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
      apply integral_congr_ae
      apply (ae_restrict_iff' measurableSet_Ioo).mpr
      filter_upwards [heq] with x hx h
      rw [hx h]

/-- Choose one point where all the local formulas hold. Every other point in
this full-measure set shares a test interval with it. -/
private theorem global_prim (hf : LocallyIntegrable f volume) (hb : LocallyIntegrable b volume)
    (hd : WeakDerivative 1 f b) :
    ∃ d : ℝ, f =ᵐ[volume] fun x => prim b x + d := by
  have hloc (n : ℕ) : ∃ d : ℝ, ∀ᵐ x, |x| < (n : ℝ) + 1 → f x = prim b x + d := by
    have he (φ : ℝ → ℝ) (hφ : Test ((n : ℝ) + 1) φ) : action f (deriv φ) = -action b φ := by
      unfold action
      rw [hd φ hφ.1 hφ.compact, pow_one, iteratedDeriv_one, neg_one_mul, neg_neg]
    obtain ⟨d, ha⟩ := lift_action (by positivity) (testLinear_action hf _) hb he
    have hi : LocallyIntegrable (fun x => prim b x + d) volume :=
      ((prim_continuous hb).add continuous_const).locallyIntegrable
    refine ⟨d, ?_⟩
    filter_upwards [ae_of_action hf hi ha] with x hx h
    exact hx (abs_lt.mp h)
  choose d hd' using hloc
  have hall : ∀ᵐ x, ∀ n : ℕ, |x| < (n : ℝ) + 1 → f x = prim b x + d n :=
    ae_all_iff.mpr hd'
  obtain ⟨a, ha⟩ := hall.exists
  refine ⟨f a - prim b a, ?_⟩
  filter_upwards [hall] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (max |a| |x|)
  obtain ⟨ha', hx'⟩ := max_lt_iff.mp hn
  rw [ha n (by linarith), hx n (by linarith)]
  ring

private theorem shift_weak {a : ℝ → ℝ} {n : ℕ} (ha : WeakDerivative 1 f a)
    (hb : WeakDerivative (n + 1) f b) : WeakDerivative n a b := by
  intro φ hc hk
  have ht : ContDiff ℝ ∞ (iteratedDeriv n φ) ∧ HasCompactSupport (iteratedDeriv n φ) := by
    clear hb
    induction n with
    | zero => simpa using And.intro hc hk
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ⟨(contDiff_infty_iff_deriv.mp ih.1).2, ih.2.deriv⟩
  rw [hb φ hc hk, ha _ ht.1 ht.2, iteratedDeriv_one, iteratedDeriv_succ, pow_succ]
  ring

/-- Successively integrate continuous representatives of the lower-order weak
derivatives. Only the top-order primitive needs absolute continuity. -/
theorem representative {L : ℕ} (hL : 1 ≤ L) {f : ℝ → ℝ} (hf : Integrable f)
    (h : ∀ j ≤ L, ∃ b, MemLp b 2 volume ∧ Even.WeakDerivative j f b) :
    ∃ u : ℝ → ℝ, f =ᵐ[volume] u ∧ ∀ j < L, Continuous (iteratedDeriv j u) := by
  replace hf : LocallyIntegrable f volume := hf.locallyIntegrable
  induction L, hL using Nat.le_induction generalizing f with
  | base =>
    obtain ⟨b, hb, hd⟩ := h 1 le_rfl
    have hi := hb.locallyIntegrable (by norm_num)
    obtain ⟨d, he⟩ := global_prim hf hi hd
    refine ⟨_, he, fun j hj => ?_⟩
    rw [show j = 0 by omega, iteratedDeriv_zero]
    exact (prim_continuous hi).add continuous_const
  | succ n hn ih =>
    obtain ⟨a, ha, hd⟩ := h 1 (by omega)
    have hshift (j : ℕ) (hj : j ≤ n) : ∃ b, MemLp b 2 volume ∧ WeakDerivative j a b := by
      obtain ⟨b, hb, hdb⟩ := h (j + 1) (Nat.succ_le_succ hj)
      exact ⟨b, hb, shift_weak hd hdb⟩
    obtain ⟨v, hav, hv⟩ := ih hshift (ha.locallyIntegrable (by norm_num))
    have hc : Continuous v := by simpa using hv 0 hn
    have hdv : WeakDerivative 1 f v := by
      intro φ hφ hk
      rw [← hd φ hφ hk]
      apply integral_congr_ae
      filter_upwards [hav] with x hx
      rw [hx]
    obtain ⟨d, he⟩ := global_prim hf hc.locallyIntegrable hdv
    have hd' : deriv (fun x => prim v x + d) = v :=
      funext fun x => ((prim_deriv hc x).add_const d).deriv
    refine ⟨_, he, fun j hj => ?_⟩
    cases j with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (prim_continuous hc.locallyIntegrable).add continuous_const
    | succ j =>
      rw [iteratedDeriv_succ', hd']
      exact hv j (Nat.lt_of_succ_lt_succ hj)

end Stacks.Traces
