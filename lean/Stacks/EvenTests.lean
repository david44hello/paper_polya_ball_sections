-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Smooth tests and a first-order distributional equation -/

/-- Smooth on the line with support compactly contained in the bounded interval. -/
def Test (R : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Ioo (-R) R

/-- The test operator adjoint to r − D. -/
def adj (r : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := deriv φ x + r * φ x

variable {R : ℝ} {φ ψ : ℝ → ℝ}

theorem Test.compact (h : Test R φ) : HasCompactSupport φ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (h.2.trans Ioo_subset_Icc_self)

theorem Test.deriv_test (h : Test R φ) : Test R (deriv φ) :=
  ⟨(contDiff_infty_iff_deriv.mp h.1).2, tsupport_deriv_subset.trans h.2⟩

theorem Test.adj_test (h : Test R φ) (r : ℝ) : Test R (adj r φ) :=
  ⟨h.deriv_test.1.add (contDiff_const.mul h.1),
    (tsupport_add _ _).trans (union_subset h.deriv_test.2 (tsupport_mul_subset_right.trans h.2))⟩

theorem Test.sub_mul (h : Test R φ) (h' : Test R ψ) (c : ℝ) :
    Test R (fun x => φ x - c * ψ x) :=
  ⟨h.1.sub (contDiff_const.mul h'.1),
    (tsupport_sub _ _).trans (union_subset h.2 (tsupport_mul_subset_right.trans h'.2))⟩

theorem Test.integrable {u : ℝ → ℝ} (h : Test R φ) (hu : LocallyIntegrable u) :
    Integrable (fun x => φ x * u x) :=
  hu.integrable_smul_left_of_hasCompactSupport h.1.continuous h.compact

theorem Test.adj_sub_mul (h : Test R φ) (h' : Test R ψ) (r c : ℝ) :
    adj r (fun x => φ x - c * ψ x) = fun x => adj r φ x - c * adj r ψ x := by
  ext x
  have hd := (contDiff_infty_iff_deriv.mp h.1).1 x
  have hd' := (contDiff_infty_iff_deriv.mp h'.1).1 x
  rw [adj, deriv_fun_sub hd (hd'.const_mul c), deriv_const_mul c hd', adj, adj]
  ring

/-- A zero-mean test has a smooth primitive supported in the same interval. -/
theorem Test.primitive (hR : 0 < R) (h : Test R φ) (hz : (∫ x, φ x) = 0) :
    ∃ ψ : ℝ → ℝ, Test R ψ ∧ ∀ x, HasDerivAt ψ (φ x) x := by
  let K := insert (0 : ℝ) (tsupport φ)
  have hK : IsCompact K := IsCompact.insert (show IsCompact (tsupport φ) from h.compact) _
  have hsub : K ⊆ Ioo (-R) R := insert_subset (by exact ⟨by linarith, hR⟩) h.2
  obtain ⟨u, hu⟩ := hK.exists_isLeast (insert_nonempty _ _)
  obtain ⟨v, hv⟩ := hK.exists_isGreatest (insert_nonempty _ _)
  have huv : u ≤ v := hu.2 hv.1
  let ψ (x : ℝ) := ∫ y in u..x, φ y
  have hc := h.1.continuous
  have hd (x : ℝ) : HasDerivAt ψ (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨ψ, ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩, ?_⟩, hd⟩
  · rw [show deriv ψ = φ from funext fun x => (hd x).deriv]
    exact h.1
  have hzero (x : ℝ) (hx : x ∉ Icc u v) : ψ x = 0 := by
    unfold ψ
    rcases lt_or_ge x u with hxu | hxu
    · rw [intervalIntegral.integral_of_ge hxu.le, integral_Ioc_eq_integral_Ioo, neg_eq_zero]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      exact image_eq_zero_of_notMem_tsupport fun hy' =>
        hy.2.not_ge (hu.2 (mem_insert_of_mem _ hy'))
    · have hvx : v ≤ x := le_of_not_ge fun hxv => hx ⟨hxu, hxv⟩
      rw [intervalIntegral.integral_of_le hxu, ← integral_Icc_eq_integral_Ioc,
        setIntegral_eq_integral_of_forall_compl_eq_zero, hz]
      intro y hy
      exact image_eq_zero_of_notMem_tsupport fun hy' =>
        hy ⟨hu.2 (mem_insert_of_mem _ hy'), (hv.2 (mem_insert_of_mem _ hy')).trans hvx⟩
  have hsupport : tsupport ψ ⊆ Icc u v := closure_minimal
    (fun x hx => by_contra fun he => hx (hzero x he)) isClosed_Icc
  exact hsupport.trans (Icc_subset_Ioo (hsub hu.1).1 (hsub hv.1).2)

/-- The sole obstruction to solving (D+r)ψ = φ with compact support is the
exponential moment. -/
theorem Test.solve_adjoint (hR : 0 < R) (h : Test R φ) (r : ℝ)
    (hz : (∫ x, φ x * Real.exp (r * x)) = 0) :
    ∃ ψ : ℝ → ℝ, Test R ψ ∧ adj r ψ = φ := by
  have ht : Test R (fun x => φ x * Real.exp (r * x)) :=
    ⟨h.1.mul (by fun_prop), tsupport_mul_subset_left.trans h.2⟩
  obtain ⟨u, hu, hd⟩ := ht.primitive hR hz
  refine ⟨fun x => u x * Real.exp (-(r * x)),
    ⟨hu.1.mul (by fun_prop), tsupport_mul_subset_left.trans hu.2⟩, ?_⟩
  ext x
  have he := ((hd x).fun_mul ((hasDerivAt_id' x).const_mul r).neg.exp).deriv
  simp only [Pi.neg_apply, mul_one] at he
  rw [adj, he, Real.exp_neg]
  have := Real.exp_ne_zero (r * x)
  field_simp
  ring

/-- Linearity on test functions only. This permits composition with differential
operators without making any regularity assumption on intermediate distributions. -/
def TestLinear (R : ℝ) (T : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ φ ψ, Test R φ → Test R ψ → ∀ c : ℝ,
    T (fun x => φ x - c * ψ x) = T φ - c * T ψ

def action (u φ : ℝ → ℝ) : ℝ := ∫ x, φ x * u x

theorem testLinear_action {u : ℝ → ℝ} (hu : LocallyIntegrable u) (R : ℝ) :
    TestLinear R (action u) := by
  intro φ ψ hφ hψ c
  simp only [action, sub_mul, mul_assoc]
  rw [integral_sub (hφ.integrable hu) ((hψ.integrable hu).const_mul _), integral_const_mul]

variable {T S : (ℝ → ℝ) → ℝ}

theorem TestLinear.sub (h : TestLinear R T) (h' : TestLinear R S) : TestLinear R (T - S) := by
  intro φ ψ hφ hψ c
  simp only [Pi.sub_apply, h _ _ hφ hψ, h' _ _ hφ hψ]
  ring

theorem TestLinear.comp_adj (h : TestLinear R T) (r : ℝ) : TestLinear R (T ∘ adj r) := by
  intro φ ψ hφ hψ c
  simp only [Function.comp_apply, hφ.adj_sub_mul hψ, h _ _ (hφ.adj_test r) (hψ.adj_test r)]

/-- A distribution killed by r − D is a multiple of the exponential. -/
theorem TestLinear.first_order (hR : 0 < R) (hT : TestLinear R T) (r : ℝ)
    (h : ∀ φ, Test R φ → T (adj r φ) = 0) :
    ∃ c : ℝ, ∀ φ, Test R φ → T φ = c * action (fun x => Real.exp (r * x)) φ := by
  let L := action (fun x => Real.exp (r * x))
  have hL : TestLinear R L := testLinear_action (Continuous.locallyIntegrable (by fun_prop)) _
  have hker (φ : ℝ → ℝ) (hφ : Test R φ) (hz : L φ = 0) : T φ = 0 := by
    obtain ⟨ψ, hψ, he⟩ := hφ.solve_adjoint hR r hz
    exact he ▸ h ψ hψ
  by_cases h0 : ∀ ψ, Test R ψ → L ψ = 0
  · exact ⟨0, fun φ hφ => by rw [hker φ hφ (h0 φ hφ), zero_mul]⟩
  push Not at h0
  obtain ⟨ψ, hψ, hne⟩ := h0
  refine ⟨T ψ / L ψ, fun φ hφ => ?_⟩
  have hz := hker _ (hφ.sub_mul hψ (L φ / L ψ)) (by
    rw [hL _ _ hφ hψ, div_mul_cancel₀ _ hne, sub_self])
  rw [hT _ _ hφ hψ, sub_eq_zero] at hz
  change T φ = _ * L φ
  rw [hz]
  ring

end Stacks.Even
end
