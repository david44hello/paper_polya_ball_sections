-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.CausalZero
public import Stacks.Fundamental
public import Stacks.LocalInverse
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution
namespace Stacks.Local
open Stacks.Causal
variable {R : ℝ} {L : ℕ} {b f g φ : ℝ → ℝ}


variable {j : ℕ}

def jet (R : ℝ) (L j : ℕ) (x : ℝ) := iteratedDeriv j (Odd.g L) (x+R)

theorem jet_cont (hj : j < L) {x : ℝ} (hx : -R < x) : ContinuousAt (jet R L j) x := by
  have h := Odd.continuousAt_iteratedDeriv_g hj (Nat.zero_lt_of_lt hj)
    (show 0 < x+R by linarith)
  rw [Nat.add_zero] at h
  exact h.comp (f := fun y : ℝ => y+R) (x := x) (by fun_prop)

theorem jet_deriv (hj : j+1 < L) {x : ℝ} (hx : -R < x) :
    HasDerivAt (jet R L j) (jet R L (j+1) x) x := by
  have hp : 0 < x+R := by linarith
  have hh := Odd.hasDerivAt_split_left hj (by omega : 0 < L) 1 (-1) hp
  have h : HasDerivAt (iteratedDeriv j (Odd.g L)) (iteratedDeriv (j+1) (Odd.g L) (x+R))
      (x+R) := by
    rw [Odd.iteratedDeriv_g_left hj hp]
    exact hh.congr_of_eventuallyEq ((eventually_gt_nhds hp).mono fun _ ht =>
      Odd.iteratedDeriv_g_left (by omega : j < L) ht)
  exact h.comp_add_const x R

theorem jet_product (hj : j < L) (h : Even.Test R φ) :
    Continuous (fun x => jet R L j x * φ x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact (jet_cont hj (h.2 hx).1).mul h.1.continuous.continuousAt
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
  have he : φ y = 0 := by_contra fun hn => hy (subset_tsupport φ hn)
  simp [he]

theorem jet_int (hj : j < L) (h : Even.Test R φ) :
    Integrable (fun x => jet R L j x * φ x) :=
  (jet_product hj h).integrable_of_hasCompactSupport h.compact.mul_left

theorem jet_by_parts (hj : j+1 < L) (h : Even.Test R φ) :
    (∫ x, jet R L j x * deriv φ x) = -(∫ x, jet R L (j+1) x * φ x) := by
  let F := fun x => jet R L j x * φ x
  have hd (x) : HasDerivAt F
      (jet R L (j+1) x * φ x + jet R L j x * deriv φ x) x := by
    by_cases hx : x ∈ tsupport φ
    · exact (jet_deriv hj (h.2 hx).1).mul ((contDiff_infty_iff_deriv.mp h.1).1 x).hasDerivAt
    have hz : φ =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      exact by_contra fun hn => hy (subset_tsupport φ hn)
    rw [hz.eq_of_nhds,hz.deriv_eq,deriv_const',mul_zero,mul_zero,add_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      (hz.mono fun y hy => show jet R L j y * φ y = 0 by rw [hy,mul_zero])
  have he : deriv F = fun x => jet R L (j+1) x * φ x + jet R L j x * deriv φ x :=
    funext fun x => (hd x).deriv
  have hc : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv,he]
    exact ⟨fun x => (hd x).differentiableAt,(jet_product hj h).add
      (jet_product (by omega : j < L) h.deriv_test)⟩
  have hk : HasCompactSupport F := h.compact.mul_left
  have h0 : F (-R) = 0 := by
    have hz : φ (-R) = 0 := by
      by_contra hn
      exact (lt_irrefl _) (h.2 (subset_tsupport φ hn)).1
    simp [F,hz]
  have hI := hk.integral_Ioi_deriv_eq hc (-R)
  have hall : (∫ x in Ioi (-R), deriv F x) = ∫ x, deriv F x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra hn
    exact hx (h.2 (tsupport_mul_subset_right (tsupport_deriv_subset (subset_tsupport _ hn)))).1
  rw [hall,h0,neg_zero,he,integral_add (jet_int hj h)
    (jet_int (by omega : j < L) h.deriv_test)] at hI
  linarith only [hI]

theorem backward_jet (hj : j < L) (h : Even.Test R φ) :
    iteratedDeriv j (backward R L φ) (-R) =
      (-1:ℝ)^j * ∫ x, jet R L j x * φ x := by
  induction j generalizing φ with
  | zero =>
    rw [iteratedDeriv_zero,backward_exact h L le_rfl,pow_zero,one_mul,
      ← integral_add_right_eq_self (fun t => Odd.g L t * φ (t + -R)) R]
    simp [jet]
  | succ j ih =>
    have ha := backward_deriv h (by omega : 1 ≤ L) 1
    rw [iteratedDeriv_one,iteratedDeriv_one] at ha
    rw [iteratedDeriv_succ',ha]
    rw [ih (by omega) h.deriv_test,jet_by_parts hj h,pow_succ]
    ring

end Stacks.Local
