-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.CausalZero
public import Stacks.Fundamental
public import Stacks.LocalTranslate
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution
namespace Stacks.Local
open Stacks.Causal
variable {R : ℝ} {L : ℕ} {b f g φ : ℝ → ℝ}


/-- Only the part of the inverse kernel between 0 and 2R enters a test
supported in the interval. Truncation keeps the translated test compact. -/
def trunc (R : ℝ) (L : ℕ) (t : ℝ) :=
  (Icc (0:ℝ) (2*R)).indicator (Odd.g L) t

def backward (R : ℝ) (L : ℕ) (φ : ℝ → ℝ) :=
  Even.convolve (fun t => trunc R L (-t)) φ

theorem trunc_int (R : ℝ) (hl : 1 ≤ L) :
    LocallyIntegrable (fun t => trunc R L (-t)) :=
  (((Fundamental.g_locallyIntegrable hl).integrableOn_isCompact
    (isCompact_Icc (a := 0) (b := 2*R))).integrable_indicator measurableSet_Icc).comp_neg.locallyIntegrable

theorem backward_apply (R : ℝ) (L : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    backward R L φ x = ∫ t, trunc R L t * φ (t+x) := by
  rw [backward,Even.convolve_reflect]
  simp only [neg_neg,add_comm x,mul_comm (trunc _ _ _)]

theorem backward_exact (h : Even.Test R φ) (L : ℕ) {x : ℝ} (hx : -R ≤ x) :
    backward R L φ x = ∫ t, Odd.g L t * φ (t+x) := by
  rw [backward_apply]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Icc (0:ℝ) (2*R)
  · simp [trunc,ht]
  by_cases h0 : t ≤ 0
  · simp [trunc,ht,Fundamental.g_nonpos L t h0]
  have hz : φ (t+x) = 0 := by
    by_contra hn
    have hh := h.2 (subset_tsupport φ hn)
    exact ht ⟨by linarith,by linarith [hh.2]⟩
  simp [hz]

theorem backward_deriv (h : Even.Test R φ) (hl : 1 ≤ L) (j : ℕ) :
    iteratedDeriv j (backward R L φ) = backward R L (iteratedDeriv j φ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    exact Even.deriv_convolve (h.iterated j) (trunc_int R hl)

theorem backward_op (h : Even.Test R φ) (hl : 1 ≤ L) :
    op L (backward R L φ) = backward R L (op L φ) :=
  op_conv (trunc_int R hl) h L

theorem smaller (hr : 0 < R) (h : Even.Test R φ) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ Even.Test r φ := by
  have hk : IsCompact (insert (0:ℝ) (tsupport φ)) := h.compact.insert _
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn (insert_nonempty _ _) continuous_abs.continuousOn
  have hlt : |x| < R := by
    rcases hx with hx|hx
    · simpa [hx]
    · exact abs_lt.mpr (h.2 hx)
  obtain ⟨r,h1,h2⟩ := exists_between hlt
  exact ⟨r,(abs_nonneg _).trans_lt h1,h2,h.1,
    fun y hy => abs_lt.mp ((isMaxOn_iff.mp hm y (show y ∈ insert (0:ℝ) (tsupport φ) from
      Or.inr hy)).trans_lt h1)⟩

theorem backward_test (h : Even.Test R φ) (hr : 0 < R) (hl : 1 ≤ L) :
    ContDiff ℝ ∞ (backward R L φ) ∧ HasCompactSupport (backward R L φ) ∧
      tsupport (backward R L φ) ⊆ Iio R := by
  obtain ⟨r,hp,he,hs⟩ := smaller hr h
  have ht : tsupport (backward R L φ) ⊆ Icc (-r - 2*R) r := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    by_contra hn
    apply hx
    rw [backward_apply]
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun t => ?_
    change trunc R L t * φ (t+x) = 0
    by_cases ht : t ∈ Icc (0:ℝ) (2*R)
    · apply mul_eq_zero_of_right
      by_contra hne
      have hh := hs.2 (subset_tsupport φ hne)
      exact hn ⟨by linarith [hh.1,ht.2],by linarith [hh.2,ht.1]⟩
    · simp [trunc,ht]
  exact ⟨h.compact.contDiff_convolution_right (n := ⊤) _ (trunc_int R hl) h.1,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ht,fun _ hx => (ht hx).2.trans_lt he⟩

end Stacks.Local
