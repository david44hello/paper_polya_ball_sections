-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenArcsine

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Integration by parts on the line and recovery of the compactly supported input -/

/-- The order n distributional derivative of a locally integrable function, expressed
by testing on the whole line. This convention includes the order zero identity. -/
def WeakDerivative (n : ℕ) (g b : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x * b x) = (-1 : ℝ) ^ n * ∫ x, iteratedDeriv n φ x * g x

/-- Essential support in the closed interval. -/
def Supported (R : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ᵐ x, x ∉ Icc (-R) R → g x = 0

variable {R : ℝ} {n : ℕ} {g b f : ℝ → ℝ}

theorem Supported.outside (hs : Supported R g) :
    ∀ᵐ x, x ∉ Ioo (-R) R → g x = 0 := by
  filter_upwards [hs, (Ioo_ae_eq_Icc :
    Ioo (-R) R =ᵐ[volume] Icc (-R) R)] with x hx he
  exact fun h => hx fun hc => h (he.mpr hc)

theorem Supported.global_zero (hs : Supported R g)
    (hz : ∀ᵐ x ∂volume.restrict (Ioo (-R) R), g x = 0) : ∀ᵐ x, g x = 0 := by
  filter_upwards [hs.outside, (ae_restrict_iff' measurableSet_Ioo).mp hz] with x hx hx'
  exact (em (x ∈ Ioo (-R) R)).elim hx' hx

theorem Supported.restrict_integral (hs : Supported R g) (φ : ℝ → ℝ) :
    (∫ x, φ x * g x) = ∫ x in Ioo (-R) R, φ x * g x := by
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hs.outside] with x hx h
  simp [hx h]

/-- A weak derivative represented by a locally integrable function retains the support
bound. The fundamental lemma is used on the open exterior of the closed interval. -/
theorem WeakDerivative.supported (hd : WeakDerivative n g b)
    (hs : Supported R g) (hb : LocallyIntegrable b) : Supported R b := by
  apply isClosed_Icc.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hb.locallyIntegrableOn _)
  intro φ hc hk ht
  have he : EqOn φ (fun _ => 0) (Ioo (-R) R) := by
    intro x hx
    by_contra h
    exact ht (subset_tsupport φ h) (Ioo_subset_Icc_self hx)
  simp only [smul_eq_mul, hd φ hc hk, hs.restrict_integral]
  suffices hz : (∫ x in Ioo (-R) R, iteratedDeriv n φ x * g x) = 0 by rw [hz, mul_zero]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [he.iteratedDeriv_of_isOpen isOpen_Ioo n hx]
  cases n <;> simp

/-- Cut off a polynomial outside the support interval to obtain a valid test. -/
theorem exists_monomial_test (hR : 0 < R) (j : ℕ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      EqOn φ (fun x => x ^ j) (Ioo (-R) R) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  refine ⟨fun x => χ x * x ^ j, χ.contDiff.mul (contDiff_id.pow j),
    χ.hasCompactSupport.mul_right (f' := fun x => x ^ j), ?_⟩
  intro x hx
  have he : χ x = 1 := χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr hx).le)
  simp [he]

/-- Integration by parts against cut-off monomials, with the exact falling
factorial and sign. No traces of g or its derivatives at the endpoints enter. -/
theorem WeakDerivative.moment_eq (hd : WeakDerivative n g b) (hR : 0 < R)
    (hs : Supported R g) (hb : LocallyIntegrable b) (j : ℕ) :
    moment (-R) R b j =
      (-1 : ℝ) ^ n * ((j.descFactorial n : ℝ) * moment (-R) R g (j - n)) := by
  obtain ⟨φ, hc, hk, he⟩ := exists_monomial_test hR j
  calc
    _ = ∫ x, φ x * b x := by
      rw [(hd.supported hs hb).restrict_integral]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ hx => congrArg (· * _) (he hx).symm
    _ = (-1 : ℝ) ^ n * ∫ x, iteratedDeriv n φ x * g x := hd φ hc hk
    _ = _ := by
      rw [hs.restrict_integral, moment]
      congr 1
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      rw [he.iteratedDeriv_of_isOpen isOpen_Ioo n hx, iteratedDeriv_pow, mul_assoc]

theorem WeakDerivative.initial (hd : WeakDerivative n g b) (hR : 0 < R)
    (hs : Supported R g) (hb : LocallyIntegrable b) :
    ∀ j < n, moment (-R) R b j = 0 := by
  intro j hj
  rw [hd.moment_eq hR hs hb, Nat.descFactorial_of_lt hj]
  simp

/-- The same calculation in higher degrees makes all moments of g recoverable
from those of b. -/
theorem WeakDerivative.recover (hd : WeakDerivative n g b) (hR : 0 < R)
    (hs : Supported R g) (hg : LocallyIntegrable g) (hb : LocallyIntegrable b)
    (hz : ∀ j, moment (-R) R b j = 0) : ∀ᵐ x, g x = 0 := by
  apply hs.global_zero
  apply ae_eq_zero_of_moments ((hg.integrableOn_isCompact isCompact_Icc).mono_set
    Ioo_subset_Icc_self)
  intro j
  have he := hz (j + n)
  rw [hd.moment_eq hR hs hb, Nat.add_sub_cancel] at he
  have hpos : 0 < ((j + n).descFactorial n : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Nat.le_add_left n j)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by simp))).resolve_left hpos.ne'

/-- Include both compact support steps, assuming only the interior profile and
its arcsine pairing with the weak derivative. -/
theorem vanish_of_weak_derivative (hR : 0 < R) {c : ℝ} {p : ℝ[X]}
    (hp : p.degree < n) (hg : LocallyIntegrable g) (hb : LocallyIntegrable b)
    (hs : Supported R g) (hd : WeakDerivative n g b) (he : MomentIdentity R (profile c p) b) :
    (∀ x ∈ Ioo (-R) R, profile c p x = 0) ∧ (∀ᵐ x, b x = 0) ∧ ∀ᵐ x, g x = 0 := by
  have hbi : IntegrableOn b (Ioo (-R) R) :=
    (hb.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨hh, hb0⟩ := vanish_of_moment_identity hR hp hbi (hd.initial hR hs hb) he
  exact ⟨hh, (hd.supported hs hb).global_zero hb0,
    hd.recover hR hs hg hb (he.all_moments hR hbi hh)⟩

/-- Reflection and exponential conjugation on the line. -/
def conjugateInput (f : ℝ → ℝ) (x : ℝ) := Real.exp x * f (-x)

theorem Supported.conjugateInput (hs : Supported R f) : Supported R (conjugateInput f) := by
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    hs] with x hx h
  have he : f (-x) = 0 := hx fun hn => h ⟨by linarith [hn.2], by linarith [hn.1]⟩
  simp [Stacks.Even.conjugateInput, he]

theorem ae_zero_of_conjugateInput (h : ∀ᵐ x, conjugateInput f x = 0) : ∀ᵐ x, f x = 0 := by
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    h] with x hx
  simpa [conjugateInput, Real.exp_ne_zero] using hx

end Stacks.Even
end
