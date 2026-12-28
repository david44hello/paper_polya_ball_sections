-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PairProbe
public import Stacks.ProfileIntegrals
public import Stacks.AngularPair
@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l m : ℕ} {R a : ℝ} {F G : ℂ → ℂ}


open Stacks.Pair
variable {c x : Euc n} {v z : Projection.H n}

def signal (v : Projection.H n) := 𝓕 (fun y => v y)

def Inside (c : Euc n) (R : ℝ) (v : Projection.H n) : Prop :=
  ∀ᵐ y ∂volume.restrict (ball c R)ᶜ, v y = 0

theorem Inside.integrable (hr : 0 < R) (h : Inside c R v) : Integrable (fun y => v y) := by
  have ht : IsFiniteVolOpen (ball c R) :=
    ⟨Metric.isOpen_ball,Metric.measure_ball_pos volume c hr,measure_ball_lt_top⟩
  have h2 := Projection.indicatorLp ht
  refine (h2.integrable_mul (Lp.memLp v)).congr ?_
  filter_upwards [(ae_restrict_iff' measurableSet_ball.compl).mp h] with y hy
  by_cases he : y ∈ ball c R
  · simp [Projection.indicatorU,he]
  · simp [Projection.indicatorU,hy he]

theorem Inside.continuous (hr : 0 < R) (h : Inside c R v) : Continuous (signal v) :=
  Projection.hatCont (h.integrable hr)

theorem Inside.transform (hr : 0 < R) (h : Inside c R v) :
    (fourierL2 n v : Euc n → ℂ) =ᵐ[volume] signal v :=
  Axial.fourier_raw (h.integrable hr) EventuallyEq.rfl

theorem inside_output (a : ℝ) (c : Euc n) (R : ℝ) (w : Projection.H n) :
    Inside c R (output (Metric.isOpen_ball (x := c) (ε := R)).measurableSet a w) := by
  rw [Inside,output_apply,ae_restrict_iff' measurableSet_ball.compl]
  filter_upwards [coeFn_indicatorL2 (ball c R) measurableSet_ball
    (ballFourierMultiplier n a (decode n w))] with x hx hx'
  rw [hx,indicator_of_notMem hx',zero_mul]

/-- A purely angular statement about Fourier transforms of pairs supported
on a ball. It contains no energy comparison or variational identity. -/
def Extraction (n : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ c : Euc n, ∀ R : ℝ, 0 < R → ∀ v z : Projection.H n,
    Ball.SupportedH1 (ball c R) v → v ≠ 0 → Inside c R z →
    ∃ (l : ℕ) (x : Euc n) (δ : ℂ) (F G : ℂ → ℂ),
      Match a c x δ l (signal v) (signal z) F G ∧
      Radial.Data (a*R) (n+2*l-1) F G ∧ ¬((∀ q, F q = 0) ∧ (∀ q, G q = 0))

/-- The analytic support assertion needed only for the two variation
profiles, even after multiplication by a homogeneous test polynomial. -/
def Waves (n : ℕ) : Prop :=
  ∀ a R : ℝ, 0 < a → 0 < R → ∀ (c x : Euc n) (l : ℕ) (F : ℂ → ℂ),
    Radial.Fast (a*R) F → Waveform a c x l F (ball c R)

/-- Alternative reduction of the ball estimate via a nonzero angular
moment of the actual stationary pair. -/
theorem estimate (hn : 1 ≤ n) (ext : Extraction n) (support : Waves n) : Ball.Estimate n := by
  apply Pair.estimate hn
  intro c R hr a u h
  let hs := (Metric.isOpen_ball (x := c) (ε := R)).measurableSet
  let v := decode n u
  let z := output hs a u
  have hv : Ball.SupportedH1 (ball c R) v := Pair.supp_iff.mp h.2.1
  have hv' : Inside c R v := hv.2
  have hz : Inside c R z := inside_output a c R u
  have hne : v ≠ 0 := by
    have ht := h.2.2.1
    rw [← norm_decode] at ht
    exact fun he => by rw [show decode n u = 0 from he,norm_zero] at ht; norm_num at ht
  obtain ⟨l,x,δ,F,G,hm,hd,hno⟩ := ext a h.1 c R hr v z hv hne hz
  have ha := mul_pos h.1 hr
  have he : (Projection.low u : Euc n → ℂ) =ᵐ[volume] signal v := by
    rw [← decoded]; exact hv'.transform hr
  refine hno (Radial.unique ha (by omega : 1 ≤ n+2*l) hd ?_)
  intro η hη
  obtain ⟨hf,hg⟩ := Radial.fast hη ha
  exact from_moments hn (hv'.continuous hr) (hz.continuous hr) hm hd.realF hd.realG
    (probe_zero h δ (im_variationF_real η) (im_variationG_real η)
      (support a R h.1 hr c x l _ hf) (support a R h.1 hr c x l _ hg) he (hz.transform hr))

end Stacks.Angular
