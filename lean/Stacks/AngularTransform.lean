-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.AngularRealization

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l j : ℕ} {R a : ℝ} {c : Euc n} {v z : Projection.H n}


section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {g b : X → ℂ} {K : Set X}

def transform (μ : Measure X) (g b : X → ℂ) (w : ℂ) :=
  ∫ y, Complex.exp (w*b y) * g y ∂μ

structure CompactData (μ : Measure X) (K : Set X) (g : X → ℂ) : Prop where
  compact : IsCompact K
  int : Integrable g μ
  support : ∀ᵐ y ∂μ, y ∉ K → g y = 0

theorem CompactData.mul (h : CompactData μ K g) {p : X → ℂ} (hp : Continuous p) :
    CompactData μ K (fun x => p x * g x) := by
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨h.compact, (h.int.norm.const_mul C).mono'
    (hp.aestronglyMeasurable.mul h.int.aestronglyMeasurable) ?_,?_⟩
  · filter_upwards [h.support] with x hx
    by_cases he : x ∈ K
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC _ he) (norm_nonneg _)
    · simp [hx he]
  · filter_upwards [h.support] with x hx hn
    rw [hx hn,mul_zero]

theorem CompactData.deriv (h : CompactData μ K g) (hb : Continuous b) (w : ℂ) :
    HasDerivAt (transform μ g b) (transform μ (fun y => b y * g y) b w) w := by
  let F := fun z y => Complex.exp (z*b y) * g y
  let D := fun z y => Complex.exp (z*b y) * (b y * g y)
  have hi (z) : Integrable (F z) μ := (h.mul (by fun_prop)).int
  have hd : Integrable (D w) μ := ((h.mul hb).mul (by fun_prop)).int
  have hc : Continuous (fun p : ℂ × X => Complex.exp (p.1*b p.2)*b p.2) := by fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall w 1).prod h.compact).exists_bound_of_continuousOn
    hc.continuousOn
  have hh : ∀ᵐ x ∂μ, ∀ z ∈ closedBall w 1, ‖D z x‖ ≤ C * ‖g x‖ := by
    filter_upwards [h.support] with x hx z hz
    by_cases he : x ∈ K
    · unfold D
      rw [← mul_assoc,norm_mul]
      exact mul_le_mul_of_nonneg_right (hC (z,x) ⟨hz,he⟩) (norm_nonneg _)
    · simp [D,hx he]
  have he (x : X) (z : ℂ) : HasDerivAt (fun u => F u x) (D z x) z := by
    simpa only [F,D,one_mul,mul_assoc] using
      (((hasDerivAt_id' z).mul_const (b x)).cexp.mul_const (g x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Metric.closedBall_mem_nhds w zero_lt_one)
    (Eventually.of_forall fun z => (hi z).aestronglyMeasurable) (hi w) hd.aestronglyMeasurable
    hh (h.int.norm.const_mul C) (ae_of_all _ fun x z _ => he x z)).2

theorem CompactData.entire (h : CompactData μ K g) (hb : Continuous b) :
    Differentiable ℂ (transform μ g b) := fun w => (h.deriv hb w).differentiableAt

theorem CompactData.coefficient (h : CompactData μ K g) (hb : Continuous b) (j : ℕ) :
    iteratedDeriv j (transform μ g b) 0 = ∫ y, b y ^ j * g y ∂μ := by
  induction j generalizing g with
  | zero => simp [transform]
  | succ j ih =>
    rw [iteratedDeriv_succ',show _root_.deriv (transform μ g b) =
      transform μ (fun y => b y * g y) b from funext fun w => (h.deriv hb w).deriv,
      ih (h.mul hb)]
    simp only [pow_succ,mul_assoc]

theorem identically_zero {A : ℂ → ℂ} (h : Differentiable ℂ A)
    (hz : ∀ j, iteratedDeriv j A 0 = 0) (w : ℂ) : A w = 0 := by
  rw [← Complex.taylorSeries_eq_of_entire' 0 w h]
  simp [hz]

end

end Stacks.Angular
