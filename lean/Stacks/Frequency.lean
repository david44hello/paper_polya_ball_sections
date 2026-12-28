-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Mix
public import Stacks.Ball

@[expose] public noncomputable section
open MeasureTheory Real Set Drum Stacks.Scalar
open scoped ENNReal
namespace Stacks.Moment
open Stationary

/-- Fourier transform of the indicator of B in the unitary L² model.
Mathlib frequencies are converted to angular frequencies in the multipliers. -/
def transform (B : Domain) : L2Euc B.dim :=
  fourierL2 _ ((memLp_indicator_const 2 B.good.1.measurableSet.nullMeasurableSet (1:ℂ)
    (Or.inr B.good.2.2.ne)).toLp _)

def power (B : Domain) : Measure (Euc B.dim) :=
  volume.withDensity (fun ξ => ENNReal.ofReal (‖(transform B : Euc B.dim → ℂ) ξ‖^2))

instance (B : Domain) : IsFiniteMeasure (power B) :=
  isFiniteMeasure_withDensity_ofReal (integrable_norm_sq_L2Euc (transform B)).hasFiniteIntegral

def radial (q : ℕ) (ξ : Euc q) : ℝ := ‖(2 * π) • ξ‖ ^ 2

def component {q : ℕ} (i : Fin q) (ξ : Euc q) : ℝ := (2 * π * ξ i) ^ 2

def perpendicular {q : ℕ} (i : Fin q) (ξ : Euc q) := radial q ξ - component i ξ

theorem radial_sum {q : ℕ} (ξ : Euc q) :
    radial q ξ = ∑ i, component i ξ := by
  unfold radial
  rw [EuclideanSpace.norm_sq_eq]
  simp [component, Real.norm_eq_abs, mul_pow]

theorem perp_nn {q : ℕ} (i : Fin q) (ξ : Euc q) : 0 ≤ perpendicular i ξ := by
  unfold perpendicular
  rw [radial_sum]
  exact sub_nonneg.mpr (Finset.single_le_sum (f := fun j => component j ξ)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

def isotropic (A B : Domain) (l : ℝ) : ℝ :=
  ∫ ξ, (d A B.dim/12*l^2*radial B.dim ξ) /
    (1 + d A B.dim/12*l^2*radial B.dim ξ) ∂power B

theorem isotropic_nn (A B : Domain) (l : ℝ) : 0 ≤ isotropic A B l := by
  apply integral_nonneg
  intro ξ
  have := dim_pos A B.dim
  unfold radial
  positivity

def avgSquare (q : ℕ) (ξ : Euc q) := ((q:ℝ)-1) * radial q ξ / q

theorem mixed_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : Measurable g) (q : ℕ) (t : ℝ) :
    Integrable (fun ξ => mixed q t (g ξ)) μ := by
  have hI : Integrable (fun z : α × (ℝ × ℝ) => multiplier t (g z.1) z.2)
      (μ.prod (scales q)) :=
    multiplier_int (hg.comp measurable_fst) measurable_snd t
  exact hI.integral_prod_left

/-- Average the fixed-axis inequality before interchanging the two positive
mixture scales with frequency. -/
theorem projection_average (B : Domain) (hq : 2 ≤ B.dim) {t C : ℝ} (ht : 0 < t)
    (hb : ∀ i : Fin B.dim, C ≤ ∫ ξ, mixed B.dim t (perpendicular i ξ) ∂power B) :
    C ≤ ∫ ξ, mixed B.dim t (avgSquare B.dim ξ) ∂power B := by
  have hp : 0 < (B.dim:ℝ) := by exact_mod_cast B.hd
  have hi (i : Fin B.dim) : Integrable (fun ξ => mixed B.dim t (perpendicular i ξ)) (power B) :=
    mixed_integrable _ (by unfold perpendicular radial component; fun_prop) _ _
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  apply ((le_div_iff₀' hp).mpr hle).trans
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_div]
  refine integral_mono ((integrable_finsetSum _ (fun i _ => hi i)).div_const _)
    (mixed_integrable _ (by unfold avgSquare radial; fun_prop) _ _) fun ξ => ?_
  simp only [perpendicular, avgSquare, radial_sum]
  exact projection_mixed hq ht (fun i => component i ξ) (fun _ => sq_nonneg _)

/-- Exact substitution of the two scale parameters. -/
theorem ell_multiplier (A : Domain) {q : ℕ} (hq : 2 ≤ q)
    {t h r : ℝ} (ht : 0 < t) (hh : 0 < h) (hr : 0 < r) (ξ : Euc q) :
    multiplier t (avgSquare q ξ) (h,r) =
      (d A q/12 * (ell A q t h r)^2 * radial q ξ) /
      (1 + d A q/12 * (ell A q t h r)^2 * radial q ξ) := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by linarith
  have h1 : 0 < (q:ℝ)-1 := by linarith
  have hd := dim_pos A q
  have hp : 0 ≤ radial q ξ := sq_nonneg _
  have hav : 0 ≤ avgSquare q ξ := by unfold avgSquare; positivity
  rw [multiplier, abs_of_nonneg hav]
  simp only [abs_of_pos ht, abs_of_pos hr, ell,
    Real.sq_sqrt (by positivity : 0 ≤ ((q:ℝ)-1)/(q*t*(d A q/12)*h^2*r)), avgSquare]
  field_simp
  ring

theorem mix_identity (A B : Domain) (hq : 2 ≤ B.dim) {t : ℝ} (ht : 0 < t) :
    (∫ ξ, mixed B.dim t (avgSquare B.dim ξ) ∂power B) = errorAt A B.dim (isotropic A B) t := by
  let f := fun z : Euc B.dim × (ℝ × ℝ) => multiplier t (avgSquare B.dim z.1) z.2
  have hi : Integrable f ((power B).prod (scales B.dim)) :=
    multiplier_int (by unfold avgSquare radial; fun_prop) measurable_snd t
  have hswap := (integral_prod f hi).symm.trans (integral_prod_symm f hi)
  unfold mixed
  refine hswap.trans ?_
  unfold scales
  rw [integral_prod _ hi.integral_prod_right]
  unfold errorAt
  refine integral_congr_ae ?_
  filter_upwards [chordLaw_ae_pos B.dim] with h hh
  refine integral_congr_ae ?_
  filter_upwards [rho_ae_pos] with r hr
  exact integral_congr_ae (ae_of_all _ (ell_multiplier A hq ht hh hr))

end Stacks.Moment
