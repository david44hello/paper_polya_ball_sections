-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core

@[expose] public noncomputable section

open MeasureTheory Set Filter Drum
open scoped ENNReal ContDiff BigOperators
namespace Stacks

/-- An admissible open drum, including its dimension. -/
structure Domain where
  dim : ℕ
  hd : 1 ≤ dim
  carrier : Set (Euc dim)
  good : IsFiniteVolOpen carrier

namespace Domain
variable (A : Domain)

def size : ℝ := vol A.carrier

theorem size_pos : 0 < A.size :=
  ENNReal.toReal_pos A.good.2.1.ne' A.good.2.2.ne

theorem inhabited_set : A.carrier.Nonempty :=
  nonempty_of_measure_ne_zero A.good.2.1.ne'

def ball (d : ℕ) (hd : 1 ≤ d) : Domain :=
  ⟨d, hd, Metric.ball 0 1, Metric.isOpen_ball,
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩,
    measure_ball_lt_top⟩

/-- Resolvent loss D. For positive time the infimum on smooth compactly
supported tests agrees with the minimum on the Dirichlet space. Indeed
the latter space is the form-norm completion of these tests, and both
squared norms in the objective are continuous in that norm. The constant
one belongs to L² on the domain because its volume is finite. -/
def loss (s : ℝ) : ℝ :=
  sInf ((fun v : Euc A.dim → ℝ =>
    (∫ x in A.carrier, (1 - v x)^2) + s * energy v) ''
    (testFunctions A.carrier : Set (Euc A.dim → ℝ)))

def fraction (s : ℝ) : ℝ := A.loss s / A.size

/-- The count uses a closed energy cutoff, with multiplicity. -/
def deficit (k : ℝ) : ℝ :=
  A.size - (dirichletCount A.carrier (k^2) : ℝ) / (weylConst 0 A.dim * k ^ A.dim)

def relative (k : ℝ) : ℝ := A.deficit k / A.size

/-- Riesz deficit for positive orders. At order zero use `deficit` to
count the eigenvalues at the cutoff with their full multiplicity. -/
def meanDeficit (γ k : ℝ) : ℝ :=
  A.size - rieszMean γ A.carrier (k^2) /
    (weylConst γ A.dim * k ^ ((A.dim : ℝ) + 2 * γ))

def cheeger : ℝ :=
  sInf {r : ℝ | ∃ f ∈ testFunctions A.carrier, f ≠ 0 ∧
    r = (∫ x in A.carrier, Real.sqrt (gradSq f x)) / (∫ x in A.carrier, |f x|)}

def time (k : ℝ) : ℝ := (A.dim : ℝ) / (12 * k^2)

theorem time_pos {k : ℝ} (hk : 0 < k) : 0 < A.time k := by
  have hd : 0 < A.dim := A.hd
  unfold time
  positivity

/-- An orthogonal splitting into two Euclidean blocks. -/
def Splits (U A B : Domain) : Prop :=
  U.dim = A.dim + B.dim ∧
  ∃ e : Fin U.dim ≃ Fin A.dim ⊕ Fin B.dim,
    ∀ z : Euc U.dim, z ∈ U.carrier ↔
      (WithLp.toLp 2 fun i => z (e.symm (.inl i))) ∈ A.carrier ∧
      (WithLp.toLp 2 fun j => z (e.symm (.inr j))) ∈ B.carrier

/-- A product of arbitrary open sets, allowing a permutation of coordinates.
The factor labels are retained, so repeated sets are allowed. -/
def Product {ι : Type} [Fintype ι] (V : ι → Domain) : Prop :=
  A.dim = ∑ i, (V i).dim ∧
  ∃ e : Fin A.dim ≃ (Σ i, Fin (V i).dim),
    ∀ z : Euc A.dim, z ∈ A.carrier ↔
      ∀ i, (WithLp.toLp 2 fun j => z (e.symm ⟨i, j⟩)) ∈ (V i).carrier

/-- The smooth compact core contains zero, hence gives an upper bound on the loss. -/
theorem loss_bounds {s : ℝ} (hs : 0 ≤ s) : 0 ≤ A.loss s ∧ A.loss s ≤ A.size := by
  let cost := fun v : Euc A.dim → ℝ =>
    (∫ x in A.carrier, (1 - v x)^2) + s * energy v
  let costs := cost '' (testFunctions A.carrier : Set (Euc A.dim → ℝ))
  have nonneg : ∀ r ∈ costs, (0 : ℝ) ≤ r := by
    rintro _ ⟨v, _, rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg hs (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hz : A.size ∈ costs := by
    refine ⟨0, (testFunctions A.carrier).zero_mem, ?_⟩
    simp [cost, energy, gradSq, pd, size, vol, Measure.real]
  exact ⟨le_csInf ⟨_, hz⟩ nonneg, csInf_le ⟨0, nonneg⟩ hz⟩

/-- Increasing the time penalizes the same trial functions more heavily. -/
theorem loss_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : A.loss s ≤ A.loss t := by
  refine le_csInf ((Set.nonempty_of_mem ((testFunctions A.carrier).zero_mem :
    (0 : Euc A.dim → ℝ) ∈ (testFunctions A.carrier : Set (Euc A.dim → ℝ)))).image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  have hE (w : Euc A.dim → ℝ) : 0 ≤ energy w :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_right hst (hE v)) _)
  refine csInf_le ⟨0, ?_⟩ ⟨v, hv, rfl⟩
  rintro _ ⟨w, _, rfl⟩
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg hs (hE w))

/-- An actual positive-volume test domain in every positive dimension. -/
theorem ball_positive (d : ℕ) (hd : 1 ≤ d) : 0 < (ball d hd).size :=
  (ball d hd).size_pos

end Domain
end Stacks
