-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.LocalHeat

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
open scoped ENNReal

namespace Stacks.Patch.Spectrum
variable {d : ℕ} {D : Set (Euc d)} {k r : ℝ}
variable (S : Spectrum D k) (ψ : Euc d → ℝ)

def atom (j : ℕ) : ℝ := ∫ z, ψ z ^ 2 * S.φ j z ^ 2

theorem atom_pos (j) : 0 ≤ S.atom ψ j :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Symmetrized, weighted frequency measure in radius units. Each summand
keeps half the squared norm at each sign. -/
def pair (r : ℝ) (j : ℕ) : Measure ℝ :=
  let a := r * Real.sqrt (dirichletEig0 D j)
  ENNReal.ofReal (S.atom ψ j / 2) • (Measure.dirac a + Measure.dirac (-a))

def frequencies (r : ℝ) : Measure ℝ := Measure.sum (S.pair ψ r)

theorem pair_mass (hk : 0 ≤ k) (hr : 0 < r) (j) :
    S.pair ψ r j (Icc (-(k*r)) (k*r)) =
    if j ∈ S.active then ENNReal.ofReal (S.atom ψ j) else 0 := by
  let a := r * Real.sqrt (dirichletEig0 D j)
  let V := Icc (-(k*r)) (k*r)
  have hp : 0 ≤ a := mul_nonneg hr.le (Real.sqrt_nonneg _)
  have he : a ≤ k*r ↔ j ∈ S.active := by
    rw [mul_comm k,S.mem_active,← Real.sqrt_le_left hk]
    exact mul_le_mul_iff_right₀ hr
  change (ENNReal.ofReal (S.atom ψ j / 2) • (Measure.dirac a + Measure.dirac (-a))) V = _
  rw [smul_apply,add_apply,Measure.dirac_apply,Measure.dirac_apply,smul_eq_mul]
  by_cases hj : j ∈ S.active
  · have ha := he.mpr hj
    rw [indicator_of_mem (show a ∈ V from ⟨by linarith,ha⟩),
      indicator_of_mem (show -a ∈ V from ⟨by linarith,by linarith⟩),ite_eq_left hj,
      Pi.one_apply,Pi.one_apply,mul_add,mul_one,← ENNReal.ofReal_add
        (div_nonneg (S.atom_pos ψ j) (by norm_num)) (div_nonneg (S.atom_pos ψ j) (by norm_num)),add_halves]
  have ha := not_le.mp (mt he.mp hj)
  rw [indicator_of_notMem (show a ∉ V from fun h => ha.not_ge h.2),
    indicator_of_notMem (show -a ∉ V from fun h => ha.not_ge (neg_le_neg_iff.mp h.1)),
    ite_eq_right hj,zero_add,mul_zero]

theorem frequency_mass (hk : 0 ≤ k) (hr : 0 < r) :
    S.frequencies ψ r (Icc (-(k*r)) (k*r)) = ∑ j ∈ S.active, ENNReal.ofReal (S.atom ψ j) := by
  rw [frequencies,Measure.sum_apply _ measurableSet_Icc,tsum_eq_sum (s := S.active)]
  · exact Finset.sum_congr rfl fun j hj => (S.pair_mass ψ hk hr j).trans (ite_eq_left hj)
  intro j hj
  exact (S.pair_mass ψ hk hr j).trans (ite_eq_right hj)

theorem frequency_trace (hk : 0 ≤ k) (hr : 0 < r) (hc : Continuous ψ)
    (hp : ∀ z, ψ z^2 ≤ 1) :
    (S.frequencies ψ r).real (Icc (-(k*r)) (k*r)) = ∫ z, ψ z^2 * S.ρ z := by
  have hi (j : ℕ) : Integrable (fun z => ψ z^2 * S.φ j z^2) :=
    (S.basis.rep j).lp.integrable_sq.bdd_mul (hc.pow 2).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp _)
  rw [measureReal_def,S.frequency_mass ψ hk hr,ENNReal.toReal_sum
    (fun _ _ => ENNReal.ofReal_ne_top)]
  simp only [ρ,Finset.mul_sum,fun j => ENNReal.toReal_ofReal (S.atom_pos ψ j)]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  rfl

end Stacks.Patch.Spectrum
