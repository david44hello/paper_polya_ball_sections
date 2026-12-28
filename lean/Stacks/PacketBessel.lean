-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FreeForm
public import Stacks.PacketRecurrence

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.FreeWave
open scoped RealInnerProductSpace ContDiff

namespace Stacks.Packets

variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)

def project (v : Euc d → ℝ) (j) := l2Inner (S.φ j) v

variable {u v : Euc d → ℝ}

private theorem innerLp (hu : MemLp u 2) (hv : MemLp v 2) :
    ⟪hu.toLp u,hv.toLp v⟫ = l2Inner u v := by
  rw [L2.inner_def,l2Inner]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x h₁ h₂
  rw [Real.inner_apply,h₁,h₂]

theorem bessel (hv : MemLp v 2) (s : Finset ℕ) :
    ∑ j ∈ s, project S v j ^ 2 ≤ ∫ x in D, v x ^ 2 := by
  let B := fun j => ((S.basis.rep j).lp).toLp (S.φ j)
  have hb : Orthonormal ℝ B := orthonormal_iff_ite.mpr fun i j =>
    (innerLp (S.basis.rep i).lp (S.basis.rep j).lp).trans (S.basis.orth_real i j)
  have hi := hv.indicator S.domain.1.measurableSet.nullMeasurableSet
  let V := hi.toLp _
  have hh (j) : ⟪B j,V⟫ = project S v j := by
    refine (innerLp (S.basis.rep j).lp hi).trans ?_
    unfold project l2Inner
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    dsimp only
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx,S.basis.off _ _ hx,zero_mul,zero_mul]
  have he : ‖V‖^2 = ∫ x in D, v x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,← integral_indicator S.domain.1.measurableSet]
    refine (innerLp hi hi).trans ?_
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ D <;> simp [hx,sq]
  have h := hb.sum_inner_products_le (s := s) V
  simpa only [hh,Real.norm_eq_abs,sq_abs,he] using h

theorem finite_energy (hv : MemLp v 2) :
    Summable (fun j => project S v j ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (bessel S hv)

theorem mixed (hu : MemLp u 2) (hv : MemLp v 2)
    (a : ℕ → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    Summable (fun j => a j * project S u j * project S v j) := by
  apply Summable.of_norm_bounded ((finite_energy S hu).add (finite_energy S hv))
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (ha j))
    (abs_nonneg _))
  nlinarith [sq_nonneg (|project S u j|-|project S v j|),
    sq_abs (project S u j),sq_abs (project S v j),sq_nonneg (project S u j),sq_nonneg (project S v j)]

def correlation (u v : Euc d → ℝ) (θ : ℕ → ℝ) :=
  ∑' j, Real.cos (θ j) * project S u j * project S v j

theorem estimate (hu : MemLp u 2) (hv : MemLp v 2) (θ : ℕ → ℝ) :
    |correlation S u v θ| ≤ Real.sqrt ((∫ x in D, u x^2) * ∫ x in D, v x^2) := by
  have h := mixed S hu hv (fun j => Real.cos (θ j)) fun _ => Real.abs_cos_le_one _
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine le_of_tendsto' (h.hasSum.pow 2) fun s => ?_
  have hb (i) : (Real.cos (θ i) * project S u i)^2 ≤ project S u i ^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀
        (abs_nonneg _) (Real.abs_cos_le_one (θ i)) 2)
  exact (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.cos (θ i) * project S u i)
    (project S v)).trans (mul_le_mul
      ((Finset.sum_le_sum (fun i _ => hb i)).trans (bessel S hu s)) (bessel S hv s)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))

end Stacks.Packets
