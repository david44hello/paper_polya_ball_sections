-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxSquares

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Boxes
open Infimum
variable {d : ℕ} {ι : Type} [Fintype ι] {D : Set (Euc d)}
  {V : ι → Set (Euc d)} {δ : ℝ}

structure Cut (D : Set (Euc d)) (V : ι → Set (Euc d)) (δ : ℝ) where
  ψ : ι → Euc d → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (ψ i)
  support : ∀ i, D ∩ tsupport (ψ i) ⊆ V i
  unity : ∀ x ∈ D, ∑ i, (ψ i x)^2 = 1
  loss : ∀ x, ∑ i, gradSq (ψ i) x ≤ δ

namespace Cut
variable (Q : Cut D V δ) {u : Euc d → ℝ}

theorem test (i : ι) (hu : u ∈ testFunctions D) : Q.ψ i * u ∈ testFunctions (V i) :=
  ⟨(Q.smooth i).mul hu.1,hu.2.1.mul_left,fun _ hx => Q.support i
    ⟨hu.2.2 (tsupport_mul_subset_right hx),tsupport_mul_subset_left hx⟩⟩

theorem cancel (ho : IsOpen D) {x : Euc d} (hx : x ∈ D) (r : Fin d) :
    ∑ i, (2 * Q.ψ i x) * pd r (Q.ψ i) x = 0 := by
  have he : (fun z => ∑ i, Q.ψ i z * Q.ψ i z) =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    simpa only [sq] using Q.unity y hy
  have h := he.fderiv_eq (𝕜 := ℝ)
  have hd (i) := (Q.smooth i).differentiable (by simp) x
  rw [fderiv_fun_sum (A := fun i z => Q.ψ i z * Q.ψ i z) (fun i _ => (hd i).mul (hd i)),
    fderiv_const_apply] at h
  let L := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r (1 : ℝ) : Euc d)
  have h' := congrArg L h
  rw [map_sum,map_zero] at h'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
  rw [fderiv_fun_mul (hd i) (hd i), map_add, map_smul, smul_eq_mul]
  change 2 * Q.ψ i x * pd r (Q.ψ i) x = Q.ψ i x * pd r (Q.ψ i) x + Q.ψ i x * pd r (Q.ψ i) x
  ring

theorem component (ho : IsOpen D) (hu : u ∈ testFunctions D) (x : Euc d) (r : Fin d) :
    (∑ i, pd r (Q.ψ i * u) x ^ 2) =
      pd r u x ^ 2 + u x ^ 2 * ∑ i, pd r (Q.ψ i) x ^ 2 := by
  have he (i) : pd r (Q.ψ i * u) x = Q.ψ i x * pd r u x + u x * pd r (Q.ψ i) x := by
    unfold pd
    rw [fderiv_mul ((Q.smooth i).differentiable (by simp) x)
      (hu.1.differentiable (by simp) x)]
    rfl
  by_cases hx : x ∈ D
  · calc
      _ = (∑ i, Q.ψ i x ^ 2) * pd r u x ^ 2 + u x * pd r u x *
            (∑ i, 2 * Q.ψ i x * pd r (Q.ψ i) x) + u x ^ 2 * ∑ i, pd r (Q.ψ i) x ^ 2 := by
        rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [he]; ring
      _ = _ := by rw [Q.unity x hx,Q.cancel ho hx,one_mul,mul_zero,add_zero]
  obtain ⟨hz,hf⟩ := away hu hx
  have hp : pd r u x = 0 := by simp [pd,hf]
  simp [he,hz,hp]

theorem pointwise (ho : IsOpen D) (hu : u ∈ testFunctions D) (x : Euc d) :
    ∑ i, gradSq (Q.ψ i * u) x ≤ gradSq u x + δ * (u x)^2 := by
  have he : (∑ i, gradSq (Q.ψ i * u) x) = gradSq u x + (u x)^2 * ∑ i, gradSq (Q.ψ i) x := by
    unfold gradSq
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := ι)) (t := Finset.univ (α := Fin d)),
      Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => Q.component ho hu x r
  rw [he,mul_comm δ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Q.loss x) (sq_nonneg _))

theorem energy_le (ho : IsOpen D) (hu : u ∈ testFunctions D) :
    ∑ i, energy (Q.ψ i * u) ≤ energy u + δ * mass u := by
  have hs i := Polytope.gradSq_integrable (Q.test i hu)
  have hu' := Polytope.gradSq_integrable hu
  have hu'' := (Polytope.square_integrable hu.1.continuous hu.2.1).const_mul δ
  unfold energy mass
  rw [← integral_finsetSum _ (fun i _ => hs i),← integral_const_mul,
    ← integral_add hu' hu'']
  exact integral_mono (integrable_finsetSum _ (fun i _ => hs i)) (hu'.add hu'')
    (Q.pointwise ho hu)

theorem mass_eq (hu : u ∈ testFunctions D) : ∑ i, mass (Q.ψ i * u) = mass u := by
  have hs i := Polytope.square_integrable (Q.test i hu).1.continuous (Q.test i hu).2.1
  unfold mass
  rw [← integral_finsetSum _ (fun i _ => hs i)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply,mul_pow,← Finset.sum_mul]
  by_cases hx : x ∈ D
  · rw [Q.unity x hx,one_mul]
  simp [(away hu hx).1]

end Cut
end Stacks.Boxes
