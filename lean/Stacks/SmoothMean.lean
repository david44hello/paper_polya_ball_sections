-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothRiesz

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}
open Stacks.Polytope Metric
variable {ω : Direction d} {g : ℝ → ℝ} {b : ℝ}

variable {U : ℕ → Set (Euc d)} {Q : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (Q j)) {c : Euc d} {δ A : ℝ}

variable {η : ℕ → Euc d → ℝ}

theorem mean_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (A : ℝ) :
    (∫ t in Ioc (0:ℝ) b, 2*t*(Ici a).indicator (fun _ => A) t) = (b^2-a^2)*A := by
  have he : Ioc (0:ℝ) b ∩ Ici a =ᵐ[volume] Ioc a b := by
    have hne : ∀ᵐ t : ℝ, t ≠ a := by rw [ae_iff];simp
    filter_upwards [hne] with t ht
    simp only [mem_inter_iff,mem_Ioc,mem_Ici]
    constructor
    · intro h
      exact ⟨h.2.lt_of_ne ht.symm,h.1.2⟩
    intro h
    exact ⟨⟨ha.trans_lt h.1,h.2⟩,h.1.le⟩
  have h (t : ℝ) : 2*t*(Ici a).indicator (fun _ => A) t =
      (Ici a).indicator (fun t => 2*t*A) t := by
    by_cases ht : t ∈ Ici a <;> simp [ht]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Ici,setIntegral_congr_set he,
    ← intervalIntegral.integral_of_le hab,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,integral_id]
  ring

theorem mean_sum (v : Euc d → ℝ) (hq : 0 < q) :
    meanCount S v q = ∑ m ∈ (retune S q).active, (q^2-dirichletEig0 D m) * S.atom v m := by
  let F := fun m t => 2*t*(Ici (root D m)).indicator (fun _ => S.atom v m) t
  have hi m : IntegrableOn (F m) (Ioc 0 q) := by
    have hc : Continuous (fun t : ℝ => 2*t*S.atom v m) := by fun_prop
    have he : F m = (Ici (root D m)).indicator (fun t => 2*t*S.atom v m) := by
      funext t
      by_cases ht : t ∈ Ici (root D m) <;> simp [F,ht]
    rw [he]
    exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ici
  calc
    _ = ∫ t in Ioc 0 q, ∑ m ∈ (retune S q).active, F m t := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      dsimp only [F]
      rw [count_truncated S v ht.1 ht.2,Finset.mul_sum]
    _ = _ := by
      rw [integral_finsetSum _ (fun m _ => hi m)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have h : root D m ≤ q := (Real.sqrt_le_left hq.le).mpr ((retune S q).mem_active m |>.mp hm)
      refine (mean_one (Real.sqrt_nonneg _) h (S.atom v m)).trans ?_
      rw [Real.sq_sqrt (dirichletEig0_nonneg _ _)]

end Stacks.Packets
