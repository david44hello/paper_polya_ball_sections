-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothTune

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

def meanCount (v : Euc d → ℝ) (q : ℝ) :=
  ∫ t in Ioc (0:ℝ) q, 2*t*countAt S v t

theorem mean_increment (v : Euc d → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    meanCount S v b - meanCount S v a = ∫ t in Ioc a b, 2*t*countAt S v t := by
  have hi : LocallyIntegrable (fun t => 2*t*countAt S v t) volume := by
    have h := (countAt_mono S v).locallyIntegrable (μ := volume)
    simpa only [mul_comm (countAt S v _)] using
      h.mul_continuous (show Continuous (fun t : ℝ => 2*t) by fun_prop)
  have hs {l u : ℝ} (hl : l ≤ u) : IntervalIntegrable (fun t => 2*t*countAt S v t) volume l u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr
      ((hi.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  rw [meanCount,meanCount,← intervalIntegral.integral_of_le (ha.trans hab).le,
    ← intervalIntegral.integral_of_le ha.le,← intervalIntegral.integral_of_le hab.le,
    ← intervalIntegral.integral_add_adjacent_intervals (hs ha.le)
      (hs hab.le),add_sub_cancel_left]

theorem count_sum (v : Euc d → ℝ) (hq : 0 ≤ q) :
    countAt S v q = ∑ m ∈ (retune S q).active, S.atom v m := by
  have h := (retune S q).frequency_mass v hq zero_lt_one
  rw [mul_one] at h
  change ((retune S q).frequencies v 1).real _ = _
  rw [Measure.real,h,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun m _ => ENNReal.toReal_ofReal (S.atom_pos _ _)

theorem count_truncated (v : Euc d → ℝ) {t : ℝ} (ht : 0 < t) (hq : t ≤ q) :
    countAt S v t = ∑ m ∈ (retune S q).active, (Ici (root D m)).indicator
      (fun _ => S.atom v m) t := by
  rw [count_sum S v ht.le]
  have he : (retune S t).active = (retune S q).active.filter fun m => root D m ≤ t := by
    ext m
    rw [Finset.mem_filter,(retune S t).mem_active,(retune S q).mem_active,
      root,Real.sqrt_le_left ht.le]
    exact ⟨fun h => ⟨h.trans (pow_le_pow_left₀ ht.le hq 2),h⟩,And.right⟩
  rw [he,Finset.sum_filter]
  simp only [Set.indicator,mem_Ici]

end Stacks.Packets
