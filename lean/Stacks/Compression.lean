-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Proofs.Axial
public import Stacks.Ball
public import Stacks.Ellipsoid
public import Stacks.CompressionGeometry
public import Stacks.CompressionTrials
public import Stacks.Reserve
public import Stacks.Counting

@[expose] public noncomputable section
open Drum Drum.Axial Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Stacks.Compression

variable {n d m : ℕ}

/-!
# From a section estimate to the strict closed count

Choose a small cylinder that survives dilation by all scales near the
square root of the requested energy. Use trial spaces from slightly
above that cutoff. The phase bound acts on the two node values and one
auxiliary function per trial vector. On each section in the cylinder,
at least one direction from a fixed larger space is orthogonal to them.
Fourier uniqueness and compactness give this direction a uniformly
positive share of the trace. Thus the strict deficit survives the limit
to the closed cutoff, even on unbounded domains.
-/

open Ellipsoid hiding Plane slice
variable {U : Set (Euc d)} {E : ℝ}

theorem count_index (hd : 2 ≤ d) (est : Ball.Estimate (d-1))
    (hu : IsFiniteVolOpen U) (hs : BallSections U) (hE : 0 < E)
    {k : ℕ} (hk : dirichletEig0 U k ≤ E) :
    ((k+1 : ℕ) : ℝ) < weylTerm U E := by
  obtain ⟨R,hR⟩ := frame hd hs
  have hr := Real.sqrt_pos.mpr hE
  obtain ⟨I,B,hi,hi₀,hf,ho,hb,hc⟩ := cylinder R hu hr
  obtain ⟨δ,hδ,hres⟩ := Reserve.spare (by omega : 1 ≤ d-1) ho hb (3*(k+1))
  have hpos : 0 < (volume I).toReal * δ := mul_pos (ENNReal.toReal_pos hi₀.ne' hf.ne) hδ
  let f := fun r : ℝ => π * weylConst 0 d * (r^d * vol U) - (volume I).toReal * δ
  have hcont : Continuous f := by unfold f; fun_prop
  have hlim : π * ((k+1 : ℕ) : ℝ) ≤ f (√E) := by
    refine ge_of_tendsto (hcont.continuousWithinAt (x := √E) (s := Ioi (√E))) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hc] with r hlt hr'
    have ht : √E < r := hlt
    have h : 0 < r := hr.trans ht
    have hsmall : dirichletEig0 (dilateSet r U) k < 1 := by
      rw [dirichletEig0_dilateSet h,zpow_neg,zpow_ofNat,inv_mul_lt_iff₀ (sq_pos_of_pos h),mul_one]
      exact hk.trans_lt ((Real.sqrt_lt hE.le h.le).mp ht)
    have hout := strict_trial hd est R (scaled h hu) (scale_sections R h hR)
      hi hf hr' hsmall (δ := δ) hres
    rw [vol_dilateSet h U] at hout
    exact hout
  have heq : π * weylTerm U E = π * weylConst 0 d * ((√E)^d * vol U) := by
    rw [weylTerm,weyl_ball hd,mul_div_cancel_left₀ _ (by positivity),
      Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hE.le,show (1:ℝ)/2*d = d/2 by ring]
    ring
  apply lt_of_mul_lt_mul_left _ Real.pi_pos.le
  rw [heq]
  exact hlim.trans_lt (sub_lt_self _ hpos)

/-- Theorem 1.1 from the ball estimate of Theorem 1.3. No additional
spectral or phase hypotheses are required. -/
theorem counting (est : Ball.Estimate (d-1)) : BallSectionCounting d := by
  intro hd U hu hs E hE
  generalize hcnt : dirichletCount U E = m
  cases m with
  | zero =>
    have hv := hu.vol_pos
    have hw := weylConst_pos (le_refl (0:ℝ)) d
    rw [Nat.cast_zero,weylTerm,weyl_ball hd]
    positivity
  | succ k =>
    apply count_index hd est hu hs hE
    have hh := (le_dirichletCount_iff_eig_le (by omega : 1 ≤ d) hu (E := E)
      (Nat.succ_pos k)).mp hcnt.ge
    simpa [dirichletEig] using hh

theorem cardinality (est : Ball.Estimate (d-1)) : BallSectionCardinality d := by
  intro hd U hu hs
  exact (closedCountBound_iff (nonempty_of_measure_ne_zero hu.2.1.ne').ne_empty).mpr
    ⟨fun E _ => finite_spectrum (by omega) hu E, counting est hd U hu hs⟩

end Stacks.Compression
