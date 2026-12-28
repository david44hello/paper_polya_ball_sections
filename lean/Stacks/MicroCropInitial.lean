-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroCropBound

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

open Stacks.Short Stacks.Polytope Stacks.Billiard
variable {U : ℕ → Set (Euc d)} {q R : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (q j))

variable {E K : Set (Euc d)} {r a b : ℝ}

theorem witness_set (H : LocalWalls U D) (hv : v ∈ testFunctions D)
    (hb : 0 < b) (hu : ∀ x ∈ tsupport v, ‖x‖ + b < r) :
    ∃ K : Set (Euc d), IsCompact K ∧ K ⊆ D ∧ K ⊆ ball 0 (r+2) ∧
      tsupport v ⊆ interior K := by
  have hs : tsupport v ⊆ D ∩ ball (0 : Euc d) (r+2) :=
    fun x hx => ⟨hv.2.2 hx,mem_ball_zero_iff.mpr (by linarith [hu x hx])⟩
  obtain ⟨O,ho,hv,hl,hc⟩ := exists_open_between_and_isCompact_closure hv.2.1.isCompact
    (H.op.inter isOpen_ball) hs
  exact ⟨closure O,hc,hl.trans inter_subset_left,hl.trans inter_subset_right,
    hv.trans (interior_maximal subset_closure ho)⟩

theorem wait_inside (hd : 1 ≤ d) (hv : v ∈ testFunctions univ) (hi : tsupport v ⊆ interior K) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| < a → ∀ p : Euc d, ∀ x ∉ K, full v p t x = 0 := by
  obtain ⟨δ,hδ,hs⟩ := hv.2.1.isCompact.exists_thickening_subset_open isOpen_interior hi
  have hh : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  refine ⟨δ / Real.sqrt d,div_pos hδ hh,fun t ht p x hx => full_off hd hv ?_ p⟩
  intro y hy
  by_contra! h
  have hd' : dist x y < δ := by rw [dist_comm];exact h.trans_lt ((lt_div_iff₀' hh).mp ht)
  exact hx (interior_subset (hs (mem_thickening_iff.mpr ⟨y,hy,hd'⟩)))

variable (A : Identifies U E (r+4)) (B : Screen d r)

theorem crop_initial (H : LocalWalls U D) (hv : v ∈ testFunctions D)
    (hw : ‖w‖ = 1) (hr : Tendsto R atTop atTop) (hk : K ⊆ ball 0 (r+2))
    (hvK : tsupport v ⊆ interior K) (he : ∀ᶠ j in atTop, ∀ x ∈ K, A.e j x = x) :
    NearZero (fun j t => ∫ z, ‖full v (R j • w) t z -
      crop A B (shifted T R v w) j t z‖^2) := by
  have hv' : v ∈ testFunctions univ := ⟨hv.1,hv.2.1,subset_univ _⟩
  obtain ⟨a,ha,c,hc,hg⟩ := near_initial T H hv hw hr
  obtain ⟨s,hs,hu⟩ := wait_inside (T 0).dim hv' hvK
  have ht := hc.const_mul 2
  rw [mul_zero] at ht
  refine ⟨min a s,lt_min ha hs,_,ht,?_⟩
  filter_upwards [hg,he,A.backward.jac (fun j => (A.smooth j).2)] with j hj hid hdet t h
  have h₁ : MemLp (full v (R j • w) t - shifted T R v w j t) 2 := (full_lp (T j).dim hv' (R j • w) t).sub
    (signal_lp (T j) v (2*π*R j) (R j • w) t)
  have hi : Integrable (fun z => ‖full v (R j • w) t z - shifted T R v w j t z‖^2) :=
    (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mp h₁
  have hlim := crop_gap A B hdet hid hk (hu t (lt_min_iff.mp h).2 (R j • w))
    (shifted T R v w) t hi
  exact hlim.trans (mul_le_mul_of_nonneg_left (hj t (lt_min_iff.mp h).1) zero_le_two)

end Stacks.Micro
