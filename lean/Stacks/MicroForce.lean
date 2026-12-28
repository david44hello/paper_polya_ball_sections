-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroMake
public import Stacks.MicroWindow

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

def screened (B : Screen d r) (g : ℕ → ℝ → Euc d → ℂ) (j : ℕ) (t : ℝ) (x : Euc d) :=
  (B.χ x : ℂ) * g j t x

theorem Identifies.image (H : Identifies U E (r+4)) (B : Screen d r) :
    ∀ᶠ j in atTop, ∀ x ∈ tsupport B.χ, x ∈ H.e j '' E ↔ x ∈ U j := by
  filter_upwards [H.backward.displacement zero_lt_one,H.covers] with j hj he x hx
  have hb : ‖(H.e j).symm x‖ ≤ r+4 := by
    have hd : dist ((H.e j).symm x) x ≤ 1 := hj x
    linarith [mem_closedBall_zero_iff.mp (B.support hx),norm_sub_norm_le ((H.e j).symm x) x,
      dist_eq_norm ((H.e j).symm x) x]
  rw [(H.e j).image_eq_preimage_symm,mem_preimage,← he _ hb,Homeomorph.apply_symm_apply]

theorem force (H : Identifies U E (r+4)) (B : Screen d r)
    (hr : Tendsto R atTop atTop) {g : ℕ → ℝ → Euc d → ℂ} (hg : InBand T R g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop,
      Forced (H.e j '' E) (r+2) (2*π*R j) M (screened B g j) := by
  obtain ⟨C,hc⟩ := hg
  obtain ⟨L,hL,hb⟩ := realize B
  refine ⟨L*|C|,by positivity,?_⟩
  filter_upwards [H.image B,(hr.const_mul_atTop (by positivity : 0 < 2*π)).eventually_ge_atTop 1]
    with j hj ha
  let A := 2*π*R j
  let I := band (T j) A
  obtain ⟨u,z,hu,he⟩ := hc j
  rw [Finset.sum_add_distrib] at hu
  have h₁ : ∑ i ∈ I, u i^2 ≤ |C| :=
    (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => sq_nonneg (z i)))).trans
      (hu.trans (le_abs_self C))
  have h₂ : ∑ i ∈ I, z i^2 ≤ |C| :=
    (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => sq_nonneg (u i)))).trans
      (hu.trans (le_abs_self C))
  obtain ⟨f,hf⟩ := hb (T j) hj A ha _ (abs_nonneg _) u h₁
  obtain ⟨h,hh⟩ := hb (T j) hj A ha _ (abs_nonneg _) z h₂
  refine ⟨I,_,_,_,f,h,band_range (T j) ha,hf,hh,fun t => ?_⟩
  funext x
  simp only [screened,he,pair,restrict_oscillate,Complex.ofReal_mul,I,A]
  ring

end Stacks.Micro
