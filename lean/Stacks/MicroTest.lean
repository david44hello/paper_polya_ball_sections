-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroPoint
public import Stacks.GeneralModels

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

def shifted (T : ∀ j, Patch.Spectrum (U j) (q j)) (R : ℕ → ℝ) (v : Euc d → ℝ)
    (w : Euc d) (j : ℕ) (s : ℝ) := signal (T j) (2*π*R j) v (R j • w) s

def scan (R : ℝ) (w : Euc d) (δ : ℝ) (v : Euc d → ℝ) (g : Euc d → ℂ) :=
  ∫ ξ in ball (R • w) (R * δ), ‖probe v g ξ‖^2

theorem signal_limit (hv : v ∈ testFunctions univ) (hR : Tendsto R atTop atTop)
    {δ t : ℝ} (hδ : 0 < δ)
    (he : Tendsto (fun j => scan (R j) w δ v (shifted T R v w j t)) atTop (𝓝 0)) :
    Tendsto (fun j => probe v (shifted T R v w j t) (R j • w)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hk⟩ := hv.2.1.isCompact.isBounded.subset_closedBall_lt 0 (0 : Euc d)
  let C := 2*π*M*(mass v+2*mass v)
  have hm : 0 ≤ mass v := integral_nonneg fun _ => sq_nonneg _
  have hc : 0 ≤ C := by unfold C;positivity
  refine to_point (hR.atTop_mul_const hδ) (fun j => signal_continuous (T j) hv _ _ _)
    (show 0 < C+1 by positivity) ?_ he
  intro j x y
  refine (probe_diff hv (signal_lp (T j) _ _ _ _) hM.le hk x y).trans
    (mul_le_mul_of_nonneg_right (le_trans ?_ (le_add_of_nonneg_right zero_le_one)) dist_nonneg)
  exact mul_le_mul_of_nonneg_left (add_le_add_right (signal_mass (T j) hv _ _ _) _) (by positivity)

theorem detected_zero (hv : v ∈ testFunctions univ)
    (hd : ∀ᶠ j in atTop, tsupport v ⊆ U j) (hw : ‖w‖ = 1)
    (hR : Tendsto R atTop atTop) {δ t : ℝ} (hδ : 0 < δ)
    (he : Tendsto (fun j => scan (R j) w δ v (shifted T R v w j (2*π*t))) atTop (𝓝 0)) :
    Tendsto (fun j => together (T j) v (R j • w) t) atTop (𝓝 0) := by
  have h := signal_limit T hv hR hδ he
  have ht : Tendsto (fun j => 8*cost v w / (2*π*R j)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (hR.const_mul_atTop (by positivity : 0 < 2*π)))
  have hp := Complex.continuous_re.continuousAt.tendsto.comp h
  simp only [Complex.zero_re,Function.comp_def] at hp
  have hl := hp.sub ht
  have hu := hp.add ht
  rw [sub_zero] at hl
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [hd,(hR.const_mul_atTop (by positivity : 0 < 2*π)).eventually_ge_atTop 1]
      with j hj hr
    have ha := abs_le.mp (signal_echo (T j) (show v ∈ testFunctions (U j) from
      ⟨hv.1,hv.2.1,hj⟩) hw hr t)
    dsimp only [shifted]
    linarith

end Stacks.Micro
