-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroProbe

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

theorem signal_lp (v : Euc d → ℝ) (A : ℝ) (p : Euc d) (t : ℝ) :
    MemLp (signal S A v p t) 2 :=
  pair_lp (field_lp S _ _) (field_lp S _ _)

theorem signal_mass (hv : v ∈ testFunctions univ) (A : ℝ) (p : Euc d) (t : ℝ) :
    (∫ x, ‖signal S A v p t x‖^2) ≤ 2 * mass v := by
  have h (b : ℝ) : mass (part S A (pulse v p b) t) ≤ mass v :=
    (part_mass S (lp_test (pulse_test hv p b)) A t).trans (pulse_sq hv p b)
  rw [signal,part,part,pair_mass (field_lp S _ _) (field_lp S _ _),two_mul]
  exact add_le_add (h 0) (h _)

theorem signal_echo (hv : v ∈ testFunctions D) (hw : ‖w‖ = 1)
    {R : ℝ} (hR : 1 ≤ 2*π*R) (t : ℝ) :
    |together S v (R • w) t -
      (probe v (signal S (2*π*R) v (R • w) (2*π*t)) (R • w)).re| ≤
      8 * cost v w / (2*π*R)^2 := by
  let B := 2*π*R
  let p := R • w
  have he (b : ℝ) := (echo_gap S (pulse_test hv p b) B t).trans (missed S hv hw hR b)
  rw [together,signal,part,part,probe_re (lp_test hv) (field_lp S _ _) (field_lp S _ _),
    add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (he 0) (he (π/2))).trans_eq ?_)
  ring

theorem signal_continuous (hv : v ∈ testFunctions univ)
    (A : ℝ) (p : Euc d) (t : ℝ) : Continuous (probe v (signal S A v p t)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
    (((lp_test hv).ofReal (K := ℂ)).integrable_mul (signal_lp S v A p t))

end Stacks.Micro
