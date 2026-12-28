-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroQuiet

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

def timesAway (a b : ℝ) := {t : ℝ | |t| ∈ Icc a b}

theorem timesAway_measurable (a b : ℝ) : MeasurableSet (timesAway a b) :=
  measurableSet_Icc.preimage measurable_abs

def dissipates (g : ℕ → ℝ → Euc d → ℂ) (R : ℕ → ℝ)
    (v : Euc d → ℝ) (w : Euc d) (a b : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ TendstoInMeasure (volume.restrict (timesAway a b))
    (fun j t => scan (R j) w δ v (g j t)) atTop (fun _ => 0)

theorem dissipates.echo (hv : v ∈ testFunctions univ) (hw : ‖w‖ = 1)
    (hi : ∀ᶠ j in atTop, tsupport v ⊆ U j)
    (hr : Tendsto R atTop atTop) {a b : ℝ} (h : dissipates (shifted T R v w) R v w a b) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ t : ℝ, |2*π*t| ∈ Icc a b →
        Tendsto (fun j => together (T (ψ j)) v (R (ψ j) • w) t) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,he⟩ := h
  obtain ⟨ψ,hψ,hg⟩ := he.exists_seq_tendsto_ae
  have ha := (ae_restrict_iff' (timesAway_measurable a b)).mp hg
  have hh := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (by positivity : 2*π ≠ 0)).ae ha
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [hh] with t ht hu
  exact detected_zero (fun j => T (ψ j)) hv (hψ.tendsto_atTop.eventually hi) hw
    (hr.comp hψ.tendsto_atTop) hδ (ht hu)

end Stacks.Micro
