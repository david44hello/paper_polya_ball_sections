-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroBridge

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {ψ : ℝ → ℝ} {A C δ l τ : ℝ}

variable {E : Set (Euc d)} {r : ℝ} {I : Finset ℕ} {L : ℕ → ℝ} {u f : ℕ → Euc d → ℝ}
    {M : ℝ} {Q : (ℕ → ℝ) → ℝ}

theorem continuous_power (hu : ∀ i ∈ I, MemLp (u i) 2)
    {c : ℝ → ℕ → ℝ} (hc : ∀ i, Continuous (fun s => c s i)) :
    Continuous (fun t => sumPower I (c t) u) := by
  have he t : sumPower I (c t) u =
      ∑ i ∈ I, ∑ j ∈ I, c t i*c t j * (∫ x, u i x*u j x) := by
    have hi i j (h : i ∈ I) (h' : j ∈ I) :
        Integrable (fun x => (c t i*u i x)*(c t j*u j x)) :=
      ((hu i h).const_mul _).integrable_mul ((hu j h').const_mul _)
    unfold sumPower mass
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    rw [integral_finsetSum _ (fun i h => integrable_finsetSum _ (fun j h' => hi j i h' h))]
    refine Finset.sum_congr rfl fun i h => ?_
    rw [integral_finsetSum _ (fun j h' => hi j i h' h)]
    refine Finset.sum_congr rfl fun j h' => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => by dsimp only;ring)
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hc i).mul (hc j)).mul continuous_const

theorem cont_filtered (h : Component E r A C I L u f)
    {c : ℝ → ℕ → ℝ} (hc : ∀ i, Continuous (fun s => c s i)) :
    Continuous (fun t => filteredSize I L u f A (c t)) :=
  (show Continuous (fun t => A^2 * sumPower I (c t) u) from
    continuous_const.mul (continuous_power h.data hc)).add
    (continuous_power h.data (c := fun t i => c t i * L i^2) (fun i => (hc i).mul continuous_const))
    |>.add (continuous_power h.source hc)

theorem cont_majorant (W : Expansion E r A C) (h : Weight ψ) :
    Continuous (W.temporalMajorant ψ) := by
  have hp : Continuous (𝓕 (fun t => (ψ t:ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (h.1.continuous.integrable_of_hasCompactSupport h.2.1).ofReal
  have hc i : Continuous (toneFT ψ A (W.L i)) := by
    change Continuous (fun t => toneFT ψ A (W.L i) t)
    simp_rw [toneFT_eq h,timeFT_eq]
    exact ((hp.comp (by fun_prop : Continuous (fun t => (A*t-W.L i)/(2*π)))).add
      (hp.comp (by fun_prop : Continuous (fun t => (A*t+W.L i)/(2*π))))).div_const _
  have hu {c : ℝ → ℕ → ℝ} (hh : ∀ i, Continuous (fun t => c t i)) :
      Continuous (fun t => W.combined (c t)) :=
    (cont_filtered W.realPart hh).add (cont_filtered W.imagPart hh)
  exact ((hu (c := fun t i => (toneFT ψ A (W.L i) t).re) (fun i => (hc i).re)).add
    (hu (c := fun t i => (toneFT ψ A (W.L i) t).im) (fun i => (hc i).im))).div_const _

end Stacks.Micro
