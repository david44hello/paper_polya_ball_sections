-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FreeTranslate
public import Stacks.ChebLimit

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

theorem zero_step (hg : Integrable g) (x : Euc d) (h : ℝ)
    (hp : ∀ i, 𝓕⁻ g (x+shift i h) = 0)
    (hn : ∀ i, 𝓕⁻ g (x-shift i h) = 0) :
    𝓕⁻ (fun ξ => (step h ξ : ℂ)*g ξ) x = 0 := by
  let f := fun (i : Fin d) (ξ : Euc d) =>
    phase x ξ * ((Real.cos (2*π*h*ξ i) : ℂ) * g ξ)
  have hi (i) : Integrable (f i) := by
    apply integrable _ x
    apply hg.bdd_mul (c := 1) (by fun_prop)
    exact .of_forall fun ξ => by rw [Complex.norm_real,Real.norm_eq_abs];exact abs_cos_le_one _
  have he (ξ : Euc d) : phase x ξ * (↑(step h ξ) * g ξ) = (∑ i, f i ξ) / d := by
    simp only [f,step,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [inverse]
  simp_rw [he]
  rw [integral_div,integral_finsetSum _ fun i _ => hi i]
  have hz (i) : (∫ ξ, f i ξ) = 0 := by
    unfold f
    rw [two_shifts hg,hp,hn,zero_add,zero_div]
  simp [hz]

def multiplier (h : ℝ) (m : ℕ) (ξ : Euc d) : ℂ :=
  ↑(Real.cos ((m:ℝ) * Real.arccos (step h ξ)))

theorem multiplier_cont (d : ℕ) (h : ℝ) (m : ℕ) :
    Continuous (multiplier (d := d) h m) := by
  unfold multiplier step
  fun_prop

theorem multiplier_bound (h : ℝ) (m : ℕ) (ξ : Euc d) : ‖multiplier h m ξ‖ ≤ 1 := by
  rw [multiplier,Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

theorem multiplier_int (hg : Integrable g) (h : ℝ) (m : ℕ) :
    Integrable (fun ξ => multiplier h m ξ * g ξ) :=
  hg.bdd_mul (multiplier_cont d h m).aestronglyMeasurable
    (.of_forall (multiplier_bound h m))

theorem recurrence (hd : 1 ≤ d) (h : ℝ) (m : ℕ) (ξ : Euc d) :
    multiplier h (m+2) ξ + multiplier h m ξ =
      2 * step h ξ * multiplier h (m+1) ξ := by
  have hc := Real.cos_arccos (abs_le.mp (bounded hd h ξ)).1 (abs_le.mp (bounded hd h ξ)).2
  unfold multiplier
  rw [← Complex.ofReal_add,Real.cos_add_cos,show
    (↑(m+2 : ℕ)*Real.arccos (step h ξ)+(m:ℝ)*Real.arccos (step h ξ))/2 =
    ↑(m+1 : ℕ)*Real.arccos (step h ξ) by push_cast;ring,show
    (↑(m+2 : ℕ)*Real.arccos (step h ξ)-(m:ℝ)*Real.arccos (step h ξ))/2 =
    Real.arccos (step h ξ) by push_cast;ring,hc]
  push_cast
  ring

end Stacks.FreeWave
