-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothFrozen

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {D : Set (Euc d)} {k t : ℝ}
    (S : Patch.Spectrum D k) (v : Euc d → ℝ)

def traceDefect (β h : ℝ) :=
  h^d * scaledTrace S v h -
    (phaseMean d * (∫ x in D, v x ^ 2) + h * β * surfaceWeight D v)

theorem traceDefect_eq {β : ℝ} (hβ : FrozenCoefficient d β) (hd : 2 ≤ d) (ht : 0 < t) :
    t^(d+2) * traceDefect S v β t⁻¹ = meanError S v t := by
  rw [traceDefect,phaseMean_eq,hβ.value hd,meanError,← scaledTrace_eq S v ht]
  change _ = _ - (2/((d:ℝ)+2)*leading D v*t^(d+2) -
    2/((d:ℝ)+1)*(Stretch.c (d-1)/4*surfaceWeight D v)*t^(d+1))
  rw [leading,pow_add,pow_add,pow_succ,inv_pow]
  field_simp
  ring

/-- Local scalar first Riesz mean with a coefficient specified by
the frozen Dirichlet wall. Only small positive h occur. -/
def FrozenLaw (d : ℕ) :=
  2 ≤ d → ∀ (a : Euc d) (r : ℝ), 0 < r →
    ∀ (D : ℕ → Set (Euc d)) (q : ℕ → ℝ)
      (S : ∀ j, Patch.Spectrum (D j) (q j)) (η : ℕ → Euc d → ℝ),
    (∀ j, Stretch.Smooth (D j)) →
    (∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, Graph (D j) a r n C) →
    (∀ j, ContDiff ℝ ∞ (η j)) → (∀ j x, η j x ^ 2 ≤ 1) →
    (∀ j, tsupport (η j) ⊆ ball a (r/2)) → Controlled η univ →
    ∃ β C : ℝ, FrozenCoefficient d β ∧ 0 < C ∧ ∀ᶠ j in atTop,
      ∀ h : ℝ, 0 < h → h ≤ C⁻¹ → |traceDefect (S j) (η j) β h| ≤ C*h^2

theorem FrozenLaw.means (H : FrozenLaw d) : LocalMeans d := by
  intro hd a r hr D q T η hD hg hη hb hs hc
  obtain ⟨β,C,hβ,hC,hu⟩ := H hd a r hr D q T η hD hg hη hb hs hc
  refine ⟨C,hC,?_⟩
  filter_upwards [hu] with j hj t ht
  have h := hC.trans_le ht
  change |meanError (T j) (η j) t| ≤ _
  rw [← traceDefect_eq _ _ hβ hd h,abs_mul,abs_of_pos (by positivity : 0 < t^(d+2))]
  refine (mul_le_mul_of_nonneg_left (hj _ (inv_pos.mpr h) (inv_anti₀ hC ht)) (by positivity : 0 ≤ t^(d+2))).trans_eq ?_
  rw [pow_add,inv_pow]
  field_simp

end Stacks.Short
