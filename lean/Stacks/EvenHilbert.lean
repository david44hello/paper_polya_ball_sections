-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenLp
public import Stacks.EvenRegularization
public import Stacks.EvenWeak

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### From L⁴ convergence to the arcsine moment identity -/

variable {R ε : ℝ} {b h : ℝ → ℝ}

theorem regularized_integrable (hR : 0 < R) (hb : IntegrableOn b (Ioo (-R) R))
    (hε : 0 < ε) (j : ℕ) :
    IntegrableOn (fun x => regularized R b ε x * (x ^ j * arcsine R x)) (Ioo (-R) R) := by
  apply ((pairing_integrable hR hb hε j).integral_prod_left.const_mul (1 / π)).congr
  refine .of_forall fun x => ?_
  change 1 / π * (∫ s in Ioo (-R) R, pairingIntegrand R b j ε x s) =
    regularized R b ε x * (x ^ j * arcsine R x)
  have he (s : ℝ) : pairingIntegrand R b j ε x s =
      x ^ j * arcsine R x * (oddKernel ε (x - s) * b s) := by
    unfold pairingIntegrand
    ring
  simp only [he, integral_const_mul, regularized]
  ring

theorem weighted_pairing (R : ℝ) (h : ℝ → ℝ) (j : ℕ) :
    (∫ x in Ioo (-R) R, h x * (x ^ j * arcsine R x)) =
      moment (-R) R (fun x => h x * arcsine R x) j := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  dsimp only
  ring

/-- The Hilbert transform input required here is L⁴ convergence on the interval of
the regularizations of b. The Cauchy transform, the endpoint estimates, Fubini
and both passages to the limit have all been accounted for. -/
theorem moment_identity_of_L4 (hR : 0 < R)
    (hb : MemLp b 4 (volume.restrict (Ioo (-R) R)))
    (ht : Tendsto (fun ε => eLpNorm (regularized R b ε - h) 4
      (volume.restrict (Ioo (-R) R))) (𝓝[>] 0) (𝓝 0)) :
    MomentIdentity R h b := by
  have := holder_four
  have hbi : IntegrableOn b (Ioo (-R) R) := hb.integrable (by norm_num)
  have hbw : IntegrableOn (fun s => b s * arcsine R s) (Ioo (-R) R) :=
    hb.integrable_mul (arcsine_memLp hR)
  intro j
  have hleft := tendsto_pairing_of_L4 (weighted_monomial_memLp hR j)
    (F := regularized R b)
    (eventually_mem_nhdsWithin.mono fun _ he => regularized_integrable hR hbi he j) ht
  simp only [weighted_pairing] at hleft
  exact tendsto_nhds_unique hleft (pairing_tendsto hR hbi hbw j)

theorem MomentIdentity.congr (he : MomentIdentity R h b) {g : ℝ → ℝ}
    (hg : h =ᵐ[volume.restrict (Ioo (-R) R)] g) : MomentIdentity R g b := by
  intro j
  rw [← he j]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  simp only [hx]

/-- Conclusion for a specified interior representative. -/
theorem vanish_of_profile_limit {n : ℕ} {c : ℝ} {p : ℝ[X]} {f : ℝ → ℝ}
    (hR : 0 < R) (hp : p.degree < n) (hs : Supported R f)
    (hg : LocallyIntegrable (conjugateInput f)) (hb : MemLp b 4 volume)
    (hd : WeakDerivative n (conjugateInput f) b)
    (ht : Tendsto (fun ε => eLpNorm (regularized R b ε - h) 4
      (volume.restrict (Ioo (-R) R))) (𝓝[>] 0) (𝓝 0))
    (he : h =ᵐ[volume.restrict (Ioo (-R) R)] profile c p) :
    (∀ x ∈ Ioo (-R) R, profile c p x = 0) ∧ (∀ᵐ x, b x = 0) ∧ ∀ᵐ x, f x = 0 := by
  have hm := (moment_identity_of_L4 hR (hb.restrict _) ht).congr he
  obtain ⟨hh, hb0, hg0⟩ := vanish_of_weak_derivative hR hp hg
    (hb.locallyIntegrable (by norm_num)) hs.conjugateInput hd hm
  exact ⟨hh, hb0, ae_zero_of_conjugateInput hg0⟩

end Stacks.Even
end
