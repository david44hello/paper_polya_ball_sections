-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FreeStep

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace Stacks.FreeWave
variable {d : ℕ} {g : Euc d → ℂ}

def evolve (g : Euc d → ℂ) (t : ℝ) (x : Euc d) :=
  𝓕⁻ (fun ξ => (Real.cos (2*π*t*‖ξ‖) : ℂ) * g ξ) x

theorem local_step (hd : 1 ≤ d) (hg : Integrable g) (h : ℝ) (m : ℕ)
    (x : Euc d) (hz : ∀ y : Euc d, dist y x ≤ m*|h| → 𝓕⁻ g y = 0) :
    𝓕⁻ (fun ξ => multiplier h m ξ * g ξ) x = 0 := by
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    cases m with
    | zero =>
      simp only [multiplier,Nat.cast_zero,zero_mul,Real.cos_zero,Complex.ofReal_one,one_mul]
      exact hz x (by simp)
    | succ n =>
      have hs (y : Euc d) (hy : dist y x ≤ |h|) :
          𝓕⁻ (fun ξ => multiplier h n ξ * g ξ) y = 0 := by
        apply ih n (by omega) y
        intro z hh
        exact hz _ (by push_cast;linarith [dist_triangle z y x])
      have h₁ (i : Fin d) : dist (x + shift i h) x ≤ |h| := by
        rw [dist_eq_norm,add_sub_cancel_left,shift_norm]
      have h₂ (i : Fin d) : dist (x - shift i h) x ≤ |h| := by
        rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,shift_norm]
      have he := zero_step (multiplier_int hg h n) x h (fun i => hs _ (h₁ i))
        (fun i => hs _ (h₂ i))
      cases n with
      | zero =>
        have hh (ξ : Euc d) := Real.cos_arccos (abs_le.mp (bounded hd h ξ)).1
          (abs_le.mp (bounded hd h ξ)).2
        simpa only [multiplier,Nat.cast_zero,zero_mul,Real.cos_zero,Complex.ofReal_one,
          one_mul,Nat.zero_add,Nat.cast_one,hh] using he
      | succ n =>
        have hl := ih n (by omega) x (fun y hy => hz _ (hy.trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ n+1+1)) (abs_nonneg _))))
        rw [inverse] at hl he ⊢
        have hr (ξ : Euc d) : phase x ξ * (multiplier h (n+1+1) ξ * g ξ) =
            2 * (phase x ξ * (↑(step h ξ) * (multiplier h (n+1) ξ * g ξ))) -
              phase x ξ * (multiplier h n ξ * g ξ) := by
          rw [show multiplier h (n+1+1) ξ = 2 * ↑(step h ξ) * multiplier h (n+1) ξ -
            multiplier h n ξ from eq_sub_of_add_eq (recurrence hd h n ξ)]
          ring
        have ht : Integrable (fun ξ => (step h ξ : ℂ) * (multiplier h (n+1) ξ * g ξ)) :=
          (multiplier_int hg h (n+1)).bdd_mul (c := 1) (by unfold step;fun_prop)
            (.of_forall fun ξ => by rw [Complex.norm_real,Real.norm_eq_abs];exact bounded hd _ _)
        simp_rw [hr]
        rw [integral_sub ((integrable ht x).const_mul _) (integrable (multiplier_int hg h n) x),
          integral_const_mul,he,hl,mul_zero,sub_zero]

/-- A finite speed estimate suffices. The harmless dimension factor
comes from propagation by coordinate translations of length |h|. -/
theorem support (hd : 1 ≤ d) (hg : Integrable g) (t : ℝ) (x : Euc d)
    (hz : ∀ y : Euc d, dist y x ≤ Real.sqrt d * |t| → 𝓕⁻ g y = 0) :
    evolve g t x = 0 := by
  let h := fun m : ℕ => Real.sqrt d * t / m
  have ht : Tendsto (fun m : ℕ => 𝓕⁻ (fun ξ => multiplier (h m) m ξ * g ξ) x)
      atTop (𝓝 (evolve g t x)) := by
    unfold evolve
    simp_rw [inverse]
    apply tendsto_integral_of_dominated_convergence (fun ξ => ‖g ξ‖)
    · exact fun m => (integrable (multiplier_int hg _ _) _).aestronglyMeasurable
    · exact hg.norm
    · intro m
      refine .of_forall fun ξ => ?_
      rw [norm_mul,phase_unit,one_mul,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (multiplier_bound _ _ _)
    · exact .of_forall fun ξ => tendsto_const_nhds.mul
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (cheb_limit hd t ξ)).mul tendsto_const_nhds)
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  symm
  apply local_step hd hg (h m) m x
  intro y hy
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  unfold h at hy
  rw [abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_div_cancel₀ _ hp.ne'] at hy
  exact hz y hy

end Stacks.FreeWave
