-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MirrorWave
public import Stacks.PacketReal

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace FourierTransform ContDiff
namespace Stacks.FreeWave

variable {d : ℕ} {u v : Euc d → ℝ} {D E : Set (Euc d)}

theorem wave_mul (c : ℝ) (v : Euc d → ℝ) (t : ℝ) (x : Euc d) :
    wave (start (fun y => c * v y)) t x = c * wave (start v) t x := by
  have he (ξ) : start (fun y => c * v y) ξ = (c:ℂ) * start v ξ := by
    simp only [start,toC,Real.fourier_eq',Complex.ofReal_mul,smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)
  have h : 𝓕⁻ (times (cosine t) (start (fun y => c * v y))) x =
      (c:ℂ) * 𝓕⁻ (times (cosine t) (start v)) x := by
    rw [inverse,inverse,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [times,he]
    ring
  rw [wave,wave,value,value,h,Complex.re_ofReal_mul]

theorem wave_sub (hu : u ∈ testFunctions D) (hv : v ∈ testFunctions E) (t : ℝ) (x : Euc d) :
    wave (start (fun y => u y - v y)) t x = wave (start u) t x - wave (start v) t x := by
  have he (ξ) : start (fun y => u y - v y) ξ = start u ξ - start v ξ := by
    simp only [start,Real.fourier_eq',smul_eq_mul,toC,Complex.ofReal_sub,mul_sub]
    let a (y : Euc d) := Complex.exp ((-2 * π * ⟪y, ξ⟫ : ℝ) * Complex.I)
    have hi {f : Euc d → ℝ} {U : Set (Euc d)} (h : f ∈ testFunctions U) :
        Integrable (fun y => a y * (f y : ℂ)) :=
      (input_int h).bdd_mul (c := 1) (by unfold a;fun_prop)
        (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
    exact integral_sub (hi hu) (hi hv)
  have hi {f : Euc d → ℝ} {U : Set (Euc d)} (h : f ∈ testFunctions U) :=
    integrable ((start_moments h).times (u := cosine t) (by unfold cosine freq;fun_prop)
      0 (cosine_bound t)).int x
  rw [wave,wave,wave,value,value,value,inverse,inverse,inverse,← Complex.sub_re,
    ← integral_sub (hi hu) (hi hv)]
  simp only [times,he,mul_sub]

end Stacks.FreeWave
namespace Stacks.Polytope.Body
open Stacks.FreeWave
variable {d M : ℕ} (P : Body d M) (i : Fin P.n) {v : Euc d → ℝ}

theorem image_test {D : Set (Euc d)} (hv : v ∈ testFunctions D) :
    v ∘ P.image i ∈ testFunctions univ := by
  refine ⟨hv.1.comp (P.image_smooth i),?_,subset_univ _⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (hv.2.1.isCompact.image (P.image_isometry i).continuous) ?_
  intro x hx
  exact ⟨P.image i x,subset_tsupport _ hx,P.involution _ _⟩

theorem wave_odd {D : Set (Euc d)} (hv : v ∈ testFunctions D) (t : ℝ) (x : Euc d) :
    wave (start (P.oddExtension i v)) t x =
      P.oddExtension i (wave (start v) t) x := by
  refine (wave_sub hv (P.image_test i hv) t x).trans ?_
  have he := turn (fun y => v (y + P.mirrors.shift i)) (P.mirrors.reflect i) t x
  rw [move] at he
  exact congrArg (fun z => wave (start v) t x - z) he

theorem image_sq (h : Euc d → ℝ) :
    (∫ x, h (P.image i x)^2) = ∫ x, h x^2 :=
  (P.image_volume i).integral_comp (P.image_isometry i).isClosedEmbedding.measurableEmbedding
    (fun x => h x ^ 2)

theorem odd_sq (h : Euc d → ℝ) (hi : Integrable (fun x => h x ^ 2)) :
    (∫ x in P.region, P.oddExtension i h x ^ 2) ≤ 4 * ∫ x, h x ^ 2 := by
  have hj : Integrable (fun x => h (P.image i x)^2) :=
    (P.image_volume i).integrable_comp_of_integrable hi
  have hb : (∫ x in P.region, P.oddExtension i h x ^ 2) ≤
      ∫ x in P.region, 2 * (h x ^ 2 + h (P.image i x)^2) := by
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      ((hi.add hj).const_mul 2).integrableOn (.of_forall fun x => ?_)
    simp only [oddExtension]
    nlinarith [sq_nonneg (h x + h (P.image i x))]
  refine hb.trans ((setIntegral_le_integral ((hi.add hj).const_mul 2)
    (.of_forall fun x => mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (sq_nonneg _)))).trans_eq ?_)
  simp only [integral_const_mul,Pi.add_apply,integral_add hi hj,P.image_sq]
  ring

end Stacks.Polytope.Body
