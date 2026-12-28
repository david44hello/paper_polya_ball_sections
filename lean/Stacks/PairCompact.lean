-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Ball
public import Drum.Proofs.ProjectionCompact
public import Drum.Proofs.AxialReal
public import Stacks.PairSpace
@[expose] public noncomputable section

open Drum Drum.Projection MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace Stacks.Pair
open Stationary
variable {n : ℕ} {S : Set (Euc n)} {u v : H n} {a : ℝ}


theorem inverse_integrable (hs : IsFiniteVolOpen S) (hv : Supported S v) :
    Integrable (fun x => decode n v x) := by
  have hi := (indicatorLp hs).integrable_mul (Lp.memLp (decode n v))
  refine hi.congr ?_
  filter_upwards [(ae_restrict_iff' hs.1.measurableSet.compl).mp hv] with x hx
  by_cases he : x ∈ S
  · simp [indicatorU,he]
  · simp [indicatorU,he,hx he]

theorem point_eq (hs : IsFiniteVolOpen S) (hv : Supported S v) :
    profile hs v = 𝓕 (fun x => decode n v x) := by
  funext p
  change inner ℂ (𝓕 ((planeMem hs p).toLp _)) (low v) = _
  have he : low v = 𝓕 (decode n v) := (decoded v).symm
  rw [he,Lp.inner_fourier_eq,L2.inner_def,hatApply]
  apply integral_congr_ae
  filter_upwards [(planeMem hs p).coeFn_toLp,
    (ae_restrict_iff' hs.1.measurableSet.compl).mp hv] with x hpx hx
  rw [hpx,RCLike.inner_apply']
  by_cases hu : x ∈ S
  · simp [planeU,indicatorU,hu,Circle.smul_def,Real.fourierChar_apply,
      ← Complex.exp_conj,map_ofNat,mul_comm]
  · simp [hx hu]

theorem point_ae (hs : IsFiniteVolOpen S) (hv : Supported S v) :
    (low v : Euc n → ℂ) =ᵐ[volume] profile hs v := by
  rw [point_eq hs hv,← decoded]
  exact Axial.fourier_raw (inverse_integrable hs hv) EventuallyEq.rfl

theorem cut (hs : IsFiniteVolOpen S) (hv : Supported S v)
    {E : ℝ} (hE : 0 < E) :
    Integrable (fun ξ => inside E ξ * ‖profile hs v ξ‖ ^ 2) ∧
    (∫ ξ, inside E ξ * ‖profile hs v ξ‖ ^ 2) ≤ E * ‖low v‖ ^ 2 ∧
    E * ‖low v‖^2 - (‖v‖^2 - ‖low v‖^2) ≤ ∫ ξ, inside E ξ * ‖profile hs v ξ‖ ^ 2 := by
  let g := fun ξ => inside E ξ * ‖low v ξ‖ ^ 2
  have he : g =ᵐ[volume] fun ξ => inside E ξ * ‖profile hs v ξ‖ ^ 2 :=
    (point_ae hs hv).mono fun ξ h => by simp only [g,h]
  have hi := (squareInt (low v)).const_mul E
  have hn (p : Euc n) : 0 ≤ g p := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have hl (p : Euc n) : g p ≤ E * ‖low v p‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (sq_nonneg _)) hE.le) (sq_nonneg _)
  have hg : Integrable g := by
    have hm : Measurable g := by
      have hm' := Lp.stronglyMeasurable (low v) |>.measurable
      unfold g inside kinetic
      fun_prop
    apply hi.mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (hn p)]; exact hl p
  rw [← integral_congr_ae he]
  refine ⟨hg.congr he,?_,?_⟩
  · rw [← squareEq,← integral_const_mul]
    exact integral_mono hg hi hl
  · obtain ⟨hk,hk'⟩ := weighted_energy v
    rw [← hk',← squareEq,← integral_const_mul,← integral_sub hi hk]
    refine integral_mono (hi.sub hk) hg fun ξ => ?_
    dsimp only [g]
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- Compactness for the complex zero-extension space, using the truncated
Fourier mass and a uniform bound on the weighted norms. -/
theorem mass_limit (hn : 1 ≤ n) (hs : IsFiniteVolOpen S)
    {f : ℕ → H n} (hf : ∀ j, Supported S (f j)) (hl : WeakLimit f v)
    (h1 : ∀ j, ‖low (f j)‖ ^ 2 = 1) {C : ℝ} (hc : 0 ≤ C) (hb : ∀ j, ‖f j‖ ^ 2 ≤ C) :
    ‖low v‖ ^ 2 = 1 := by
  have hwl : WeakLimit (fun j => low (f j)) (low v) := fun L => hl (L.comp (lowL n))
  refine le_antisymm (hwl.lower (b := fun _ => 1) (fun j => (h1 j).le) tendsto_const_nhds) ?_
  by_contra! hlt
  let E := (C + 1)/(1 - ‖low v‖ ^ 2)
  have hE : 0 < E := div_pos (by positivity) (sub_pos.mpr hlt)
  have he : E * (1 - ‖low v‖ ^ 2) = C + 1 := div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
  let G := fun w : H n => fun ξ => inside E ξ * ‖profile hs w ξ‖ ^ 2
  have ht : Tendsto (fun j => ∫ ξ, G (f j) ξ) atTop (𝓝 (∫ ξ, G v ξ)) := by
    have hi := Integrable.of_integral_ne_zero ((ballMass hn hE).trans_ne (Lpos n hE).ne')
    apply tendsto_integral_of_dominated_convergence (fun p : Euc n => inside E p * vol S)
      (fun j => (cut hs (hf j) hE).1.aestronglyMeasurable) (hi.mul_const _)
    · intro j
      refine Eventually.of_forall fun p => ?_
      have hp : 0 ≤ inside E p := le_max_right _ _
      change ‖inside E p * ‖profile hs (f j) p‖ ^ 2‖ ≤ inside E p * vol S
      rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ hp
      simpa only [h1,mul_one] using profileBound hs (f j) p
    · exact Eventually.of_forall fun p => ((hl.complex (point hs p)).norm.pow 2).const_mul _
  have he' : E-C ≤ ∫ ξ, G v ξ := by
    refine ge_of_tendsto ht (Eventually.of_forall fun j => ?_)
    have h := (cut hs (hf j) hE).2.2
    rw [h1] at h
    exact le_trans (by linarith [hb j]) h
  have ht' := he'.trans (cut hs (supp_weak hs.1.measurableSet hf hl) hE).2.1
  linarith

end Stacks.Pair
