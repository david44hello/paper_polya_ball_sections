-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketWeak

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}
open Stacks.Polytope Metric
variable {ω : Direction d} {g : ℝ → ℝ} {b : ℝ}

variable {M : ℕ} {P : ℕ → Body d M} {Q : ℕ → ℝ} {c : Euc d} {δ A : ℝ}

variable {V : ℕ → Euc d → ℝ} {r : ℕ → ℝ}

variable (T : ∀ j, Patch.Spectrum (P j).region (Q j))


/-- Work on a slightly larger ball so that averaging in position
does not require the diagonal bound outside the one-face patch. -/
def clipped (f : ℝ → ℝ) (q : ℝ) :=
  (closedBall (0 : Euc d) (41/8)).indicator
    (fun x => normalized S f q x - D.indicator (fun _ => coefficient d f) x)

theorem near_spot (hV : Focus r V) (hc : c ∈ closedBall (0 : Euc d) 5) :
    ∀ᶠ n in atTop, tsupport (spot c (V n)) ⊆ closedBall 0 (41/8) := by
  filter_upwards [hV.small.eventually (gt_mem_nhds (show (0:ℝ)<1/8 by norm_num))] with n hn
  intro x hx
  exact mem_closedBall.mpr (by
    linarith [mem_closedBall.mp hc,mem_closedBall.mp (spot_support c (hV.support n) hx),
      dist_triangle x c 0])

theorem clip_eq (f : ℝ → ℝ) (q : ℝ) (hV : Focus r V) {n : ℕ}
    (hs : tsupport (spot c (V n)) ⊆ closedBall 0 (41/8))
    (hi : ∀ x ∈ tsupport (spot c (V n)), x ∈ D ↔ c ∈ D)
    (hf : Profile f a) :
    average (V n) (clipped S f q) c =
      average (V n) (normalized S f q) c - D.indicator (fun _ => coefficient d f) c := by
  let v := spot c (V n)
  let b := D.indicator (fun _ => coefficient d f) c
  have hv := spot_test c (hV.test n)
  have hm : Integrable (fun x => v x ^ 2) :=
    (show MemLp v 2 from hv.1.continuous.memLp_of_hasCompactSupport hv.2.1).integrable_sq
  obtain ⟨C,hC⟩ := hv.2.1.exists_bound_of_continuous hv.1.continuous
  have hg : Integrable (fun x => v x ^ 2 * normalized S f q x) := by
    apply (normalized_int S hf q).bdd_mul (c := C^2)
      (hv.1.continuous.pow 2).aestronglyMeasurable
    exact .of_forall fun x => by
      simpa only [v,Pi.pow_apply,Real.norm_eq_abs,abs_pow,sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  have he : (∫ x, v x ^ 2 * b) = b := by rw [integral_mul_const,hV.mass,one_mul]
  refine Eq.trans ?_ ((integral_sub hg (hm.mul_const b)).trans (congrArg (_ - ·) he))
  refine integral_congr_ae (.of_forall fun x => ?_)
  change v x ^ 2 * clipped S f q x = v x ^ 2 * _ - v x ^ 2 * b
  by_cases hx : x ∈ tsupport v
  · rw [clipped,indicator_of_mem (hs hx),mul_sub]
    have hh : D.indicator (fun _ => coefficient d f) x = b := by
      by_cases hz : c ∈ D
      · simp [b,hz,(hi x hx).mpr hz]
      simp [b,hz,mt (hi x hx).mp hz]
    rw [hh]
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem clipping {C : ℝ} (hC : 0 ≤ C) (f : ℝ → ℝ) (q : ℝ) (hf : Profile f a)
    (hb : ∀ᵐ x, ‖x‖ ≤ 41/8 → |normalized S f q x| ≤ C) :
    Integrable (clipped S f q) ∧ (∀ᵐ x, |clipped S f q x| ≤ C + |coefficient d f|) ∧
    (∫ x, |clipped S f q x|) ≤ volume.real (closedBall (0 : Euc d) (41/8)) *
      (C + |coefficient d f|) := by
  let U := closedBall (0 : Euc d) (41/8)
  have hm := S.domain.1.measurableSet
  have hs : MeasurableSet U := isClosed_closedBall.measurableSet
  have hi : Integrable (clipped S f q) :=
    ((normalized_int S hf q).sub ((integrableOn_const S.domain.2.2.ne).integrable_indicator hm)).indicator hs
  have hh : ∀ᵐ x, |clipped S f q x| ≤ C + |coefficient d f| := by
    filter_upwards [hb] with x hx
    by_cases hu : x ∈ U
    · have he := mem_closedBall.mp hu
      rw [dist_zero_right] at he
      rw [clipped,indicator_of_mem hu]
      refine (abs_sub _ _).trans (add_le_add (hx he) ?_)
      by_cases hd : x ∈ D <;> simp [hd]
    rw [clipped,indicator_of_notMem hu,abs_zero]
    positivity
  refine ⟨hi,hh,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (f := fun x => |clipped S f q x|) (fun x hx => by rw [clipped,indicator_of_notMem hx,abs_zero])]
  refine (integral_mono_ae hi.abs.integrableOn (integrableOn_const
    (C := C + |coefficient d f|) isBounded_closedBall.measure_lt_top.ne)
    (ae_restrict_of_ae hh)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]

end Stacks.Packets
