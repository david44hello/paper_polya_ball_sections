-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.AngularRealization
public import Stacks.AngularTransform
@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l j : ℕ} {R a : ℝ} {c : Euc n} {v z : Projection.H n}


theorem physical (hr : 0 < R) (hv : Inside c R v) :
    CompactData volume (closedBall c R) (fun y => v y) := by
  refine ⟨isCompact_closedBall _ _,hv.integrable hr,?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_ball.compl).mp hv] with y hy hn
  exact hy fun h => hn (ball_subset_closedBall h)

def phaseCoeff (a : ℝ) (c p y : Euc n) : ℂ :=
  ((-a * ⟪y-c,p⟫ : ℝ) : ℂ) * Complex.I

def coefficient (a : ℝ) (c : Euc n) (v : Projection.H n) (j : ℕ) (p : Euc n) : ℂ :=
  ∫ y, phaseCoeff a c p y ^ j * v y

theorem coef_cont (hr : 0 < R) (hv : Inside c R v) (a : ℝ) (j : ℕ) :
    Continuous (coefficient a c v j) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h := physical hr hv
  have hc : Continuous (fun z : Euc n × Euc n => phaseCoeff a c z.1 z.2 ^ j) := by
    unfold phaseCoeff; fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod h.compact).exists_bound_of_continuousOn
    hc.continuousOn
  refine continuousAt_of_dominated (F := fun p y => phaseCoeff a c p y ^ j * v y)
    (bound := fun y => C * ‖v y‖) ?_ ?_ (h.int.norm.const_mul C) ?_
  · exact Eventually.of_forall fun t =>
      (h.mul (p := fun y => phaseCoeff a c t y ^ j) (by unfold phaseCoeff; fun_prop)).int.aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds p one_pos] with q hq
    filter_upwards [h.support] with y hy
    by_cases he : y ∈ closedBall c R
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC (q,y) ⟨hq,he⟩) (norm_nonneg _)
    · simp [hy he]
  · exact ae_of_all _ fun y => by unfold phaseCoeff; fun_prop

theorem phase_eq (a : ℝ) (c p y : Euc n) (t : ℝ) :
    (t:ℂ) * phaseCoeff a c p y =
      ((2*π*⟪c,(a/(2*π)) • (t • p)⟫:ℝ):ℂ)*Complex.I +
      ((-2*π*⟪y,(a/(2*π)) • (t • p)⟫:ℝ):ℂ)*Complex.I := by
  unfold phaseCoeff
  simp only [real_inner_smul_right,inner_sub_left]
  rw [← mul_assoc,← Complex.ofReal_mul,← add_mul,← Complex.ofReal_add]
  congr 2
  field_simp
  <;> ring

theorem line_eq (a : ℝ) (c p : Euc n) (v : Projection.H n) (t : ℝ) :
    transform volume (fun y => v y) (phaseCoeff a c p) t =
      Complex.exp ((2*π*⟪c,(a/(2*π)) • (t • p)⟫:ℝ)*Complex.I) *
        signal v ((a/(2*π)) • (t • p)) := by
  rw [transform,signal,Real.fourier_eq',← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [phase_eq,Complex.exp_add,smul_eq_mul,mul_assoc]

def active (a : ℝ) (c : Euc n) (v : Projection.H n) (j : ℕ) : Prop :=
  ∃ θ : Direction n, coefficient a c v j θ.val ≠ 0

theorem exists_active (hn : 1 ≤ n) (ha : 0 < a) (hr : 0 < R)
    (h : Inside c R v) (hv : v ≠ 0) : ∃ j, active a c v j := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_contra! hz
  apply hv
  apply (fourierL2 n).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [h.transform hr,Measure.ae_ne volume (0 : Euc n),Lp.coeFn_zero ℂ 2
    (volume : Measure (Euc n))] with p hp hne hzero
  rw [hp,hzero]
  let θ : Direction n := ⟨‖p‖⁻¹ • p, by simp [Metric.mem_sphere,norm_smul,hne]⟩
  have hc : Continuous (phaseCoeff a c θ.val) := by unfold phaseCoeff; fun_prop
  have ht := (physical hr h).entire hc
  have hj (j) : iteratedDeriv j (transform volume (fun y => v y) (phaseCoeff a c θ.val)) 0 = 0 := by
    rw [(physical hr h).coefficient hc]
    exact by_contra fun hbad => hz j ⟨θ,hbad⟩
  have he := identically_zero ht hj ((2*π/a*‖p‖ : ℝ) : ℂ)
  rw [line_eq,show (a/(2*π)) • ((2*π/a*‖p‖) • θ.val) = p by
    rw [smul_smul,show a/(2*π)*(2*π/a*‖p‖) = ‖p‖ by field_simp]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hne) p] at he
  exact (mul_eq_zero.mp he).resolve_left (Complex.exp_ne_zero _)

end Stacks.Angular
