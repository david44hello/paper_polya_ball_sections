-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Ball
public import Drum.Proofs.ProjectionCompact
public import Drum.Proofs.AxialReal
public import Stacks.PairCompact
@[expose] public noncomputable section

open Drum Drum.Projection MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace Stacks.Pair
open Stationary
variable {n : ℕ} {S : Set (Euc n)} {u v : H n} {a : ℝ}


def output (hs : MeasurableSet S) (a : ℝ) : H n →L[ℝ] H n :=
  (((indicatorL2 S hs).comp (ballFourierMultiplier n a)).restrictScalars ℝ).comp (decode n)

def Q (hs : MeasurableSet S) (a : ℝ) (v : H n) : ℝ :=
  ‖v‖^2 - (1 + a^2) * ‖low v‖^2 + ‖output hs a v‖^2

theorem Q_eq (hs : MeasurableSet S) (a : ℝ) (v : H n) :
    Q hs a v = Ball.form S a (decode n v) := by
  have h : ‖output hs a v‖^2 = Ball.output S a (decode n v) :=
    norm_sq_indicatorL2 S hs (ballFourierMultiplier n a (decode n v))
  rw [Q,h,Ball.form,decoded_energy,norm_decode]
  ring

theorem Q_smul (hs : MeasurableSet S) (a c : ℝ) (v : H n) :
    Q hs a (c • v) = c^2 * Q hs a v := by
  have h : low (c • v) = c • low v := map_smul (lowL n) c v
  simp only [Q,h,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem Supported.smul (hv : Supported S v) (c : ℝ) : Supported S (c • v) := by
  rw [Supported,map_smul]
  filter_upwards [hv,ae_restrict_of_ae (Lp.coeFn_smul c (decode n v))] with x hx he
  rw [he,Pi.smul_apply,hx,smul_zero]

theorem normal (hv : Supported S v) (hne : low v ≠ 0) :
    Supported S (‖low v‖⁻¹ • v) ∧ ‖low (‖low v‖⁻¹ • v)‖^2 = 1 := by
  have h : low (‖low v‖⁻¹ • v) = ‖low v‖⁻¹ • low v := map_smul (lowL n) _ _
  refine ⟨hv.smul _,?_⟩
  simp [h,norm_smul,hne]

theorem multiplier_continuous (n : ℕ) : Continuous (ballFourierMultiplier n) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun a : ℝ => Real.sqrt |a^2-t^2|) ?_ (fun _ => norm_nonneg _)
    (fun x => opNorm_ballFourierMultiplier_sub_le n x t)
  simpa using (show Continuous (fun a : ℝ => Real.sqrt |a^2-t^2|) by fun_prop).tendsto t

theorem continuous_Q (hs : MeasurableSet S) (v : H n) :
    Continuous (fun a => Q hs a v) := by
  have h : Continuous (fun a => output hs a v) := by
    change Continuous (fun a => indicatorL2 S hs (ballFourierMultiplier n a (decode n v)))
    have := multiplier_continuous n
    fun_prop
  unfold Q
  fun_prop

theorem strong_decode {f : ℕ → H n} (hl : WeakLimit f v)
    (h1 : ∀ j, ‖low (f j)‖^2 = 1) (hv : ‖low v‖^2 = 1) :
    Tendsto (fun j => decode n (f j)) atTop (𝓝 (decode n v)) := by
  have ht : Tendsto (fun j => ⟪low v,low (f j)⟫) atTop (𝓝 (1:ℝ)) := by
    have h := hl ((innerSL ℝ (low v)).comp (lowL n))
    change Tendsto _ _ (𝓝 ⟪low v,low v⟫) at h
    rwa [real_inner_self_eq_norm_sq,hv] at h
  have hh : Tendsto (fun j => ‖low (f j) - low v‖^2) atTop (𝓝 0) := by
    have h := (ht.const_mul 2).const_sub 2
    rw [show (2:ℝ) - 2*1 = 0 by norm_num] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [norm_sub_sq_real,h1,hv,real_inner_comm]
    ring
  have hlow : Tendsto (fun j => low (f j)) atTop (𝓝 (low v)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt
  exact ((fourierL2 n).symm.continuous.tendsto _).comp hlow

theorem output_apply (hs : MeasurableSet S) (a : ℝ) (v : H n) :
    output hs a v = indicatorL2 S hs (ballFourierMultiplier n a (decode n v)) := rfl

theorem joint_limit {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X → Y → ℝ) (hc : Continuous (fun z : X × Y => g z.1 z.2))
    {F : ℕ → X} {G : ℕ → Y} {x : X} {y : Y}
    (hx : Tendsto F atTop (𝓝 x)) (hy : Tendsto G atTop (𝓝 y)) :
    Tendsto (fun j => g (F j) (G j)) atTop (𝓝 (g x y)) :=
  (hc.tendsto (x,y)).comp (hx.prodMk_nhds hy)

theorem output_limit (hs : MeasurableSet S) {f : ℕ → H n} {b : ℕ → ℝ}
    (hf : Tendsto (fun j => decode n (f j)) atTop (𝓝 (decode n v)))
    (ha : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun j => ‖output hs (b j) (f j)‖^2) atTop (𝓝 (‖output hs a v‖^2)) := by
  have hc : Continuous (fun t : ℝ × H n =>
      ‖indicatorL2 S hs (ballFourierMultiplier n t.1 t.2)‖^2) := by
    have := multiplier_continuous n
    fun_prop
  simp only [output_apply]
  exact joint_limit (fun b w => ‖indicatorL2 S hs (ballFourierMultiplier n b w)‖^2) hc ha hf

end Stacks.Pair
