-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Ball
public import Drum.Proofs.ProjectionCompact
public import Drum.Proofs.AxialReal
public import Stacks.PairCrossing
@[expose] public noncomputable section

open Drum Drum.Projection MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace Stacks.Pair
open Stationary
variable {n : ℕ} {S : Set (Euc n)} {u v : H n} {a : ℝ}


def bilinear (hs : MeasurableSet S) (a : ℝ) (u v : H n) :=
  ⟪u,v⟫ - (1 + a^2) * ⟪low u,low v⟫ + ⟪output hs a u,output hs a v⟫

theorem line (hs : MeasurableSet S) (a t : ℝ) (u v : H n) :
    Q hs a (u + t • v) = Q hs a u + 2 * t * bilinear hs a u v + t^2 * Q hs a v := by
  have he : low (u + t • v) = low u + t • low v := by
    change lowL n _ = _
    rw [map_add,map_smul]
    rfl
  simp only [Q,bilinear,he,map_add,map_smul,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
    real_inner_smul_right,mul_pow,sq_abs]
  ring

theorem null (hs : MeasurableSet S) (hu : Supported S u) (hq : Q hs a u = 0)
    (h : ∀ w, Supported S w → 0 ≤ Q hs a w) (hv : Supported S v) :
    bilinear hs a u v = 0 := by
  have hn (t : ℝ) : 0 ≤ Q hs a u + 2*t*bilinear hs a u v + t^2 * Q hs a v := by
    rw [← line]
    apply h
    rw [mask_iff hs,map_add,map_add,(mask_iff hs).mp hu,(mask_iff hs).mp (hv.smul t)]
  let f := fun t : ℝ => Q hs a u + 2*t*bilinear hs a u v + t^2 * Q hs a v
  have hm : IsLocalMin f 0 := (Eventually.of_forall fun t => by
    change f 0 ≤ f t
    simpa [f,hq] using hn t)
  have hd : HasDerivAt f (2*bilinear hs a u v) 0 := by
    unfold f
    convert (show HasDerivAt (fun t : ℝ => Q hs a u + 2*t*bilinear hs a u v + t^2 * Q hs a v)
      _ 0 from by
      exact (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (bilinear hs a u v)
        |>.const_add (Q hs a u)).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (Q hs a v))) using 1
    norm_num
  exact (mul_eq_zero.mp (hm.hasDerivAt_eq_zero hd)).resolve_left (by norm_num)

/-- Direct zero crossing in the full complex form domain of the ball.
All linear variations are taken over the reals. -/
def Stationary (hs : MeasurableSet S) (a : ℝ) (v : H n) : Prop :=
  0 < a ∧ Supported S v ∧ ‖low v‖^2 = 1 ∧ Q hs a v = 0 ∧
    ∀ w : H n, Supported S w → bilinear hs a v w = 0

theorem exists_stationary (hn : 1 ≤ n) (hs : IsFiniteVolOpen S)
    (ha : 0 ≤ a) (hv : Ball.SupportedH1 S v) (hne : v ≠ 0)
    (h : Ball.form S a v ≤ 0) :
    ∃ b u, Stationary hs.1.measurableSet b u := by
  obtain ⟨w,rfl⟩ := lift hv.1
  have hne' : low w ≠ 0 := by
    intro hz
    exact hne (norm_eq_zero.mp (by rw [norm_decode,hz,norm_zero]))
  rw [← Q_eq hs.1.measurableSet] at h
  obtain ⟨b,hb,u,hu,h1,hq,hw⟩ := critical hn hs
    ⟨_,normalize _ ha (supp_iff.mpr hv) hne' h⟩
  exact ⟨b,u,hb,hu,h1,hq,fun _ hy => null _ hu hq hw hy⟩

theorem estimate (hn : 1 ≤ n)
    (h : ∀ c : Euc n, ∀ r : ℝ, 0 < r → ∀ b v,
      ¬ Stationary (Metric.isOpen_ball (x := c) (ε := r)).measurableSet b v) :
    Ball.Estimate n := by
  intro c r a hr ha v hv hne
  by_contra! hf
  have hs : IsFiniteVolOpen (Metric.ball c r) :=
    ⟨Metric.isOpen_ball,Metric.measure_ball_pos volume c hr,measure_ball_lt_top⟩
  obtain ⟨b,u,hu⟩ := exists_stationary hn hs ha hv hne hf
  exact h c r hr b u hu

end Stacks.Pair
