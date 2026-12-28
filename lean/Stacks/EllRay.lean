-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EllTravel

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real
open scoped RealInnerProductSpace
namespace Stacks.Billiard

variable {d : ℕ}
variable (T : Shape d) (p : State d)

def reflected (n v : Euc d) := v - (2*⟪n,v⟫ / ‖n‖^2) • n

/-- The last segment may terminate in the interior. The recursive
condition requires the next actual boundary point and applies the
specular rule in the original metric. -/
inductive Ray (T : Shape d) : State d → ℕ → ℝ → State d → Prop where
  | free {x v : Euc d} {t : ℝ} (ht : 0 ≤ t) :
      Ray T (x,v) 0 t (x + t • T v,v)
  | contact {x v : Euc d} {t s : ℝ} {u : State d} {n : ℕ}
      (ht : 0 < t) (hw : ‖x+t • T v‖ = 1)
      (rest : Ray T (x+t • T v,reflected (normal T (x+t • T v)) v) n s u) :
      Ray T (x,v) (n+1) (t+s) u

variable {T p} {u : State d} {n : ℕ} {t : ℝ}

theorem Valid.reflected_eq (h : Valid T p) :
    (hit T p,reflected (normal T (hit T p)) p.2) = bounce T p := by
  have ht : ⟪normal T (hit T p),p.2⟫ = Real.sqrt (discr T p) := by
    rw [normal,ContinuousLinearMap.adjoint_inner_left]
    exact h.at_hit
  rw [reflected,ht]
  rfl

theorem Ray.velocity (h : Ray T p n t u) (hp : Valid T p) :
    u.2 = ((bounce T)^[n] p).2 := by
  induction h with
  | free => rfl
  | @contact x v t s u n ht hw rest ih =>
    have he := hp.unique_time ht hw
    have hh : (x+t • T v,reflected (normal T (x+t • T v)) v) = bounce T (x,v) := by
      rw [he]
      exact hp.reflected_eq
    rw [Function.iterate_succ_apply,← hh]
    exact ih (hh.symm ▸ hp.advance)

theorem no_phase (T : Shape d) (hd : 2 ≤ d) (a : Euc d) {v : Euc d} (hv : v ≠ 0) :
    ∀ᵐ z : Euc d ∂volume, a + T z ∈ Metric.ball (0 : Euc d) 1 →
      ∀ n : ℕ, ∀ t : ℝ, 0 < t → ¬ Ray T (a + T z,v) n t (a + T z,v) := by
  filter_upwards [no_return T hd a hv] with z hz hin n t ht h
  have hp : Valid T (a + T z,v) := ⟨hv,Or.inl (by simpa using hin)⟩
  cases n with
  | zero =>
    have h' : a + T z = a + T z + t • T v := by
      have hfree : ∀ p u : State d, Ray T p 0 t u → u.1 = p.1 + t • T p.2 := by
        rintro _ _ h₁
        cases h₁
        rfl
      exact hfree _ _ h
    have hh := add_left_cancel (show a + T z + (0 : Euc d) = a + T z + t • T v by
      simpa only [add_zero] using h')
    exact (smul_ne_zero ht.ne' ((map_ne_zero_iff T T.injective).mpr hv)) hh.symm
  | succ n => exact hz hin n (h.velocity hp).symm

end Stacks.Billiard
