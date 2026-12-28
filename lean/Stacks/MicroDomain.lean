-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroForms

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r C : ℝ}
    {A R : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}
    {F : MovingFrame d} {g q : ℕ → ℝ → Euc d → ℂ} {φ : ℕ → ℕ}

variable {I : Finset ℕ} {L : ℕ → ℝ} {u f : ℕ → Euc d → ℝ}
    {v w : Euc d → ℝ} {a : ℝ}

theorem ZeroBoundary.add (hv : ZeroBoundary E v) (hw : ZeroBoundary E w) :
    ZeroBoundary E (fun x => v x + w x) := by
  obtain ⟨z,hz,hg⟩ := hv
  obtain ⟨y,hy,hk⟩ := hw
  refine ⟨fun n => z n + y n,hz.add hy,fun i => ?_⟩
  obtain ⟨p,hp⟩ := hg i
  obtain ⟨q,hq⟩ := hk i
  have he (n) : pd i (z n + y n).val = fun x => pd i (z n).val x + pd i (y n).val x := by
    funext x
    change pd i ((z n).val + (y n).val) x = _
    rw [pd,fderiv_add ((z n).property.1.differentiable (by simp) x)
      ((y n).property.1.differentiable (by simp) x)]
    rfl
  refine ⟨fun x => p x + q x,?_⟩
  simp_rw [he]
  exact hp.add hq

theorem ZeroBoundary.zero : ZeroBoundary E 0 := by
  have he : LimitL2 (fun _ => (0 : Euc d → ℝ)) 0 := by
    refine ⟨fun _ => MemLp.zero,MemLp.zero,?_⟩
    simp [mass]
  refine ⟨fun _ => 0,he,fun i => ⟨0,?_⟩⟩
  change LimitL2 (fun _ => pd i (0 : Euc d → ℝ)) 0
  have hz : pd i (0 : Euc d → ℝ) = 0 := by ext x; simp [pd]
  rwa [hz]

theorem linear_domain (hu : ∀ i ∈ I, ZeroBoundary E (u i)) (c : ℕ → ℝ) :
    ZeroBoundary E (linear I c u) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [show linear ∅ c u = 0 by funext x; simp [linear]]
    exact ZeroBoundary.zero
  | @insert i J h ih =>
    have he : linear (insert i J) c u = fun x => c i * u i x + linear J c u x := by
      funext x
      rw [linear,Finset.sum_insert h]
      rfl
    rw [he]
    exact ((hu i (Finset.mem_insert_self _ _)).scale (c i)).add
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

def acceleration (I : Finset ℕ) (L : ℕ → ℝ) (u : ℕ → Euc d → ℝ) (t : ℝ) :=
  linear I (fun i => -Real.cos (L i*t)*L i^2) u

theorem speed_deriv (t : ℝ) (x : Euc d) :
    HasDerivAt (fun s => speedField I L u s x) (acceleration I L u t x) t := by
  have hh i : HasDerivAt (fun s => -Real.sin (L i*s)*L i*u i x)
      (-Real.cos (L i*t)*L i^2*u i x) t := by
    convert ((((hasDerivAt_id' t).const_mul (L i)).sin.neg.mul_const (L i)).mul_const (u i x)) using 1
    ring
  exact HasDerivAt.fun_sum (fun i _ => hh i)

end Stacks.Micro
