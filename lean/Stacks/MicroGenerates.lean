-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroShell

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r : ℝ}

variable {A : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P : ℕ → (ℝ → ℝ) → ℝ → ℝ}

def localSource (F : MovingFrame d) (q : ℕ → ℝ → Euc d → ℂ) (r : ℝ) :=
  ∀ᶠ j in atTop, ∀ x : Euc d, ‖x‖ < r → ∀ t : ℝ, q j t (F.e j x) = 0

def Expansion.source {A C : ℝ} (W : Expansion E r A C) (t : ℝ) :=
  pair (oscillate W.I W.L W.f t) (oscillate W.I W.L W.h t)

theorem Expansion.off {A C : ℝ} (W : Expansion E r A C) {x : Euc d} (hx : ‖x‖ < r) (t : ℝ) :
    W.source t x = 0 := by
  have he (f : ℕ → Euc d → ℝ) (h : ∀ i ∈ W.I, f i x = 0) :
      oscillate W.I W.L f t x = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [h i hi,mul_zero]
  rw [source,pair,he _ (fun i hi => W.realPart.homogeneous i hi x hx),
    he _ (fun i hi => W.imagPart.homogeneous i hi x hx)]
  simp

def Generates (F : MovingFrame d) (E : Set (Euc d)) (r C : ℝ) (R : ℕ → ℝ)
    (g q : ℕ → ℝ → Euc d → ℂ) (P : ℕ → (ℝ → ℝ) → ℝ → ℝ) :=
  ∀ᶠ j in atTop, ∃ W : Expansion (F.e j '' E) (r+2) (2*π*R j) C,
    g j = W.fieldAt ∧ q j = W.source ∧ P j = W.temporalMajorant

variable {F : MovingFrame d} {C : ℝ} {R : ℕ → ℝ} {g q : ℕ → ℝ → Euc d → ℂ}

theorem generate (he : ∀ᶠ j in atTop, Forced (F.e j '' E) (r+2) (2*π*R j) C (g j)) :
    ∃ q P, Generates F E r C R g q P := by
  classical
  have h (j) : ∃ (q : ℝ → Euc d → ℂ) (P : (ℝ → ℝ) → ℝ → ℝ),
      Forced (F.e j '' E) (r+2) (2*π*R j) C (g j) →
      ∃ W : Expansion (F.e j '' E) (r+2) (2*π*R j) C,
        g j = W.fieldAt ∧ q = W.source ∧ P = W.temporalMajorant := by
    by_cases h : Forced (F.e j '' E) (r+2) (2*π*R j) C (g j)
    · obtain ⟨W,hW⟩ := expansion h
      exact ⟨_,_,fun _ => ⟨W,hW,rfl,rfl⟩⟩
    exact ⟨0,0,fun h' => (h h').elim⟩
  choose q P hh using h
  exact ⟨q,P,he.mono hh⟩

theorem Generates.off (h : Generates F E r C R g q P) : localSource F q (r+1) := by
  filter_upwards [h,F.forward.displacement zero_lt_one] with j hj hd x hx t
  obtain ⟨W,_,hw,_⟩ := hj
  rw [hw]
  apply W.off
  have hu := hd x
  rw [dist_eq_norm] at hu
  linarith [norm_sub_norm_le (F.e j x) x]

theorem Generates.thin (h : Generates F E r C R g q P)
    (hR : Tendsto R atTop atTop) (hC : 0 ≤ C) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ThinTime (P ∘ φ) := by
  apply thin_time (D := fun j => F.e (φ j) '' E) (r := r+2) hC
    ((hR.const_mul_atTop (by positivity : 0 < 2*π)).comp hφ.tendsto_atTop)
  filter_upwards [hφ.tendsto_atTop.eventually h] with j hj
  obtain ⟨W,_,_,hW⟩ := hj
  exact ⟨W,hW⟩

end Stacks.Micro
