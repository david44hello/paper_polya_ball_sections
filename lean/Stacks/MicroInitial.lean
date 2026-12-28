-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroTerminal
public import Stacks.MicroFree

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

open Stacks.Short Stacks.Polytope Stacks.Billiard
variable {U : ℕ → Set (Euc d)} {q R : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (q j))

def Tail (v : Euc d → ℝ) (R : ℕ → ℝ) (w : Euc d) :=
  ∀ δ : ℝ, 0 < δ → ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ j t,
    (∫ ξ in (ball (R j • w) (R j * δ))ᶜ, ‖𝓕 (full v (R j • w) t) ξ‖^2) ≤ b j

theorem local_momentum (dim : 1 ≤ d) (hv : v ∈ testFunctions D) {g : ℕ → ℝ → Euc d → ℂ}
    (h0 : NearZero (fun j t => ∫ x, ‖full v (R j • w) t x - g j t x‖^2))
    (hg : ∀ᶠ j in atTop, ∀ t, Integrable (g j t) ∧ MemLp (g j t) 2)
    (hr : Tendsto R atTop atTop) {p : Euc d} (hp : p ≠ w) :
    ∃ δ : ℝ, 0 < δ ∧ NearZero (fun j t =>
      ∫ ξ in ball (R j • p) (R j * δ), ‖𝓕 (g j t) ξ‖^2) := by
  let δ := dist p w / 2
  have hδ := half_pos (dist_pos.mpr hp)
  obtain ⟨a,ha,b,hb,he⟩ := h0
  have htail : Tail v R w := fun _ h => unbounded_tail dim ⟨hv.1,hv.2.1,subset_univ _⟩ w hr h
  obtain ⟨c,hc,ht⟩ := htail δ hδ
  have hl := (hc.const_mul 2).add (hb.const_mul 2)
  rw [mul_zero,zero_add] at hl
  refine ⟨δ,hδ,a,ha,_,hl,?_⟩
  have hv' : v ∈ testFunctions univ := ⟨hv.1,hv.2.1,subset_univ _⟩
  filter_upwards [he,hg,hr.eventually_gt_atTop 0] with j hj hgj hR t hy
  refine le_trans (remove (full_int dim hv' _ _) (hgj t).1
    (full_lp dim hv' _ _) (hgj t).2 ?_)
    (add_le_add (mul_le_mul_of_nonneg_left (ht j t) zero_le_two)
      (mul_le_mul_of_nonneg_left (hj t hy) zero_le_two))
  intro ξ hξ hξ'
  have hu : dist (R j • p) (R j • w) = R j * dist p w := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hR.le,dist_eq_norm]
  have hd := dist_triangle (R j • p) ξ (R j • w)
  linarith [mem_ball.mp hξ,mem_ball.mp hξ',show δ=dist p w/2 by rfl,dist_comm (R j • p) ξ,
    dist_comm (R j • w) ξ,show R j * δ = R j * dist p w / 2 by unfold δ;ring]

theorem near_momentum (H : LocalWalls U D) (hv : v ∈ testFunctions D) (hw : ‖w‖ = 1)
    (hr : Tendsto R atTop atTop) {p : Euc d} (hp : p ≠ w) :
    ∃ δ : ℝ, 0 < δ ∧ NearZero (fun j t =>
      ∫ ξ in ball (R j • p) (R j * δ), ‖𝓕 (shifted T R v w j t) ξ‖^2) :=
  local_momentum (T 0).dim hv (near_initial T H hv hw hr)
    (.of_forall fun j _ => ⟨signal_int (T j) _ _ _ _,signal_lp (T j) _ _ _ _⟩) hr hp

end Stacks.Micro
