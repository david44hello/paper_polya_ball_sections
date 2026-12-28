-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeShift

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Edges
namespace Stacks.Polytope
open Sample.Window
variable {d M : ℕ} {P : ℕ → Body (d+1) M} {k : ℕ → ℝ}

namespace Sequence
variable (S : Sequence P k)
  {φ : ℕ → ℕ} (i : (j : ℕ) → Fin (S.Q (φ j)).net.n)

def ShiftTests (A : ∀ n, (S.Q (φ n)).Window (i n)) :=
  ∃ (B : Edges.Band) (b : ℝ), 0 < b ∧ B.R*b = duration d ∧ ∀ T : ℝ, b ≤ T →
    Tendsto (fun j => (A j).compare (B.tailProfile b T)) atTop (𝓝 0) ∧
    Tendsto (fun j => (A j).compare (B.guardProfile T)) atTop (𝓝 0)

theorem limit_shift (A : ∀ j, (S.Q (φ j)).Window (i j))
    (hg : Tendsto (fun j => k (φ j) * (S.patches (φ j)).g (i j)) atTop atTop)
    (h : S.ShiftTests i A) :
    Tendsto (fun j => S.relative (φ j) (i j)) atTop (𝓝 0) := by
  obtain ⟨B,b,hb,he,H⟩ := h
  have hq := S.high_q i hg
  apply S.limit_difference i A hg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : Tendsto (fun T : ℝ => price B (d+1) T * referenceBound d) atTop (𝓝 0) := by
    unfold price
    rw [show (0:ℝ) = 0 * referenceBound d from (zero_mul _).symm]
    exact (tendsto_const_nhds.div_atTop tendsto_id).mul_const _
  have hl : 0 < ε/3 := by positivity
  obtain ⟨T,hT,hc⟩ := ((eventually_ge_atTop b).and (hp.eventually (gt_mem_nhds hl))).exists
  obtain ⟨h₁,h₂⟩ := H T hT
  filter_upwards [(hq.const_mul_atTop hb).eventually (eventually_ge_atTop 1),
    Metric.tendsto_nhds.mp h₁ _ hl,Metric.tendsto_nhds.mp h₂ _ hl] with j hj h₃ h₄
  rw [Real.dist_eq,sub_zero] at h₃ h₄ ⊢
  exact ((A j).compare_bound B hb hT he hj).trans_lt (by linarith only [h₃,h₄,hc])

/-- Only a pair of frequency-edge tests at each fixed propagation
time remain. The small comparison time is fixed by the short theorem. -/
def Shifted : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ i : (n : ℕ) → Fin (S.Q (φ n)).net.n,
    ∀ a ∈ closure (cell S.G), RegularRestrictions S.G S.L S.T a →
    Tendsto (fun n => S.center (φ n) (i n)) atTop (𝓝 a) →
    ∀ r : ℝ, 0 < r → Tendsto (fun n => S.size (φ n) (i n)) atTop (𝓝 r) →
    (S.seams φ ⊆ exceptionalPlanes S.G S.L) →
    (∀ z, ‖z‖ ≤ 6 * shrinkFactor S.R * r → a + S.T z ∉ S.seams φ) →
    ∀ A : ∀ n, (S.Q (φ n)).Window (i n), S.ShiftTests i A

theorem waves_of_shift (h : S.Shifted) : S.RegularWaves := by
  intro φ hφ i a ha hreg hc r hr hs ht hm
  have hg := S.high_g i hφ hr hs
  obtain ⟨ψ,hψ,hw⟩ := extraction_of_frequently_atTop (hg.eventually_gt_atTop 1).frequently
  let l := fun n => i (ψ n)
  have hh (n : ℕ) : Nonempty ((S.Q (φ (ψ n))).Window (l n)) := by
    let Q := S.Q (φ (ψ n))
    have hi : (k (φ (ψ n)))⁻¹ < Q.patches.g (l n) := by
      rw [inv_lt_iff_one_lt_mul₀ Q.H.k_pos,mul_comm]
      exact hw n
    obtain ⟨m,hf⟩ := Q.flat hi
    exact Q.window _ (l := m) hf
  let A := fun n => (hh n).some
  have H := h (φ ∘ ψ) (hφ.comp hψ) l a ha hreg (hc.comp hψ.tendsto_atTop) r hr
    (hs.comp hψ.tendsto_atTop) ((S.seams_mono hψ).trans ht)
    (fun z hz h' => hm z hz (S.seams_mono hψ h')) A
  exact ⟨ψ,hψ,S.limit_shift (φ := φ ∘ ψ) l A (hg.comp hψ.tendsto_atTop) H⟩

end Sequence

def ShiftedTrace (d M : ℕ) : Prop :=
  ∀ {P : ℕ → Body (d+1) M} {k : ℕ → ℝ} (S : Sequence P k), S.Shifted

theorem shifted_weyl (hd : 1 ≤ d) (h : ShiftedTrace d M) :
    UniformWeyl (d+1) M :=
  local_weyl hd (flat _) fun S => S.waves_of_shift (h S)

theorem shifted_three (hm : 4 ≤ M) (h : ShiftedTrace 2 M) (tw : Stretch.PlanarCount) :
    UniformWeyl 3 M ∧ UniformGap M ∧ HighIndex M :=
  local_three hm (flat _) (fun S => S.waves_of_shift (h S)) tw

end Stacks.Polytope
