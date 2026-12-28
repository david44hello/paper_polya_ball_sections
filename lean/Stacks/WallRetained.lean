-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallLimit
public import Stacks.PolyRay

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Edges Stacks.WallCos
namespace Stacks.Polytope
open Sample.Window
variable {d M : ℕ} {P : ℕ → Body (d+1) M} {k : ℕ → ℝ}

namespace Sequence
variable (S : Sequence P k)

theorem seams_mono {φ ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    S.seams (φ ∘ ψ) ⊆ S.seams φ := by
  rintro x ⟨ξ,w,hξ,hw,ht⟩
  exact ⟨ψ ∘ ξ,w,hψ.comp hξ,hw,ht⟩

/-- Compare the positive spectral measures by their smooth traces.
The reference is the actual odd half-space model at the current patch. -/
def LongTime : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ i : (n : ℕ) → Fin (S.Q (φ n)).net.n,
    ∀ a ∈ closure (cell S.G), RegularRestrictions S.G S.L S.T a →
    Tendsto (fun n => S.center (φ n) (i n)) atTop (𝓝 a) →
    ∀ r : ℝ, 0 < r → Tendsto (fun n => S.size (φ n) (i n)) atTop (𝓝 r) →
    (S.seams φ ⊆ exceptionalPlanes S.G S.L) →
    (∀ z, ‖z‖ ≤ 6 * shrinkFactor S.R * r → a + S.T z ∉ S.seams φ) →
    ∀ A : ∀ n, (S.Q (φ n)).Window (i n),
    Compare (fun n => measured (S.Q (φ n)) (i n))
      (fun n => (A n).reference) d (fun n => q (S.Q (φ n)) (i n))

theorem waves_of_comparison (h : S.LongTime) : S.RegularWaves := by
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
  exact ⟨ψ,hψ,S.limit_compare (φ := φ ∘ ψ) l A (hg.comp hψ.tendsto_atTop) H⟩

end Sequence

def Reflections (d M : ℕ) : Prop :=
  ∀ {P : ℕ → Body (d+1) M} {k : ℕ → ℝ} (S : Sequence P k), S.LongTime

theorem compared_weyl (hd : 1 ≤ d) (h : FlatPropagation d) (hr : Reflections d M) :
    UniformWeyl (d+1) M :=
  local_weyl hd h fun S => S.waves_of_comparison (hr S)

theorem compared_three (hm : 4 ≤ M) (h : FlatPropagation 2) (hr : Reflections 2 M)
    (tw : Stretch.PlanarCount) :
    UniformWeyl 3 M ∧ UniformGap M ∧ HighIndex M :=
  local_three hm h (fun S => S.waves_of_comparison (hr S)) tw

end Stacks.Polytope
