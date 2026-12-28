-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyClearance
public import Stacks.LocalInputs

@[expose] public noncomputable section

open Drum Set Filter Topology
namespace Stacks.Polytope
variable {d M : ℕ} {P : ℕ → Body d M} {k : ℕ → ℝ}

namespace Sequence
variable (S : Sequence P k)

/-- Refined local estimate with genuine clearance of the initial window.
Only limits of intersections present at finite stages are used here. -/
def RegularWaves : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ i : (n : ℕ) → Fin (S.Q (φ n)).net.n,
    ∀ a ∈ closure (cell S.G), RegularRestrictions S.G S.L S.T a →
    Tendsto (fun n => S.center (φ n) (i n)) atTop (𝓝 a) →
    ∀ r : ℝ, 0 < r → Tendsto (fun n => S.size (φ n) (i n)) atTop (𝓝 r) →
    (S.seams φ ⊆ exceptionalPlanes S.G S.L) →
    (∀ z, ‖z‖ ≤ 6 * shrinkFactor S.R * r → a + S.T z ∉ S.seams φ) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => S.relative (φ (ψ n)) (i (ψ n))) atTop (𝓝 0)

theorem refined (hw : S.RegularWaves) : S.Refined := by
  intro δ hd φ hφ i hi a ha hreg ht
  have hm (n) : S.size (φ n) (i n) ∈ Icc δ S.R := by
    refine ⟨(le_div_iff₀ (S.Q _).H.x.short_pos).mpr ?_, S.size_le _ _⟩
    exact (mul_le_mul_of_nonneg_left (S.Q _).H.lower hd.le).trans (hi n).le
  obtain ⟨r,hr,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq hm
  have hp := hd.trans_le hr.1
  let j := fun n => i (ψ n)
  have h := hφ.comp hψ
  have hl := S.clearance (i := j) h hd (fun n => hi (ψ n)) (ht.comp hψ.tendsto_atTop) hlim
  obtain ⟨ξ,hξ,hc⟩ := hw _ h j a ha hreg (ht.comp hψ.tendsto_atTop) r hp hlim
    (S.thin h) (fun _ hz => S.margin hp hl hz)
  exact ⟨ψ ∘ ξ,hψ.comp hξ,hc⟩

end Sequence

def Waves (d M : ℕ) : Prop :=
  ∀ {P : ℕ → Body d M} {k : ℕ → ℝ} (S : Sequence P k), S.Flat ∧ S.RegularWaves

theorem Waves.inputs (hw : Waves d M) : LocalCount.PolyInputs d M :=
  fun S => ⟨(hw S).1,S.refined (hw S).2⟩

theorem sharp_weyl (hd : 2 ≤ d) (hw : Waves d M) : UniformWeyl d M :=
  weyl hd (LocalCount.poly hw.inputs)

theorem sharp_three (hM : 4 ≤ M) (hw : Waves 3 M) (tw : Stretch.PlanarCount) :
    UniformWeyl 3 M ∧ UniformGap M ∧ HighIndex M :=
  three hM (LocalCount.poly hw.inputs) tw

end Stacks.Polytope
