-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroTransport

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

def restrictWalls (H : LocalWalls U D) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    LocalWalls (U ∘ φ) D where
  smooth j := H.smooth (φ j)
  op := H.op
  F := H.F ∘ φ
  f := H.f
  charts j := H.charts (φ j)
  member j := H.member (φ j)
  limit := H.limit
  jets x c hx n := by
    obtain ⟨y,hy,he⟩ := Short.Convergence.extend_subseq hφ hx
    intro i hi
    simpa only [Function.comp_def,he] using (H.jets y c hy n i hi).comp hφ.tendsto_atTop
  sides x hx := by
    obtain ⟨r,hr,he⟩ := H.sides x hx
    exact ⟨r,hr,hφ.tendsto_atTop.eventually he⟩

def Transport (d : ℕ) :=
  ∀ D : Set (Euc d), IsOpen D → (∃ f, Stretch.Defines D f) →
    ∃ Γ : Travel d, Geometry D Γ ∧
      ∀ (U : ℕ → Set (Euc d)), LocalWalls U D → ∀ q : ℕ → ℝ,
        ∀ T : ∀ j, Patch.Spectrum (U j) (q j), Carries T Γ

theorem Transport.waves (h : Transport d) : InteriorWaves d := by
  intro U D H q T a b ha _
  obtain ⟨Γ,hΓ,hc⟩ := h D H.op ⟨H.f,H.limit⟩
  refine ⟨same Γ a b,same_closed hΓ.closed _ _,?_,?_⟩
  · rintro x hx y hy dir ⟨t,ht,hl⟩
    exact ⟨t,ht,hΓ.tracks x hx y hy _ _ t (ha.trans_le ht.1) hl⟩
  intro dir v hv hm l hl φ hφ
  have hu : ‖dir.val‖ = 1 := Packets.unit dir
  have hv' : v ∈ testFunctions univ := ⟨hv.1,hv.2.1,subset_univ _⟩
  let A := fun j => T (φ j)
  have ht := hl.comp hφ.tendsto_atTop
  obtain ⟨ψ,Z,hψ,hz,he⟩ := hc _ (restrictWalls H hφ) _ A _ ht _
    (shifted_band A hv' _ dir.val)
  let B := fun j => T (φ (ψ j))
  let J := restrictWalls H (hφ.comp hψ)
  have hR := ht.comp hψ.tendsto_atTop
  have hg : Detects (shifted B (l ∘ φ ∘ ψ) v dir.val) (l ∘ φ ∘ ψ) Z := hz
  have hd := hg.exit B he J hv rfl hR hm
  obtain ⟨ρ,hρ,hf⟩ := hd.echo B hv' hu (test_eventually J hv) hR
  exact ⟨ψ ∘ ρ,hψ.comp hρ,hf⟩

theorem models (hd : 2 ≤ d) (iv : LocalDirichlet d)
    (hp : LocalSlices d) (hm : FrozenLaw d) (h : Transport d) : Stretch.ModelEstimates d :=
  general_models hd iv hp hm h.waves

end Stacks.Micro
