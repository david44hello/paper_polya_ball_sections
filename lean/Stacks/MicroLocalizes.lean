-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroCropExit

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

variable {E : Set (Euc d)} {Γ : Travel d} {r a b : ℝ}

/-- A compact model equipped with a closed relation of unit-speed
paths. The two endpoint velocities may be different. -/
structure UnitPaths (E : Set (Euc d)) (Γ : Travel d) : Prop where
  closed : IsClosed Γ
  tracks : ∀ x ∈ E, ∀ y ∈ E, ∀ v w : Euc d, ∀ t : ℝ, 0 < t →
    (x,y,v,w,t) ∈ Γ → ∃ X V : ℝ → Euc d, Track E X V ∧ X 0 = x ∧
      V 0 = v ∧ X t = y ∧ V t = w ∧ ∀ s ∈ Icc 0 t, dist (X s) x ≤ s

def ReturnsToInitial (Z : Front d) (Γ : Travel d) (r : ℝ) :=
  ∀ (t : ℝ) (y p : Euc d), ‖y‖ + |t| < r → (t,y,p) ∈ Z → ‖p‖ = 1 → ∃ x u : Euc d,
    (0,x,u) ∈ Z ∧ ((x,y,u,p,|t|) ∈ Γ ∨ (y,x,p,u,|t|) ∈ Γ)

def Localizes (E : Set (Euc d)) (Γ : Travel d) :=
  ∀ r : ℝ, 0 < r → ∀ U : ℕ → Set (Euc d), (∀ j, Stretch.Smooth (U j)) →
    ∀ (A : Identifies U E (r+4)) (B : Screen d r), ∀ (q : ℕ → ℝ) (T : ∀ j, Patch.Spectrum (U j) (q j)),
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ g, InBand T R g →
    ∃ (ψ : ℕ → ℕ) (Z : Front d), StrictMono ψ ∧
      Detects (crop A B g ∘ ψ) (R ∘ ψ) Z ∧ ReturnsToInitial Z Γ r

def WindowLaw (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E → ∃ Γ : Travel d, UnitPaths E Γ ∧ Localizes E Γ

theorem local_scatter (H : LocalWalls U D)
    (hv : v ∈ testFunctions D) (dir : Direction d) (hl : Tendsto R atTop atTop)
    (hg : Localizes E Γ) (hr : 0 < r) (hb : 0 < b)
    (he : ∀ x : Euc d, ‖x‖ ≤ r+4 → (x ∈ E ↔ x ∈ D))
    (hu : ∀ x ∈ tsupport v, ‖x‖ + b < r)
    (hm : ∀ x ∈ tsupport v, ∀ y ∈ tsupport v, (x,y,dir) ∉ same Γ a b) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ t : ℝ, |2*π*t| ∈ Icc a b →
        Tendsto (fun j => together (T (ψ j)) v (R (ψ j) • dir.val) t) atTop (𝓝 0) := by
  obtain ⟨K,hK,hKD,hKr,hvK⟩ := witness_set H hv hb hu
  obtain ⟨F,hF⟩ := identify H hK hKD he
  obtain ⟨C⟩ := screen d r
  have hv' : v ∈ testFunctions univ := ⟨hv.1,hv.2.1,subset_univ _⟩
  have hw : ‖dir.val‖ = 1 := Packets.unit dir
  obtain ⟨ψ,Z,hψ,hz,hp⟩ := hg r hr U H.smooth F C _ T R hl _ (shifted_band T hv' R dir.val)
  let B := fun j => T (ψ j)
  let J := restrictWalls H hψ
  have hR := hl.comp hψ.tendsto_atTop
  let g := shifted T R v dir.val
  have hd : Detects (crop F C g ∘ ψ) (R ∘ ψ) Z := hz
  have hk : tsupport v ⊆ K := hvK.trans interior_subset
  have heq : ∀ᶠ j in atTop, ∀ x ∈ tsupport v, F.e j x = x :=
    hF.mono fun _ hj _ hx => hj _ (hk hx)
  have h0 := (crop_initial T F C H hv hw hl hKr hvK hF).comp hψ
  have hint := hψ.tendsto_atTop.eventually (crop_int F C g
    (fun j t => ⟨signal_int (T j) _ _ _ _,signal_lp (T j) _ _ _ _⟩))
  have ht : dissipates (g ∘ ψ) (R ∘ ψ) v dir.val a b := by
    refine crop_dissipates F C hψ (hk.trans hKr) heq ?_
    apply hd.scan v hv'
    intro t h y hy hy'
    obtain ⟨x,u,hx,hi⟩ := hp t y _ ((add_le_add_right h.2 _).trans_lt (hu y hy)) hy' hw
    obtain ⟨hx',rfl⟩ := hd.origin (T 0).dim hv hR h0 hint hx
    rcases hi with hi|hi
    · exact hm _ hx' _ hy ⟨|t|,h,hi⟩
    exact hm _ hy _ hx' ⟨|t|,h,hi⟩
  have ht' : dissipates (shifted B (R ∘ ψ) v dir.val) (R ∘ ψ) v dir.val a b := ht
  obtain ⟨ρ,hρ,hf⟩ := ht'.echo B hv' hw (test_eventually J hv) hR
  exact ⟨ψ ∘ ρ,hψ.comp hρ,hf⟩

end Stacks.Micro
