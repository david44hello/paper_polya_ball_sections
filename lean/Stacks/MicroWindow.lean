-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroClear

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

theorem WindowLaw.clear (h : WindowLaw d) (hd : 2 ≤ d) (H : LocalWalls U D)
    (hs : Standard D) (hc : AdmitsCaps D) : Separated T D := by
  rcases hs with ⟨w,hw,he⟩|⟨A,z,rfl⟩
  · exact cylinder_clear T H h hc hw he
  obtain ⟨Γ,hΓ,hg⟩ := h _ (ell_smooth H)
  intro a b ha hb
  have hs : Standard (ell A z) := .inr ⟨A,z,rfl⟩
  refine ⟨same Γ a b,same_closed hΓ.closed _ _,
    hs.diagonal hd H.op (same_closed hΓ.closed a b) ?_,?_⟩
  · rintro x hx dir ⟨t,ht,hl⟩
    have hp := ha.trans_le ht.1
    obtain ⟨X,V,hX,h₁,h₂,h₃,h₄,_⟩ := hΓ.tracks x hx x hx _ _ t hp hl
    exact ⟨t,hp,X,V,hX,h₁,h₂,h₃,h₄⟩
  intro dir v hv hm l hl φ hφ
  obtain ⟨r,hr,hu⟩ := room hv b
  exact scatter_part T H dir hv hg hr hb (fun _ _ => Iff.rfl) hu hm l hl φ hφ

theorem WindowLaw.packets (h : WindowLaw d) (hd : 2 ≤ d) :
    PacketPropagation d := by
  intro σ hs _ P _ hD H _ T
  obtain ⟨φ,y,b,hφ,hb,hy,hr⟩ := H.limit_units hs
  obtain ⟨W⟩ := H.local_walls y hφ hb hy hr hD
  have he := h.clear (fun j => T (φ j)) hd W (H.region_standard y hb) (region_caps H y hb)
  refine ⟨φ,hφ,he.regular _ W.op W.inside ?_⟩
  filter_upwards [H.wall_null y hb] with x hx hw
  obtain ⟨r,hp,hu⟩ := H.local_sides hφ hb hy hr x hx
  exact ⟨r,hp,hu.mono fun _ hj _ hz hm => hw ((hj _ hz).mp hm)⟩

theorem window_models (hd : 2 ≤ d) (iv : LocalDirichlet d)
    (hp : LocalSlices d) (hm : FrozenLaw d) (h : WindowLaw d) : Stretch.ModelEstimates d :=
  packet_models hd iv (local_bounds hd hp hm) (h.packets hd)

end Stacks.Micro
