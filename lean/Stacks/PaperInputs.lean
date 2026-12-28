-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PaperLinks

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Polya.Spectral
namespace Polya
variable {d n M : ℕ}

def spectrumOf {D : Set (Euc d)} {k : ℝ} (S : Stacks.Patch.Spectrum D k) :
    Patch.Spectrum D k :=
  ⟨S.dim,S.domain,S.b,S.φ,⟨⟨S.basis.mem,S.basis.unit,S.basis.bound,S.basis.orth⟩,
    S.basis.rep,S.basis.off⟩⟩

theorem Short.LocalDirichlet.original (h : Short.LocalDirichlet d) :
    Stacks.Short.LocalDirichlet d :=
  fun hd a r hr D q S η => h hd a r hr D q (fun j => spectrumOf (S j)) η

theorem Short.LocalSlices.original (h : Short.LocalSlices d) : Stacks.Short.LocalSlices d :=
  fun hd a r hr D q S => h hd a r hr D q (fun j => spectrumOf (S j))

theorem Short.FrozenLaw.original (h : Short.FrozenLaw d) : Stacks.Short.FrozenLaw d :=
  fun hd a r hr D q S η => h hd a r hr D q (fun j => spectrumOf (S j)) η

namespace Micro
variable {E : Set (Euc d)} {r A C : ℝ} {I : Finset ℕ} {L : ℕ → ℝ} {u f : ℕ → Euc d → ℝ}

def movingOf (F : Stacks.Micro.MovingFrame d) : MovingFrame d :=
  ⟨F.e,F.smooth,F.forward,F.backward⟩

theorem flatOf {F : Stacks.Micro.MovingFrame d} (h : Stacks.Micro.ApproachesFlat F) :
    ApproachesFlat (movingOf F) := ⟨h.smooth,h.positive,h.limit⟩

theorem GraphTrace.original (h : GraphTrace d) : Stacks.Micro.GraphTrace d :=
  fun E hE F hF => h E hE (movingOf F) (flatOf hF)

theorem componentOf (h : Stacks.Micro.Component E r A C I L u f) :
    Component E r A C I L u f := ⟨h.condition,h.source,h.homogeneous,h.equation,h.size⟩

def seriesOf (W : Stacks.Micro.Expansion E r A C) : Expansion E r A C :=
  ⟨W.I,W.L,W.u,W.z,W.f,W.h,W.band,componentOf W.realPart,componentOf W.imagPart⟩

def normalOf {W : Stacks.Micro.Expansion E r A C} {M : ℝ}
    (T : Stacks.Micro.NormalData W M) : NormalData (seriesOf W) M :=
  ⟨T.p,T.s,T.first,T.second,T.graph₁,T.graph₂⟩

theorem controlOf (h : Stacks.Micro.EnergyControl I L u f A C) :
    EnergyControl I L u f A C := ⟨h.mass_bound,h.source,h.velocity,h.gradient⟩

theorem solutionOf (h : Stacks.Micro.Solution E I L u f) : Solution E I L u f :=
  ⟨h.boundary,h.velocity,h.second,h.equation⟩

theorem DirichletMeasures.original (h : DirichletMeasures d) :
    Stacks.Micro.DirichletMeasures d := by
  intro E hE r hr F hF R hR C hC g q w P Q hT
  have hu : HasTrace (movingOf F) E r C R g q w Q := by
    obtain ⟨M,hM,he⟩ := hT
    refine ⟨M,hM,?_⟩
    filter_upwards [he] with j hj
    obtain ⟨W,T,hg,hq,hw,_,hQ,hb,h₁,h₂⟩ := hj
    exact ⟨seriesOf W,normalOf T,hg,hq,hw,(fun ψ _ => congrFun hQ ψ),⟨controlOf hb.1,controlOf hb.2⟩,
      solutionOf h₁,solutionOf h₂⟩
  obtain ⟨φ,μ,ρ,ν,m,hφ,hm,hp,hj,hd⟩ :=
    h E hE r hr (movingOf F) (flatOf hF) R hR C hC g q w Q hu
  exact ⟨φ,μ,ρ,ν,m,hφ,hm,⟨hp.space,hp.position,hp.frequency⟩,hj,
    ⟨hd.finite,hd.wallFinite,hd.base,hd.interior,hd.boundary,hd.lift,hd.transport⟩⟩

theorem Orbit.original {B : Set ℝ} {X V : ℝ → Euc d} (h : Orbit E B X V) :
    Stacks.Micro.Orbit E B X V := ⟨h.continuous,h.speed,h.regular,h.broken⟩

theorem Propagates.original (h : Propagates d) : Stacks.Micro.Propagates d := by
  intro E hE
  obtain ⟨Γ,⟨hc,hr⟩,ht⟩ := h E hE
  refine ⟨Γ,⟨hc,?_⟩,?_⟩
  · intro x hx y hy v w t h₁ h₂
    obtain ⟨B,X,V,hv,he⟩ := hr x hx y hy v w t h₁ h₂
    exact ⟨B,X,V,hv.original,he⟩
  intro R hR μ ν hw t y p τ hp hu hy
  have hf : Flux E R μ ν :=
    ⟨hw.finite,hw.wallFinite,hw.characteristic,hw.wall,hw.equation⟩
  obtain ⟨B,X,V,hv,he⟩ := ht R hR μ ν hf t y p τ hp hu hy
  exact ⟨B,X,V,hv.original,he⟩
end Micro
end Polya
