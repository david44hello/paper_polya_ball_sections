-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PaperBasis
public import Stacks.PartASmooth
public import Stacks.ProductScale
public import Stacks.Universal
public import Stacks.PolytopeArea

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Polya.Spectral
namespace Polya
variable {d n M : ℕ}

def Domain.original (U : Domain) : Stacks.Domain :=
  ⟨U.dim,U.hd,U.carrier,U.good⟩

def Polytope.Body.original (P : Polytope.Body d M) : Stacks.Polytope.Body d M :=
  ⟨P.n,P.npos,P.bound,P.normal,P.offset,P.unit,P.inside,P.bounded⟩

namespace Stretch
def Test.original (x : Test d) : Stacks.Stretch.Test d :=
  ⟨x.hd,x.U,x.hU,x.A,x.k,x.hk⟩

def testOf (x : Stacks.Stretch.Test d) : Test d :=
  ⟨x.hd,x.U,x.hU,x.A,x.k,x.hk⟩

def Frame.original (F : Frame d) : Stacks.Stretch.Frame d :=
  ⟨F.m,F.p,F.hm,F.hp,F.dim,F.B,F.sorted,F.first,F.chart,F.metric⟩

def frameOf (F : Stacks.Stretch.Frame d) : Frame d :=
  ⟨F.m,F.p,F.hm,F.hp,F.dim,F.B,F.sorted,F.first,F.chart,F.metric⟩

theorem main_iff {C : Family d} {q : ℕ} : Main C q ↔ Stacks.Stretch.Main C q := by
  constructor
  · rintro ⟨L,ε,hε,h⟩
    exact ⟨L,ε,hε,fun x => h (testOf x)⟩
  rintro ⟨L,ε,hε,h⟩
  exact ⟨L,ε,hε,fun x => h x.original⟩

theorem fixed_iff : FixedConvex d ↔ Stacks.Stretch.FixedConvex d := by
  constructor
  · intro h V hV hc
    obtain ⟨L,hL⟩ := h V hV hc
    exact ⟨L,fun x => hL (testOf x)⟩
  intro h V hV hc
  obtain ⟨L,hL⟩ := h V hV hc
  exact ⟨L,fun x => hL x.original⟩

theorem uniform_iff : UniformConvex d ↔ Stacks.Stretch.UniformConvex d :=
  ⟨fun h C hc cv => main_iff.mp (h C hc cv),fun h C hc cv => main_iff.mpr (h C hc cv)⟩

theorem profiles_eq (C : Family d) (q : ℕ) :
    Infimum.profiles C q = Stacks.Infimum.profiles C q := by
  ext a
  constructor
  · rintro ⟨U,hU,F,hF,k,hk,he⟩
    exact ⟨U,hU,F.original,hF,k,hk,he⟩
  rintro ⟨U,hU,F,hF,k,hk,he⟩
  exact ⟨U,hU,frameOf F,hF,k,hk,he⟩

theorem deficits_eq (C : Family d) (q : ℕ) (L : ℝ) :
    Infimum.deficits C q L = Stacks.Infimum.deficits C q L := by
  ext a
  constructor
  · rintro ⟨x,hx,he,hl,ha⟩
    exact ⟨x.original,hx,he,hl,ha⟩
  rintro ⟨x,hx,he,hl,ha⟩
  exact ⟨testOf x,hx,he,hl,ha⟩

end Stretch
end Polya
