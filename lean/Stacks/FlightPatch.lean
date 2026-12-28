-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightNormal
public import Stacks.FlightEdge

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

variable {Y : ℕ → Place d} {x u : Euc d} {i : ∀ j, Fin (P j).n}

variable {s : ℝ} {G : ℕ → ℝ → Place d}

variable {m : ℕ} {B : Mirrors d m} {U Z : Set (Euc d)} {l : Fin m}

variable {W : Planes d M} {D : Directions d M} {L : Stacks.Bounded.Op d}
    {a : Euc d} {r : ℝ}

namespace Moving
variable (H : Moving P W D a L r)

theorem chart_open (W : Planes d M) (a : Euc d) (L : Stacks.Bounded.Op d) (r : ℝ) :
    IsOpen (interiorTable W a L r) :=
  (cell_open W).preimage (show Continuous (chartMap a L r) from by unfold chartMap;fun_prop)

theorem wall_exists (hx : x ∈ frontier (interiorTable W a L r)) :
    chartMap a L r x ∈ closure (cell W) ∧ ∃ k, ⟪W k,chartMap a L r x⟫ = 1 := by
  have hc : Continuous (chartMap a L r) := by unfold chartMap;fun_prop
  have hz : chartMap a L r x ∈ closure (cell W) :=
    closure_minimal (s := interiorTable W a L r) (t := chartMap a L r ⁻¹' closure (cell W))
      (fun _ h => subset_closure h) (isClosed_closure.preimage hc) hx.1
  refine ⟨hz,?_⟩
  by_contra! hn
  apply hx.2
  rw [(chart_open _ _ _ _).interior_eq]
  exact fun k => ((cell_closure _ _).mp hz k).lt_of_ne (hn k)

include H in
theorem limit_side (hz : chartMap a L r x ∈ closure (cell W))
    (ha : x ∉ singular W D a L r) {k : Fin M}
    (hk : ⟪W k,chartMap a L r x⟫ = 1) :
    ∀ᶠ y in 𝓝 x, y ∈ interiorTable W a L r ↔ ⟪W k,chartMap a L r y⟫ < 1 := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ j, ⟪W k,chartMap a L r y⟫ < 1 →
      ⟪W j,chartMap a L r y⟫ < 1 := by
    apply eventually_all.mpr
    intro j
    rcases ((cell_closure _ _).mp hz j).eq_or_lt with hj|hj
    · have he := unique_active H.hw H.hd H.meets ha k j hk hj
      exact .of_forall fun y h => by rwa [he]
    have hc : Continuous (fun y => ⟪W j,chartMap a L r y⟫) := by unfold chartMap;fun_prop
    filter_upwards [(hc.tendsto x).eventually_lt_const hj] with y hy _
    exact hy
  exact hall.mono fun y hy => ⟨fun h => h k,fun h j => hy j h⟩

theorem flat_patch (hz : chartMap a L r x ∈ closure (cell W))
    (ha : x ∉ singular W D a L r) {k : Fin M}
    (hk : ⟪W k,chartMap a L r x⟫ = 1) :
    ∃ p : ℕ → Fin M, (∀ᶠ n in atTop, W (p n) = W k) ∧
      FlatAt P x (fun n => H.index n (p n)) := by
  obtain ⟨R,hR,h⟩ := flat_limit H.hw H.hd H.meets H.bound hz ha k hk
  have hpt := (H.point_limit x).eventually (Metric.ball_mem_nhds _ hR)
  obtain ⟨ρ,hρ,hh⟩ := uniform_ball (A := fun j y => H.point j y ∈ ball (chartMap a L r x) R) hpt
  have : Nonempty (Fin M) := ⟨k⟩
  let p n := Classical.epsilon (fun j => W j = W k ∧
    ∀ y ∈ ball (chartMap a L r x) R, y ∈ cell (H.walls n) ↔ ⟪H.walls n j,y⟫ < 1)
  have hp : ∀ᶠ n in atTop, W (p n) = W k ∧
      ∀ y ∈ ball (chartMap a L r x) R, y ∈ cell (H.walls n) ↔ ⟪H.walls n (p n),y⟫ < 1 :=
    h.mono fun n hn => Classical.epsilon_spec hn
  refine ⟨p,hp.mono (fun _ h => h.1),ρ,hρ,?_⟩
  filter_upwards [hp,hh] with n hn hu y hy
  exact (H.room n y).trans ((hn.2 _ (hu y (ball_subset_closedBall hy))).trans (H.side n _ y).symm)

include H in
theorem scene (h : RegularRestrictions W D L a) (hr : 0 < r)
    {e : Euc d} (he : ‖e‖ = 1) :
    Scene P (interiorTable W a L r) (singular W D a L r) (panels W a L r e he) := by
  refine ⟨chart_open _ _ _ _,fun x hx => H.thick hx,fun x hx ha => ?_⟩
  obtain ⟨hz,k,hk⟩ := wall_exists hx
  obtain ⟨p,hp,hf⟩ := H.flat_patch hz ha hk
  have hn := projected_ne h hr hk
  refine ⟨k,fun n => H.index n (p n),panel_hit he hn hk,?_,hf,
    H.normals hp hn he,H.offsets hp hn he⟩
  exact (H.limit_side hz ha hk).mono fun y hy => hy.trans (panel_side he hn y).symm

include H in
theorem paths (hd : 2 ≤ d) (h : RegularRestrictions W D L a) (hr : 0 < r) :
    Paths P := by
  let j : Fin (P 0).n := ⟨0,(P 0).npos⟩
  have hs := H.scene h hr ((P 0).unit j)
  intro b
  filter_upwards [ae_restrict_of_ae (almost_off h hr)] with c hc
  by_cases hi : c ∈ interiorTable W a L r
  · exact Or.inl (hs.inside hd h hr hi b)
  right
  change ¬ (∀ i, ⟪W i,chartMap a L r c⟫ < 1) at hi
  push Not at hi
  obtain ⟨i,hi⟩ := hi
  exact H.exterior (lt_of_le_of_ne hi (hc i).symm)

end Moving
end Stacks.Packets
