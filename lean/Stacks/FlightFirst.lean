-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightLeg
public import Stacks.PolyAccum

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

def Enter (U : Set (Euc d)) (x u : Euc d) :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), x + h • u ∈ U

theorem line_limit (x u : Euc d) :
    Tendsto (fun h : ℝ => x + h • u) (𝓝[>] 0) (𝓝 x) := by
  simpa using (show Continuous (fun h : ℝ => x + h • u) from by
    fun_prop).continuousWithinAt (x := 0) (s := Ioi (0:ℝ)) |>.tendsto

theorem inside_enter (ho : IsOpen U) (hx : x ∈ U) (u : Euc d) : Enter U x u :=
  (line_limit x u).eventually (ho.mem_nhds hx)

theorem Enter.first (H : Enter U x u) (ho : IsOpen U) {L : ℝ}
    (h : ¬ ∀ r ∈ Ioc 0 L, x + r • u ∈ U) :
    ∃ r ∈ Ioc 0 L, x + r • u ∈ frontier U ∧ ∀ h ∈ Ioo 0 r, x + h • u ∈ U := by
  push Not at h
  obtain ⟨τ,hτ,hout⟩ := h
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp H
  let line := fun r : ℝ => x + r • u
  have hc : Continuous line := by unfold line;fun_prop
  let J := Icc a L ∩ line ⁻¹' Uᶜ
  have ht : a ≤ τ := le_of_not_gt fun hl => hout (h ⟨hτ.1,hl⟩)
  have hk : IsCompact J := isCompact_Icc.inter_right (ho.isClosed_compl.preimage hc)
  obtain ⟨r,hr,hm⟩ := hk.exists_isMinOn (show J.Nonempty from ⟨τ,⟨ht,hτ.2⟩,hout⟩)
    continuous_id.continuousOn
  have hp : 0 < r := ha.trans_le hr.1.1
  have he : ∀ b ∈ Ioo 0 r, line b ∈ U := by
    intro b hb
    rcases lt_or_ge b a with hl|hl
    · exact h ⟨hb.1,hl⟩
    by_contra hn
    exact hb.2.not_ge (hm (show b ∈ J from ⟨⟨hl,hb.2.le.trans hr.1.2⟩,hn⟩))
  have hy : line r ∈ closure U :=
    mem_closure_of_tendsto (hc.continuousWithinAt (x := r) (s := Iio r)).tendsto
      ((show ∀ᶠ z in 𝓝[<] r, z ∈ Ioo 0 r from Ioo_mem_nhdsLT hp).mono he)
  exact ⟨r,⟨hp,hr.1.2⟩,⟨hy,fun h => hr.2 (interior_subset h)⟩,he⟩

theorem extend {word : List (Fin m)} (h : Flight B word c w s x u) {r : ℝ}
    (hr : 0 ≤ r) : Flight B word c w (s+r) (x+r • u) u := by
  induction h with
  | free ht =>
    rw [add_assoc,← add_smul]
    exact .free (add_nonneg ht hr)
  | bounce ha hit _ ih =>
    rw [add_assoc]
    exact .bounce ha hit ih

theorem reflect_end {word : List (Fin m)} (h : Flight B word c w s x u)
    (hl : ⟪B.normal l,x⟫ = B.offset l) :
    Flight B (word ++ [l]) c w s x (B.reflect l u) := by
  induction h with
  | @free x v r hr =>
    simpa using (Flight.bounce (P := B) (w := []) (i := l) (x := x) (v := v)
      (s := r) hr hl (Flight.free (t := 0) le_rfl))
  | bounce ha hit _ ih =>
    exact .bounce ha hit (ih hl)

end Stacks.Packets
