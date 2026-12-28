-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketPlace

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.FreeWave Stacks.Polytope Metric
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Packets
variable {d M : ℕ} {D : Set (Euc d)} {v : Euc d → ℝ} {δ : ℝ}

variable {P : Body d M} {F G H : Place d} {i : Fin P.n} {w : Euc d} {t : ℝ}

def Branch (P : Body d M) (i : Fin P.n) (F G : Place d) : Prop :=
  G = F ∨ G = F.turnAt P i

theorem Branch.value (hb : Branch P i F G) (hg : G.carry v ∈ testFunctions P.region)
    {x : Euc d} (hx : x ∈ P.region) :
    P.oddExtension i (F.carry v) x = G.carry v x := by
  rcases hb with rfl | rfl
  · exact P.odd_inside i hg _ hx
  rw [← P.odd_inside i hg _ hx,Body.oddExtension,Body.oddExtension,
    Place.turn_carry,Place.turn_carry,P.involution]
  ring

theorem Place.free_step (F : Place d) (v : Euc d → ℝ) (w : Euc d) (t : ℝ) (x : Euc d) :
    2 * wave (FreeWave.start (F.carry v)) t x -
      ((F.drift w t).carry v x + (F.drift w (-t)).carry v x) =
      F.carry (defect v t w) x := by
  rw [F.wave_carry,F.drift_carry,F.drift_carry,neg_smul,sub_neg_eq_add,Place.carry,
    Place.carry,defect]
  ring

theorem reflected_step (h : F.carry v ∈ testFunctions P.region)
    (hg : G.carry v ∈ testFunctions P.region) (hh : H.carry v ∈ testFunctions P.region)
    (hp : Branch P i (F.drift w t) G) (hn : Branch P i (F.drift w (-t)) H)
    {x : Euc d} (hx : x ∈ P.region) :
    error (P.oddExtension i (F.carry v)) (G.carry v) (H.carry v) t x =
      P.oddExtension i (F.carry (defect v t w)) x := by
  rw [error,P.wave_odd i h,← hp.value hg hx,← hn.value hh hx]
  simp only [Body.oddExtension,← F.free_step]
  ring

theorem Place.integrable_sq (F : Place d) {f : Euc d → ℝ}
    (hi : Integrable (fun x => f x ^ 2)) : Integrable (fun x => F.carry f x ^ 2) := by
  simp only [carry,mul_pow,F.sign,one_mul]
  exact (measurePreserving_sub_right volume F.c).integrable_comp_of_integrable
    (F.A.measurePreserving.integrable_comp_of_integrable hi)

theorem reflected_cost (hv : v ∈ testFunctions univ) (h : F.carry v ∈ testFunctions P.region)
    (hg : G.carry v ∈ testFunctions P.region) (hh : H.carry v ∈ testFunctions P.region)
    (hp : Branch P i (F.drift w t) G) (hn : Branch P i (F.drift w (-t)) H) :
    (∫ x in P.region, error (P.oddExtension i (F.carry v)) (G.carry v) (H.carry v) t x ^ 2)
      ≤ 4 * ∫ x, defect v t w x ^ 2 := by
  have he := P.odd_sq i _ (F.integrable_sq (defect_sq hv t w))
  rw [F.square] at he
  refine le_trans (le_of_eq (setIntegral_congr_fun P.isOpen.measurableSet ?_)) he
  intro x hx
  exact congrArg (fun z => z ^ 2) (reflected_step h hg hh hp hn hx)

/-- At a grid point it suffices to know that the expanded ball sees
at most one wall and both neighbors are the appropriate images. -/
def Passage (P : Body d M) (δ : ℝ) (w : Euc d) (t : ℝ) (F G H : Place d) : Prop :=
  ∃ (i : Fin P.n) (r : ℝ), 0 < r ∧ δ ≤ r ∧ Real.sqrt d * |t| < r/4 ∧
    (∀ z ∈ ball F.c (6*r), z ∈ P.region ↔ 0 < P.gap i z) ∧
    Branch P i (F.drift w t) G ∧ Branch P i (F.drift w (-t)) H

theorem Passage.step {k : ℝ} (S : Patch.Spectrum P.region k) (hs : Passage P δ w t F G H)
    (h₀ : 0 ≤ δ) (hv : v ∈ testFunctions univ) (hm : tsupport v ⊆ closedBall 0 δ)
    (hf : closedBall F.c δ ⊆ P.region) (hg : closedBall G.c δ ⊆ P.region)
    (hh : closedBall H.c δ ⊆ P.region) :
    ∃ e : Euc d → ℝ, MemLp e 2 ∧
      Advances S (angle P.region t) (F.carry v) (G.carry v) (H.carry v) e ∧
      (∫ x in P.region, e x ^ 2) ≤ 4 * ∫ x, defect v t w x ^ 2 := by
  obtain ⟨i,r,hr,hl,ht,hw,hp,hn⟩ := hs
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from S.dim)
  have ht' := Real.sqrt_pos.mpr hd
  let a := (r/4) / Real.sqrt d
  have ha : Real.sqrt d * a ≤ r/4 := by unfold a;rw [mul_div_cancel₀ _ ht'.ne']
  have ht'' : |t| < a := (lt_div_iff₀ ht').mpr (by rw [mul_comm];exact ht)
  have hc : F.c ∈ closure P.region := by
    exact subset_closure (hf (mem_closedBall_self h₀))
  have hx := F.test hv hm hf
  have hy := G.test hv hm hg
  have hz := H.test hv hm hh
  have hs' : tsupport (F.carry v) ⊆ ball F.c (21/4*r) :=
    (F.support hm).trans (closedBall_subset_ball (by linarith))
  have h := advance_of_wave S (P.odd_test i hx) (P.odd_inside i hx)
    (Body.solution S i hr hc hw ha hx hs') ht'' hy hz
  exact ⟨_,h.1,h.2,reflected_cost hv hx hy hz hp hn⟩

end Stacks.Packets
