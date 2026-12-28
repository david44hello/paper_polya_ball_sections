-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxShape

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
namespace Stacks.Boxes
open Stretch

variable {d m p : ℕ} {V : Set (Euc m × Euc p)} {R : Run d m p}

theorem density_integrable (hm : 0 < m) (hp : 0 < p)
    (ho : IsOpen V) (hb : Bornology.IsBounded V) (k : ℝ) :
    Integrable (density V k) := by
  rcases V.eq_empty_or_nonempty with rfl | hn
  · have he : density (∅ : Set (Euc m × Euc p)) k = 0 := by
      funext y
      simp [density,slice,sectionSum,rieszMean]
    rw [he]
    exact integrable_zero _ _ _
  let F := Infimum.plain (d := m+p) rfl hm hp
  let U := Infimum.coords (m := m) (p := p) (d := m+p) rfl ⁻¹' V
  have hU : IsBoundedPosOpen U := by
    have hh := region_good (d := m+p) rfl (ContinuousLinearEquiv.refl ℝ _) ho hb hn
    exact hh
  have he : density V k = F.density U k := by
    funext y
    have hf : slice V y = F.fiber U y := by
      ext z
      change (z,y) ∈ V ↔ Infimum.coords (m := m) (p := p) (d := m+p) rfl
        ((Infimum.coords rfl).symm (z,y)) ∈ V
      rw [ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (fun S => sectionSum p S k) hf
  rw [he]
  exact (Infimum.approximate F hU k).1

namespace Shape
variable (H : Shape R V)
include H

theorem enclosure : ∃ K, Nonempty (R.Enclosure K (density V R.h)) := by
  obtain ⟨r,hr,hs⟩ := H.bounded.closure.subset_ball_lt 0 0
  let X := Metric.ball (0 : Euc m) r
  let Y := Metric.ball (0 : Euc p) r
  let K := Metric.closedBall (0 : Euc p) r
  have ht : closure V ⊆ X ×ˢ Y := by
    intro z hz
    have h := Metric.mem_ball.mp (hs hz)
    rw [Prod.dist_eq,max_lt_iff] at h
    exact ⟨h.1,h.2⟩
  have ha := H.outer _ ht (Metric.isOpen_ball.prod Metric.isOpen_ball)
  refine ⟨K,⟨⟨X,Metric.isOpen_ball,Metric.isBounded_ball,isCompact_closedBall _ _,
    ha.mono (fun _ h => h.trans (Set.prod_mono Subset.rfl Metric.ball_subset_closedBall)),
    density_integrable R.hm R.hp H.opened H.bounded _,?_,?_⟩⟩⟩
  · intro z hz
    have he : slice V z = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      hz (Metric.ball_subset_closedBall (ht (show (x,z) ∈ closure V from subset_closure hx)).2)
    simp [density,he,sectionSum,rieszMean]
  intro z
  exact ⟨Infimum.sections_nonneg _ _ _,mono R.hm R.hp (slice_open H.opened z)
    Metric.isOpen_ball Metric.isBounded_ball
    (fun x hx => (ht (show (x,z) ∈ closure V from subset_closure hx)).1) _⟩

/-- The bounded-frequency law follows from regular sections almost everywhere.
Both the asymmetric perturbations of the domains and the expansion rates
are free to vary along the given sequence. -/
theorem law (hr : ∀ᵐ y, Regular V y R.h) :
    Tendsto R.seq atTop (𝓝 (∫ z, density V R.h z)) := by
  obtain ⟨K,⟨B⟩⟩ := H.enclosure
  exact B.converge (hr.mono fun _ h => H.at_regular h)

theorem brackets (hr : ∀ᵐ y, Regular V y R.h) {q : ℕ → ℝ}
    (hq : R.seq =ᶠ[atTop] q) : Nonempty (Brackets q (density V R.h)) :=
  Run.brackets (density_integrable R.hm R.hp H.opened H.bounded _) ((H.law hr).congr' hq)

end Shape
end Stacks.Boxes
