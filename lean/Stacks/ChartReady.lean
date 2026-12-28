-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlattenBounds
public import Stacks.HeightProjection
public import Stacks.ShortTest

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Metric
open scoped ContDiff RealInnerProductSpace NNReal
namespace Stacks.Short
variable {d : ℕ} {f : Euc d → ℝ} {e x a : Euc d} {b m r : ℝ}


def prepared (D : Set (Euc d)) (a : Euc d) (r : ℝ) (n : ℕ) (C : ℝ) :=
  Disjoint (ball a (6*r)) (frontier D) ∨
    ∃ (e : Euc d) (g : OpenPartialHomeomorph (Euc d) (Euc d)),
      ‖e‖ = 1 ∧ g.source = ball a (6*r) ∧ ContDiff ℝ ∞ g ∧
      (∀ x, dropAxis e (g x) = dropAxis e x) ∧
      (∀ x ∈ ball a (5*r), closedBall (g x) (r/2) ⊆ g.target) ∧
      ∀ x ∈ g.source, (x ∈ D ↔ 0 < ⟪e,g x⟫) ∧
        ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1/2 ∧
        ContDiffAt ℝ ∞ g.symm (g x) ∧
        ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ C ∧
          ‖iteratedFDeriv ℝ i g.symm (g x)‖ ≤ C

/-- A uniform bound for a finite number of derivatives of any forward
flattening, with a single constant valid for every allowed normal. -/
theorem forward_control (_hr : 0 < r) (a : Euc d) (hm : 0 < m)
    {p : ℕ → Euc d → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (p j))
    (h : Controlled p (ball a (6*r))) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ ball a (6*r), ‖z‖ ≤ C ∧
      ∀ e : Euc d, ‖e‖ = 1 → ∀ b, m ≤ b → ∀ i : ℕ, i ≤ n →
        ‖iteratedFDeriv ℝ i (flatten (p j) e b) z‖ ≤ C := by
  choose L hL using h
  have hid : ContDiff ℝ ∞ (id : Euc d → Euc d) := contDiff_id
  choose K hK using fun i : ℕ => (isCompact_closedBall a (6*r)).exists_bound_of_continuousOn
    (hid.continuous_iteratedFDeriv (by simp : (i : WithTop ℕ∞) ≤ ∞)).continuousOn
  let F := fun i => 2*K i + m⁻¹ * L i
  obtain ⟨C,hC⟩ := ((Set.finite_Iic n).image F).bddAbove
  refine ⟨max (6*r+‖a‖) C,?_⟩
  have hh := (eventually_all_finite (Set.finite_Iic n)).mpr (fun i _ => hL i)
  filter_upwards [hh] with j hj z hz
  refine ⟨le_trans ?_ (le_max_left _ _),fun e he b hb i hi => ?_⟩
  · linarith [norm_sub_norm_le z a,dist_eq_norm z a,mem_ball.mp hz]
  refine (flatten_bound (hf j) he hm hb i z).trans (le_trans ?_ (le_max_right _ _))
  refine le_trans ?_ (hC (mem_image_of_mem F (show i ∈ Iic n from hi)))
  exact add_le_add (mul_le_mul_of_nonneg_left (hK i z (ball_subset_closedBall hz)) (by norm_num))
    (mul_le_mul_of_nonneg_left (hj i hi _ hz) (inv_pos.mpr hm).le)

/-- Quantitative inverse function theorem in the form needed here. -/
def InverseControl (d : ℕ) :=
  ∀ (n : ℕ) (C : ℝ), ∃ K : ℝ, ∀ g : OpenPartialHomeomorph (Euc d) (Euc d),
    ContDiff ℝ ∞ g → ∀ x ∈ g.source,
    ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1/2 → ‖x‖ ≤ C →
    (∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ C) →
    ContDiffAt ℝ ∞ g.symm (g x) ∧ ‖iteratedFDeriv ℝ n g.symm (g x)‖ ≤ K

theorem prepare_charts (hi : InverseControl d) (hr : 0 < r) (hm : 0 < m)
    {p : ℕ → Euc d → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (p j))
    {D : ℕ → Set (Euc d)}
    (hs : ∀ j, ∀ x ∈ ball a (6*r), x ∈ D j ↔ 0 < p j x)
    (ho : ∀ᶠ j in atTop, Oriented (D j) (p j) a r m)
    (h : Controlled p (ball a (6*r))) (n : ℕ) :
    ∃ K : ℝ, ∀ᶠ j in atTop, prepared (D j) a r n K := by
  obtain ⟨C,hC⟩ := forward_control hr a hm hf h n
  choose L hL using fun i => hi i C
  obtain ⟨K,hK⟩ := ((Set.finite_Iic n).image L).bddAbove
  refine ⟨max C K,?_⟩
  filter_upwards [ho,hC] with j hj hc
  rcases hj with hj|⟨e,b,he,hb,hj⟩
  · exact .inl hj
  have hp := hm.trans_le hb
  obtain ⟨g,hg,hsource,hroom⟩ := flatten_partial (hf j) he hp hj
  have hsm : ContDiff ℝ ∞ g := by rw [hg];exact flatten_smooth (hf j) _ _
  refine .inr ⟨e,g,he,hsource,hsm,(by rw [hg]; exact drop_flatten he _ _),hroom,fun z hz => ?_⟩
  have ha := hsource.le hz
  have hcl : ‖fderiv ℝ g z - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1/2 := by
    rw [hg]; exact flatten_close (hf j) he hp (hj z ha)
  have hh : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g z‖ ≤ C := by
    rw [hg];exact (hc z ha).2 e he b hb
  have hinv (i) (h' : i ≤ n) := hL i g hsm z hz hcl (hc z ha).1 fun l hl => hh l (hl.trans h')
  refine ⟨?_,hcl,(hinv n le_rfl).1,fun i hi' => ⟨(hh i hi').trans (le_max_left _ _),
    (hinv i hi').2.trans ((hK (mem_image_of_mem L hi')).trans (le_max_right _ _))⟩⟩
  rw [hs j _ ha,← flatten_side he hp,hg]

end Stacks.Short
