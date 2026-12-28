-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxProof
public import Stacks.FaceLimit
public import Stacks.PolytopeProfiles

@[expose] public noncomputable section
open Drum Set MeasureTheory Filter Topology
namespace Stacks.Boxes
open Stretch Infimum

variable {m p : ℕ} {X : Set (Euc m)} {k : ℝ}

/-- On a convex section the outer domains can be homothetic copies. -/
theorem outer_convex (hm : 0 < m) (hp : 0 < p) (hu : IsBoundedPosOpen X)
    (hc : Convex ℝ X) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : Set (Euc m), IsBoundedPosOpen Y ∧ closure X ⊆ Y ∧
      sectionSum p Y k ≤ sectionSum p X k + ε := by
  obtain ⟨a,ha⟩ := nonempty_of_measure_ne_zero hu.2.2.ne'
  have ht : Tendsto (fun r : ℝ => sectionSum p X (r*k)) (𝓝 1) (𝓝 (sectionSum p X k)) := by
    have h := sections_continuous hm hp hu.1 hu.2.1 k
    have ht' : Tendsto (fun r : ℝ => r*k) (𝓝 1) (𝓝 k) := by
      simpa using (continuous_id.continuousAt (x := (1 : ℝ))).tendsto.mul_const k
    exact h.tendsto.comp ht'
  obtain ⟨r,hr,hr'⟩ := Face.after_one (ht.eventually_lt_const (lt_add_of_pos_right _ he))
  have hr₀ := zero_lt_one.trans hr
  have hi : interior (closure X) = X := by
    rw [hc.interior_closure_eq_interior_of_nonempty_interior
      (by rw [hu.1.interior_eq]; exact ⟨a,ha⟩),hu.1.interior_eq]
  have hs := Face.outer (K := closure X) (a := a) (by rwa [hi]) hc.closure hr
  rw [hi] at hs
  have hy := Tubes.shrink_good hu a hr₀
  refine ⟨_,hy,hs,le_trans ?_ hr'.le⟩
  let D : Stacks.Domain := ⟨m,hm,X,hu.isFiniteVolOpen⟩
  let s := D.active ((r*k)^2)
  have hb (j) (hj : dirichletEig0 (shrink a r X) j < k^2) : j ∈ s := by
    rw [Tubes.shrink_eig a hr₀,div_lt_iff₀ (sq_pos_of_pos hr₀)] at hj
    apply D.mem_active.mpr
    rw [mul_pow,mul_comm]
    exact hj
  rw [sections_eq hp hy hb,sections_eq hp hu (s := s) (fun _ => D.mem_active.mpr)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (c_pos p).le
  unfold modes
  apply Real.rpow_le_rpow (le_max_right _ _) _ (by positivity)
  rw [Tubes.shrink_eig a hr₀]
  apply max_le _ (le_max_right _ _)
  have hh : k^2 - dirichletEig0 X j / r^2 = ((r*k)^2 - dirichletEig0 X j) / r^2 := by
    field_simp
  rw [hh]
  exact (div_le_iff₀ (sq_pos_of_pos hr₀)).mpr ((le_max_left _ _).trans
    (le_mul_of_one_le_right (le_max_right _ _) (one_lt_pow₀ hr (by decide)).le))

theorem regular_convex (hm : 0 < m) (hp : 0 < p) (T : Polytope.Table m p) (k : ℝ) :
    ∀ᵐ y, Regular T.V y k := by
  have hc : Convex ℝ T.base := T.convex.linear_image (LinearMap.snd ℝ _ _)
  have he : ∀ᵐ y, y ∉ frontier T.base := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using hc.addHaar_frontier volume
  filter_upwards [he] with y hy
  by_cases hb : y ∈ T.base
  · have hn := T.fiber_nonempty hb
    have hu : IsBoundedPosOpen (T.fiber y) :=
      ⟨T.fiber_open y,T.fiber_bounded y,(T.fiber_open y).measure_pos volume hn⟩
    refine ⟨(T.fiber_closure hb).symm.subset,fun ε hε => ?_⟩
    obtain ⟨Y,hY,hs,h⟩ := outer_convex (k := k) hm hp hu (T.fiber_convex y) hε
    exact ⟨Y,hY.1,hY.2.1,hs,h⟩
  have hh : slice (closure T.V) y = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hz := image_closure_subset_closure_image continuous_snd
      (mem_image_of_mem Prod.snd (show (x,y) ∈ closure T.V from hx))
    exact hy ⟨hz,fun h => hb (interior_subset h)⟩
  have hz : slice T.V y = ∅ :=
    eq_empty_of_forall_notMem fun x hx => hb ⟨(x,y),hx,rfl⟩
  refine ⟨by rw [hh]; exact empty_subset _,fun ε he => ?_⟩
  exact ⟨∅,isOpen_empty,Bornology.isBounded_empty,by simp [hz],
    by rw [density,hz]; exact le_add_of_nonneg_right he.le⟩

end Stacks.Boxes
