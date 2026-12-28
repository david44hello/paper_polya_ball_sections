-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxWeyl

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Stacks.Boxes
open Stretch Infimum

variable {d m p : ℕ} {X : Set (Euc m)} {O : Set (Euc p)}

def rect (h : m+p=d) (X : Set (Euc m)) (O : Set (Euc p)) :=
  (coords h) ⁻¹' (X ×ˢ O)

theorem rect_open (h : m+p=d) (hx : IsOpen X) (ho : IsOpen O) :
    IsOpen (rect h X O) := (hx.prod ho).preimage (coords h).continuous

theorem rect_bdd (h : m+p=d) (hx : Bornology.IsBounded X) (ho : Bornology.IsBounded O) :
    Bornology.IsBounded (rect h X O) := by
  refine ((coords h).symm.toContinuousLinearMap.lipschitzWith.isBounded_image
    (hx.prod ho)).subset ?_
  exact fun z hz => ⟨coords h z,hz,(coords h).symm_apply_apply _⟩

theorem rect_good (h : m+p=d) (hx : IsBoundedPosOpen X) (ho : IsBoundedPosOpen O) :
    IsBoundedPosOpen (rect h X O) := by
  have ht := rect_open h hx.1 ho.1
  refine ⟨ht,rect_bdd h hx.2.1 ho.2.1,ht.measure_pos _ ?_⟩
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hx.2.2.ne'
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero ho.2.2.ne'
  exact ⟨(coords h).symm (x,z),by simp [rect,hx,hz]⟩

/-- The long block need not be rectangular or homothetic. -/
theorem rect_limit (h : m+p=d) (hm : 0 < m) (hp : 0 < p)
    (hx : IsOpen X) (hb : Bornology.IsBounded X) (ho : IsOpen O) (hb' : Bornology.IsBounded O)
    {A : ℕ → Stretch.Map p} (hA : Expands A) (k : ℝ) :
    Tendsto (fun j => count (rect h X (A j '' O)) k / jac (A j)) atTop
      (𝓝 (sectionSum p X k * vol O)) := by
  rcases X.eq_empty_or_nonempty with rfl | hn
  · simp [rect, count, dirichletCount, sectionSum, rieszMean]
  rcases O.eq_empty_or_nonempty with rfl | hn'
  · simp [rect, vol, count, dirichletCount]
  have hx' : IsBoundedPosOpen X := ⟨hx,hb,hx.measure_pos _ hn⟩
  have ho' : IsBoundedPosOpen O := ⟨ho,hb',ho.measure_pos _ hn'⟩
  let D : Stacks.Domain := ⟨m,hm,X,hx'.isFiniteVolOpen⟩
  rw [sections_eq hp hx' (s := D.active (k^2)) (fun _ => D.mem_active.mpr),
    Finset.mul_sum, Finset.sum_mul]
  have ht (i) (hi : i ∈ D.active (k^2)) :
      Tendsto (fun j => (dirichletCount (A j '' O) (D.leftOver (k^2) i) : ℝ) / jac (A j)) atTop
        (𝓝 (c p * modes p X k i * vol O)) := by
    have he := (D.leftOver_bounds hi).1
    rw [modes, max_eq_left (show 0 ≤ k^2 - dirichletEig0 X i from he.le)]
    exact longitudinal hp ho' hA he
  refine (tendsto_finsetSum _ ht).congr' (Eventually.of_forall fun j => ?_)
  let B : Stacks.Domain := ⟨p,hp,A j '' O,(good_map _ ho').isFiniteVolOpen⟩
  let R : Stacks.Domain := ⟨d,by omega,rect h X (A j '' O),
    (rect_good h hx' (good_map _ ho')).isFiniteVolOpen⟩
  have hs : R.Splits D B := ⟨h.symm,order h,fun _ => Iff.rfl⟩
  change _ = (dirichletCount R.carrier (k^2) : ℝ) / _
  rw [Separation.count (Regroup.splits_symm hs), Nat.cast_sum, Finset.sum_div]

end Stacks.Boxes
