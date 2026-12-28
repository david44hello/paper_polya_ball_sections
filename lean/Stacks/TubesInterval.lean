-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.TubesCell
public import Stacks.TubesTrials
public import Stacks.TubesGeometry

@[expose] public section

noncomputable section
namespace Stacks.Tubes

open Drum MeasureTheory Set Stretch
open scoped ContDiff ENNReal RealInnerProductSpace

variable {d m : ℕ}

open Real

variable {w E : ℝ}

theorem c_one : c 1 = 1 / π := by
  have hv : unitBallVol 1 = 2 := by
    change vol (Metric.ball (0 : Euc 1) 1) = _
    rw [← line_ball, line_vol one_pos, mul_one]
  rw [c, hv, pow_one]
  field_simp

/-- An indexed partition into equal open subintervals. Omitting the grid
points is harmless because the competitors have compact support in each cell. -/
theorem grid {n : ℕ} {h : ℝ} (hh : 0 < h) (hw : ((n:ℝ)+1)*h = 2*w) :
    let x := fun i : Fin (n+1) => -w + (i.val : ℝ)*h
    (∀ i, cell (x i) (x i + h) ⊆ line w) ∧
      Pairwise fun i j => Disjoint (cell (x i) (x i + h)) (cell (x j) (x j + h)) := by
  intro x
  have hsep (i j : Fin (n+1)) (hij : i < j) : x i + h ≤ x j := by
    have hle : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    unfold x
    linarith [mul_le_mul_of_nonneg_right hle hh.le]
  constructor
  · intro i z hz
    have hle : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have h1 : -w ≤ x i := le_add_of_nonneg_right (by positivity)
    have h2 : x i + h ≤ w := by
      unfold x
      linarith [mul_le_mul_of_nonneg_right hle hh.le]
    exact ⟨h1.trans_lt hz.1, hz.2.trans_le h2⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hi.2.trans_le (hsep i j h)).not_ge hj.1.le
    · exact (hj.2.trans_le (hsep j i h)).not_ge hi.1.le

/-- Upper bound on the zero-based variational eigenvalues including equality:
choose a common competitor bound strictly between the claimed bound and a
hypothetically larger infimum. -/
theorem line_eig_le (hw : 0 < w) (n : ℕ) :
    dirichletEig0 (line w) n ≤ (((n:ℝ)+1)*π / (2*w))^2 := by
  let q := ((n:ℝ)+1)*π / (2*w)
  let h := 2*w / ((n:ℝ)+1)
  have hp : 0 < q := by unfold q; positivity
  have hh : 0 < h := by unfold h; positivity
  have hq : q*h = π := by unfold q h; field_simp
  have hlen : ((n:ℝ)+1)*h = 2*w := mul_div_cancel₀ _ (by positivity)
  let x := fun i : Fin (n+1) => -w + (i.val : ℝ)*h
  have hg := grid hh hlen
  by_contra! hbad
  obtain ⟨M,hM,hM'⟩ := exists_between hbad
  have ht (i : Fin (n+1)) : ∃ u ∈ testFunctions (cell (x i) (x i + h)),
      u ≠ 0 ∧ energy u ≤ M * mass u :=
    cell_trial (lt_add_of_pos_right _ hh) hp (by rw [add_sub_cancel_left, hq]) hM
  choose v hv hn he using ht
  apply hM'.not_ge
  refine disjoint_trial (v := v) (fun i => ?_) (fun i j hij => ?_) hn he
  · exact ⟨(hv i).1, (hv i).2.1, (hv i).2.2.trans (hg.1 i)⟩
  · exact (hg.2 hij).mono (hv i).2.2 (hv j).2.2

/-- The closed count on the open line segment, including thresholds at
integer multiples of the fundamental frequency. -/
theorem interval_lower (w : ℝ) (hw : 0 < w) (E : ℝ) (hE : 0 < E) :
    ⌊2*w*c 1 * √E⌋₊ ≤ dirichletCount (line w) E := by
  have hb := Nat.floor_le (show 0 ≤ 2*w*c 1 * √E from
    mul_nonneg (mul_nonneg (by positivity) (c_pos 1).le) (sqrt_nonneg _))
  cases hn : ⌊2*w*c 1 * √E⌋₊ with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [hn, Nat.cast_succ, c_one] at hb
    rw [le_dirichletCount_iff_eig_le le_rfl (line_good hw).isFiniteVolOpen
      (Nat.succ_pos n), dirichletEig, Nat.succ_sub_one]
    have hq : ((n:ℝ)+1)*π / (2*w) ≤ √E := by
      rw [div_le_iff₀ (by positivity)]
      field_simp at hb
      linarith
    exact (line_eig_le hw n).trans ((pow_le_pow_left₀ (by positivity) hq 2).trans_eq
      (sq_sqrt hE.le))

theorem interval_count (hw : 0 < w) (hE : 0 < E) :
    dirichletCount (line w) E = ⌊2*w*c 1 * √E⌋₊ := by
  refine le_antisymm (Nat.le_floor ?_) (interval_lower w hw E hE)
  rw [c_one, mul_comm (2*w)]
  have h := IntervalGrid.count_le (line_good hw).isFiniteVolOpen hE
  rw [line_vol hw] at h
  exact h

end Stacks.Tubes
end
