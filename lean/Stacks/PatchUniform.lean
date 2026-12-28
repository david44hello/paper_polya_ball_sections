-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchPacking
public import Stacks.PatchFamily

@[expose] public noncomputable section

open Drum Set Metric

namespace Stacks.Patch.Net
variable {d : ℕ} {K : Set (Euc d)} {r : Euc d → ℝ} (N : Net K r)

def point (i : Fin N.n) (y : Euc d) := N.c i + r (N.c i) • y

def pair (i j : Fin N.n) : Euc d × ℝ :=
  ((r (N.c j))⁻¹ • (N.c i - N.c j), r (N.c i) / r (N.c j))

theorem normalized (j : Fin N.n) (x : Euc d) :
    N.bump j x = basic d ((r (N.c j))⁻¹ • (x - N.c j)) := by
  rw [(N.bump j).apply, (basic d).apply, sub_zero, smul_smul]
  change (someContDiffBumpBase (Euc d)).toFun
    (9 / 2 * r (N.c j) / (4 * r (N.c j))) ((4 * r (N.c j))⁻¹ • (x - N.c j)) = _
  rw [mul_div_mul_right _ _ (N.pos j).ne', mul_inv]
  rfl

theorem central (i : Fin N.n) (y : Euc d) : N.bump i (N.point i y) = basic d y := by
  rw [N.normalized, point, add_sub_cancel_left, inv_smul_smul₀ (N.pos i).ne']

theorem shifted (i j : Fin N.n) (y : Euc d) :
    N.bump j (N.point i y) = basic d ((N.pair i j).1 + (N.pair i j).2 • y) := by
  rw [N.normalized, point, add_sub_right_comm, smul_add, smul_smul, mul_comm]
  simp [pair, div_eq_mul_inv]

theorem pair_bound (h : Slow K r) {i j : Fin N.n} (hj : j ∈ N.neighbors i) :
    ‖N.pair i j‖ ≤ 15 := by
  have hs := (N.compare h hj).1
  rw [pair, Prod.norm_def, max_le_iff]
  dsimp
  constructor
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (N.pos j)).le,← dist_eq_norm,
      inv_mul_le_iff₀ (N.pos j)]
    linarith [(N.adjacent i j).mp hj]
  · rw [abs_of_pos (div_pos (N.pos i) (N.pos j)), div_le_iff₀ (N.pos j)]
    linarith [N.pos j]

theorem local_sum (i : Fin N.n) (x : Euc d) (hx : N.bump i x ≠ 0) :
    N.weight x = ∑ j ∈ N.neighbors i, (N.bump j x)^2 := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro j _ hj
  have hd := not_lt.mp (mt (N.adjacent _ _).mpr hj)
  have hi : dist x (N.c i) < 9 / 2 * r (N.c i) :=
    lt_of_not_ge fun h => hx ((N.bump i).zero_of_le_dist h)
  have hz : dist (N.c i) (N.c j) ≤ dist x (N.c i) + dist x (N.c j) := dist_triangle_left _ _ _
  have h : 9 / 2 * r (N.c j) ≤ dist x (N.c j) := by linarith [N.pos i,N.pos j]
  rw [(N.bump j).zero_of_le_dist h]
  norm_num

/-- Equality on the whole coordinate space, including points outside the support. -/
theorem representation (hd : 0 < d) (h : Slow K r) (i : Fin N.n) :
    ∃ m ≤ 34^d, ∃ p : Params d m, ‖p‖ ≤ 15 ∧ N.ψ i ∘ N.point i = profile p := by
  let s := N.neighbors i
  let e := (Fintype.equivFin s).symm
  let p : Params d (Fintype.card s) := fun j => N.pair i (e j).val
  refine ⟨_, by rw [Fintype.card_coe]; exact N.packing hd h i, p,
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun j => N.pair_bound h (e j).property), ?_⟩
  funext y
  rw [Function.comp_apply, ψ, profile, ← N.central i y]
  by_cases hz : N.bump i (N.point i y) = 0
  · rw [hz,zero_div,zero_div]
  have hw : N.weight (N.point i y) = total p y := by
    rw [N.local_sum i _ hz]
    change (∑ j ∈ s, _) = _
    rw [Finset.sum_subtype s (p := fun j => j ∈ s) (fun _ => Iff.rfl)]
    symm
    exact Fintype.sum_equiv e _ _ (fun j => by rw [N.shifted])
  rw [denom,hw,regular]

/-- All fixed rescaled seminorms are uniform, even when the global minimum radius
tends to zero. The coordinates use the disjoint-ball radius. -/
theorem uniform (hd : 0 < d) (n : ℕ) :
    ∃ C : ℝ, ∀ (K : Set (Euc d)) (r : Euc d → ℝ) (N : Net K r), Slow K r →
      ∀ i, ∀ y : Euc d, ‖y‖ ≤ 5 →
        ‖iteratedFDeriv ℝ n (N.ψ i ∘ N.point i) y‖ ≤ C := by
  obtain ⟨C,hC⟩ := uniform_profile d n (34^d)
  refine ⟨C, fun _ _ N h i y hy => ?_⟩
  obtain ⟨m,hm,p,hp,he⟩ := N.representation hd h i
  rw [he]
  exact hC m hm p hp y hy

end Stacks.Patch.Net
