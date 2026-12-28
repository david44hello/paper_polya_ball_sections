-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PolyRay

@[expose] public noncomputable section

open Drum Filter Set Topology
open scoped RealInnerProductSpace

namespace Stacks.Polytope

/-! ### No finite accumulation of transverse reflections -/

variable {d M : ℕ}

/-- Unit speed bounds the distance between any two vertices by the elapsed time. -/
private theorem flight_cauchy {t : ℕ → ℝ} {x v : ℕ → Euc d}
    (ht : StrictMono t) (hv : ∀ n, ‖v n‖ = 1)
    (hx : ∀ n, x (n + 1) = x n + (t (n + 1) - t n) • v n)
    (hc : CauchySeq t) : CauchySeq x := by
  have bound (m n : ℕ) (hmn : m ≤ n) : dist (x n) (x m) ≤ dist (t n) (t m) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ht.monotone hmn))]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      have leg : dist (x (n + 1)) (x n) = t (n + 1) - t n := by
        rw [dist_eq_norm, hx, add_sub_cancel_left, norm_smul, hv, mul_one,
          Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (ht (Nat.lt_succ_self n)))]
      refine (dist_triangle _ (x n) _).trans ?_
      rw [leg]
      linarith
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hc ε hε
  exact ⟨N, fun n hn => (bound N n hn).trans_lt (hN n hn)⟩

/-- A plane missing the limit is eventually avoided. Finiteness makes this
simultaneous for every label, including labels that occur only once. -/
private theorem eventually_hit_limit (P : Mirrors d M) {i : ℕ → Fin M}
    {x : ℕ → Euc d} {y : Euc d} (hy : Tendsto x atTop (𝓝 y))
    (hit : ∀ n, ⟪P.normal (i n), x (n + 1)⟫ = P.offset (i n)) :
    ∀ᶠ n in atTop, ⟪P.normal (i n), y⟫ = P.offset (i n) := by
  have hall : ∀ᶠ n in atTop, ∀ j, ⟪P.normal j, x (n + 1)⟫ = P.offset j →
      ⟪P.normal j, y⟫ = P.offset j := by
    apply eventually_all.mpr
    intro j
    by_cases hj : ⟪P.normal j, y⟫ = P.offset j
    · exact Eventually.of_forall fun _ _ => hj
    have hlim : Tendsto (fun n => ⟪P.normal j, x (n + 1)⟫) atTop (𝓝 ⟪P.normal j, y⟫) :=
      tendsto_const_nhds.inner (hy.comp (tendsto_add_atTop_nat 1))
    filter_upwards [hlim.eventually_ne hj] with n hn he
    exact (hn he).elim
  filter_upwards [hall] with n hn
  exact hn (i n) (hit n)

/-- At a hit `z` on a plane through `y`, the incoming and outgoing lines
have equal distance to `y` at every common extrapolation time. -/
private theorem reflected_norm (P : Mirrors d M) (j : Fin M) {z y : Euc d}
    (hz : ⟪P.normal j, z⟫ = P.offset j) (hy : ⟪P.normal j, y⟫ = P.offset j)
    (v : Euc d) (s : ℝ) :
    ‖z - y + s • P.reflect j v‖ = ‖z - y + s • v‖ := by
  have fixed : P.reflect j (z - y) = z - y := by
    rw [P.reflect_apply, inner_sub_right, hz, hy, sub_self, mul_zero, zero_smul, sub_zero]
  simpa only [map_add, map_smul, fixed] using (P.reflect j).norm_map (z - y + s • v)

/-- An infinite sequence of transverse reflections in finitely many affine
planes takes infinite time. The label `i n` records the hit at `x (n + 1)`,
with incoming velocity `v n`. No convexity or first-hit condition is needed. -/
theorem Mirrors.tendsto_atTop_of_transverse (P : Mirrors d M)
    {t : ℕ → ℝ} {x v : ℕ → Euc d} {i : ℕ → Fin M}
    (ht : StrictMono t) (hv : ∀ n, ‖v n‖ = 1)
    (hx : ∀ n, x (n + 1) = x n + (t (n + 1) - t n) • v n)
    (hit : ∀ n, ⟪P.normal (i n), x (n + 1)⟫ = P.offset (i n))
    (transverse : ∀ n, ⟪P.normal (i n), v n⟫ ≠ 0)
    (bounce : ∀ n, v (n + 1) = P.reflect (i n) (v n)) :
    Tendsto t atTop atTop := by
  by_cases hb : BddAbove (range t)
  swap
  · refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp hb b
    exact eventually_atTop.mpr ⟨n, fun m hm => hn.le.trans (ht.monotone hm)⟩
  exfalso
  let L := ⨆ n, t n
  have hL : Tendsto t atTop (𝓝 L) := tendsto_atTop_ciSup ht.monotone hb
  have hlt (n : ℕ) : t n < L := (ht (Nat.lt_succ_self n)).trans_le (le_ciSup hb _)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (flight_cauchy ht hv hx hL.cauchySeq)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_hit_limit P hy hit)
  -- Extrapolate each leg to time L, with the origin translated to y.
  let w (n : ℕ) := x n - y + (L - t n) • v n
  have incoming (n : ℕ) : w n = x (n + 1) - y + (L - t (n + 1)) • v n := by
    unfold w
    rw [hx, add_sub_right_comm, add_assoc, ← add_smul,
      show t (n + 1) - t n + (L - t (n + 1)) = L - t n by ring]
  have hconst : ∀ᶠ n in atTop, ‖w n‖ = ‖w N‖ := by
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih, incoming n]
      unfold w
      rw [bounce, reflected_norm P _ (hit n) (hN n hn)]
  have hrem : Tendsto (fun n => (L - t n) • v n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [norm_smul, hv] using ((tendsto_const_nhds (x := L)).sub hL).norm
  have hw : Tendsto (fun n => ‖w n‖) atTop (𝓝 0) := by
    simpa only [w, sub_self, add_zero, norm_zero] using ((hy.sub_const y).add hrem).norm
  have hz : w N = 0 := norm_eq_zero.mp
    (tendsto_nhds_unique_of_eventuallyEq hw tendsto_const_nhds hconst).symm
  -- The incoming line would meet the same plane at both t (N + 1) and L.
  rw [incoming] at hz
  have he := congrArg (fun z => ⟪P.normal (i N), z⟫) hz
  rw [inner_add_right, inner_sub_right, hit, hN N le_rfl, sub_self, zero_add,
    real_inner_smul_right, inner_zero_right] at he
  exact (mul_ne_zero (sub_pos.mpr (hlt (N + 1))).ne' (transverse N)) he

end Stacks.Polytope
