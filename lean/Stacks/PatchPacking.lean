-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchCover
public import Stacks.PolytopePatches

@[expose] public noncomputable section

open Drum MeasureTheory Set Metric

namespace Stacks.Patch

variable {d : ℕ} {K : Set (Euc d)} {r : Euc d → ℝ}

/-- Local scale comparability is only required at centers of the original family. -/
def Slow (K : Set (Euc d)) (r : Euc d → ℝ) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, dist a b ≤ 10 * r a → r a ≤ 2 * r b

theorem slow_of_lipschitz {g : Euc d → ℝ} {σ L : ℝ}
    (h : ∀ a ∈ K, ∀ b ∈ K, |g a - g b| ≤ L * dist a b)
    (hs : 0 < σ) (hL : 0 ≤ L) (hl : 20 * σ * L ≤ 1) :
    Slow K (fun z => σ * g z) := by
  intro a ha b hb hd
  have hp : 0 ≤ g a := nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right (dist_nonneg.trans hd) (by norm_num)) hs
  have h₁ := (le_abs_self _).trans (h a ha b hb)
  have h₂ := mul_le_mul_of_nonneg_left hd hL
  have h₃ := mul_le_mul_of_nonneg_right hl hp
  have ht : g a ≤ 2 * g b := by linarith
  linarith [mul_le_mul_of_nonneg_left ht hs.le]

namespace Net

variable (N : Net K r)

def neighbors (i : Fin N.n) : Finset (Fin N.n) :=
  Finset.univ.filter fun j => dist (N.c i) (N.c j) < 5 * r (N.c i) + 5 * r (N.c j)

theorem adjacent (i j : Fin N.n) :
    j ∈ N.neighbors i ↔ dist (N.c i) (N.c j) < 5 * r (N.c i) + 5 * r (N.c j) := by
  simp [neighbors]

theorem compare (h : Slow K r) {i j : Fin N.n} (hj : j ∈ N.neighbors i) :
    r (N.c i) ≤ 2 * r (N.c j) ∧ r (N.c j) ≤ 2 * r (N.c i) := by
  have hd := (N.adjacent i j).mp hj
  rcases le_total (r (N.c i)) (r (N.c j)) with he | he
  · exact ⟨by linarith [N.pos j], h _ (N.mem j) _ (N.mem i) (by rw [dist_comm]; linarith)⟩
  · exact ⟨h _ (N.mem i) _ (N.mem j) (by linarith), by linarith [N.pos i]⟩

theorem packing (hd : 0 < d) (h : Slow K r) (i : Fin N.n) :
    (N.neighbors i).card ≤ 34^d := by
  let s := N.neighbors i
  let a := r (N.c i) / 2
  have ha : 0 < a := half_pos (N.pos i)
  let balls := ⋃ j ∈ s, ball (N.c j) (1 * r (N.c j))
  have eq : vol balls = unitBallVol d * ∑ j ∈ s, r (N.c j)^d := by
    unfold balls
    rw [Polytope.full_balls_volume hd s N.c (fun j => r (N.c j)) N.pos zero_lt_one
      (fun _ _ _ _ hne => by simpa only [one_mul] using N.disjoint hne),one_pow,mul_one]
  have sub : balls ⊆ ball (N.c i) (34 * a) := by
    refine iUnion₂_subset fun j hj z hz => ?_
    have h₁ := (N.adjacent _ _).mp hj
    have h₂ := (N.compare h hj).2
    have h₃ := Metric.mem_ball.mp hz
    rw [mem_ball]
    apply lt_of_le_of_lt (dist_triangle z (N.c j) (N.c i))
    rw [dist_comm (N.c j)]
    unfold a
    linarith
  have hv : vol balls ≤ vol (ball (N.c i) (34 * a)) :=
    measureReal_mono sub isBounded_ball.measure_lt_top.ne
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hp : 0 < unitBallVol d :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Euc d) zero_lt_one).ne'
      isBounded_ball.measure_lt_top.ne
  rw [eq,vol,Measure.addHaar_ball volume _ (by positivity : 0 ≤ (34 : ℝ) * a),
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    mul_comm] at hv
  have hsum : (∑ j ∈ s, r (N.c j)^d) ≤ (34 * a)^d :=
    le_of_mul_le_mul_right hv hp
  have hlow : (s.card : ℝ) * a^d ≤ (34 * a)^d := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun j hj => pow_le_pow_left₀ ha.le
      (show a ≤ r (N.c j) by unfold a; linarith [(N.compare h hj).1]) d).trans hsum
  rw [mul_pow] at hlow
  have hs := le_of_mul_le_mul_right hlow (pow_pos ha d)
  exact_mod_cast hs

end Net
end Stacks.Patch
