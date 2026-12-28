-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightControl

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

def timed (F : ℕ → ℝ → Place d) (l : ℝ) (j : ℕ) (k : ℤ) :=
  F j ((k:ℝ)*l)

theorem node_time {N : ℕ} {k : ℤ} (hk : k.natAbs ≤ N+1) {s l : ℝ}
    (he : s = (N+2 : ℕ)*l) : |(k:ℝ)*l| ≤ |s| := by
  rw [he,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (↑(N+2:ℕ):ℝ) by positivity)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hz : |(k:ℝ)| = (k.natAbs:ℝ) := by simp
  rw [hz]
  exact_mod_cast (by omega : k.natAbs ≤ N+2)

theorem Track.stencil (H : Track P c w T F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ l : ℝ, |δ| < ε → |l| < ε →
      ∀ N : ℕ, |(N+2 : ℕ)*l| ≤ T → ∀ᶠ j in atTop, ∀ k : ℤ, k.natAbs + 1 ≤ N+1 →
        Passage (P j) δ w l (timed F l j k) (timed F l j (k+1)) (timed F l j (k-1)) := by
  obtain ⟨ε,hε,hh⟩ := H.step
  refine ⟨ε,hε,fun δ l hδ hl N hN => ?_⟩
  have he : ∀ᶠ j in atTop, ∀ k ∈ {k : ℤ | k.natAbs ≤ N},
      Passage (P j) δ w l (timed F l j k) (timed F l j (k+1)) (timed F l j (k-1)) := by
    refine (eventually_all_finite (segment_index N)).mpr ?_
    intro k hk
    change k.natAbs ≤ N at hk
    simpa only [timed,Int.cast_add,Int.cast_sub,Int.cast_one,add_mul,sub_mul,one_mul] using
      hh δ l hδ hl ((k:ℝ)*l)
        ((node_time (N := N) (k := k) (l := l) (by omega) rfl).trans hN)
  exact he.mono fun j hj k hk => hj k (by exact Nat.le_of_succ_le_succ hk)

theorem Track.endpoint (H : Track P c w T F) (ht : |t| ≤ T) (ht' : t ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ s l : ℝ, |δ| < ε → dist s t < ε → |l| < ε →
      ∀ N : ℕ, s = (N+2 : ℕ)*l → ∀ᶠ j in atTop, ∀ k : ℤ, k.natAbs = N+1 →
        2*δ + |l| < dist (timed F l j k).c c := by
  obtain ⟨u,hu,hp⟩ := (H.separate t ht ht').margin
  obtain ⟨v,hv,hn⟩ := (H.separate (-t) (by rwa [abs_neg]) (neg_ne_zero.mpr ht')).margin
  refine ⟨min u v / 4,by positivity,fun δ s l hδ hs hl N he => ?_⟩
  have h₁ : dist (s-l) t < u := by
    have := dist_triangle (s-l) s t
    rw [show dist (s-l) s = |l| by rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg]] at this
    linarith [min_le_left u v]
  have h₂ : dist (-(s-l)) (-t) < v := by
    rw [dist_neg_neg]
    have := dist_triangle (s-l) s t
    rw [show dist (s-l) s = |l| by rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg]] at this
    linarith [min_le_right u v]
  filter_upwards [hp _ h₁,hn _ h₂] with j hj hj' k hk
  have hz : (((N+1:ℕ) : ℤ) : ℝ)*l = s-l := by rw [he];push_cast;ring
  unfold timed
  rcases (by omega : k = ((N+1:ℕ) : ℤ) ∨ k = -((N+1:ℕ) : ℤ)) with rfl|rfl
  · rw [hz]
    linarith [le_abs_self δ,min_le_left u v]
  rw [Int.cast_neg,neg_mul,hz]
  linarith [le_abs_self δ,min_le_right u v]

end Stacks.Packets
