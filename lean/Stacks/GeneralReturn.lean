-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.GeneralEll

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Billiard
variable {d : ℕ} {D : Set (Euc d)} {x v w : Euc d} {t : ℝ}

variable {T : Shape d} {a : Euc d} {p : State d} {X V : ℝ → Euc d} {r s : ℝ}

theorem Begins.intermediate (b : Begins T a X V r p) (h : Track (ell T a) X V)
    (hr : r < t) (ht : t ≤ r+time T p) (hi : X t ∈ ell T a) :
    Follows X V r (X r) p.2 t := by
  have hh : t < r+time T p := by
    refine ht.lt_of_ne fun e => ?_
    change ‖a+T (X t)‖ < 1 at hi
    rw [e,(b.hits h).1,b.valid.wall] at hi
    exact lt_irrefl _ hi
  refine h.along (lt_add_of_pos_right r b.valid.travel) ?_ b.right t ⟨hr,hh⟩
  intro s hs
  change ‖a+T (X r + (s-r) • p.2)‖ < 1
  rw [map_add,map_smul,← add_assoc,b.start,b.valid.side _ (sub_pos.mpr hs.1)]
  linarith [hs.2]

theorem interval_index {r : ℕ → ℝ} (hr : r 0 = 0) (ht : 0 < t) (hu : ∃ n, t ≤ r (n+1)) :
    ∃ n, r n < t ∧ t ≤ r (n+1) := by
  classical
  refine ⟨Nat.find hu,?_,Nat.find_spec hu⟩
  generalize he : Nat.find hu = m
  cases m with
  | zero => rwa [hr]
  | succ n => exact lt_of_not_ge (Nat.find_min hu (show n < Nat.find hu by omega))

theorem Linked.return_velocity (h : Linked (ell T a) x x v t)
    (hx : x ∈ ell T a) (hv : v ≠ 0) (ht : 0 < t) :
    ∃ n : ℕ, (site T v (a + T x) (n+1)).2 = v := by
  obtain ⟨X,V,h,hx₀,hv₀,hx₁,hv₁⟩ := h
  let z := a + T x
  let g := fun i => time T (site T v z i)
  let r := fun n => ∑ i ∈ Finset.range n, g i
  have hr : r 0 = 0 := by simp [r]
  have hs n : r (n+1) = r n + time T (site T v z n) := Finset.sum_range_succ _ n
  have hh n : Begins T a X V (r n) (site T v z n) := by
    induction n with
    | zero =>
      rw [hr]
      refine ⟨valid_site hv hx 0,by rw [hx₀];rfl,?_⟩
      have he := h.straight 0 (hx₀.symm ▸ hx)
      rw [hv₀] at he
      exact he.filter_mono nhdsWithin_le_nhds
    | succ n ih =>
      rw [hs,site_step]
      exact ih.advance h
  have hu : ∃ n, t ≤ r (n+1) := by
    obtain ⟨n,hn⟩ := (no_accumulation T hv (show ‖z‖ < 1 from hx)).eventually_ge_atTop t |>.exists
    use n
    unfold r
    rw [Finset.sum_range_succ']
    exact hn.trans (le_add_of_nonneg_right (valid_site (T := T) hv hx 0).travel.le)
  obtain ⟨n,hn,he⟩ := interval_index hr ht hu
  rw [hs] at he
  have hl := (hh n).intermediate h hn he (hx₁.symm ▸ hx)
  cases n with
  | zero =>
    have eq : X t = X (r 0) + (t-r 0) • v := hl.1
    rw [hr,hx₀,hx₁,sub_zero] at eq
    exact (smul_ne_zero ht.ne' hv (add_left_cancel
      (show x + t • v = x + 0 by rw [← eq,add_zero]))).elim
  | succ n => exact ⟨n,hl.2.symm.trans hv₁⟩

theorem no_general_return (T : Shape d) (hd : 2 ≤ d) (a : Euc d) (hv : v ≠ 0) :
    ∀ᵐ x : Euc d ∂volume, x ∈ ell T a → ∀ t : ℝ, 0 < t → ¬ Linked (ell T a) x x v t := by
  filter_upwards [no_return T hd a hv] with x hx hi t ht h
  obtain ⟨n,hn⟩ := h.return_velocity hi hv ht
  exact hx (mem_ball_zero_iff.mpr hi) n hn

end Stacks.Billiard
