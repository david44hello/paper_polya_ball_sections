-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketPath

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
namespace Stacks.Packets

variable {d N : ℕ} {D : ℕ → Set (Euc d)} {q : ℕ → ℝ}
  {S : ∀ j, Patch.Spectrum (D j) (q j)} {θ : ℕ → ℕ → ℝ}
  {u : ℕ → ℤ → Euc d → ℝ} {v : ℕ → Euc d → ℝ}

theorem swap {U : Set (Euc d)} {r : ℝ} (S : Patch.Spectrum U r) (a : ℕ → ℝ)
    (f g : Euc d → ℝ) (n : ℕ) : atTime S a f g n = atTime S a g f n :=
  tsum_congr fun _ => mul_right_comm _ _ _

namespace Chain

theorem mixed_approx (H : Chain S θ N u) (hv : ∀ᶠ j in atTop, v j ∈ testFunctions (D j))
    {C : ℝ} (hc : ∀ᶠ j in atTop, (∫ x in D j, v j x ^ 2) ≤ C) :
    Approximation N (fun j k n => atTime (S j) (θ j) (u j k) (v j) n) := by
  have hm : ∀ᶠ j in atTop, MemLp (v j) 2 :=
    hv.mono fun j h => h.1.continuous.memLp_of_hasCompactSupport h.2.1
  have he {k : ℤ} (hk : k.natAbs + 1 ≤ N) (n : ℕ) :
      ∃ e : ℕ → Euc d → ℝ, (∀ᶠ j in atTop, MemLp (e j) 2 ∧
        Advances (S j) (θ j) (u j k) (u j (k+1)) (u j (k-1)) (e j)) ∧
      Tendsto (fun j => atTime (S j) (θ j) (e j) (v j) n) atTop (𝓝 0) := by
    obtain ⟨e,he,ht⟩ := H.advance k hk
    refine ⟨e,he,?_⟩
    have hl := (ht.mul_const C).sqrt
    rw [zero_mul,Real.sqrt_zero] at hl
    apply squeeze_zero_norm' _ hl
    filter_upwards [he,hc,hm] with j hj hb hw
    rw [Real.norm_eq_abs]
    exact (estimate (S j) hj.1 hw _).trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hb (integral_nonneg fun _ => sq_nonneg _)))
  constructor
  · intro k hk
    obtain ⟨e,he,ht⟩ := he hk 0
    refine ht.congr' ?_
    filter_upwards [he,H.mem k (by omega),H.mem (k+1) (by omega),H.mem (k-1) (by omega),
      hm] with j hj hu hw hz hx
    exact (first _ _ hu hw hz hj.1 hx hj.2).symm
  intro k n hn
  obtain ⟨e,he,ht⟩ := he (k := k) (by omega) (n+1)
  refine ht.congr' ?_
  filter_upwards [he,H.mem k (by omega),H.mem (k+1) (by omega),H.mem (k-1) (by omega),
    hm] with j hj hu hw hz hx
  exact (recursion _ _ hu hw hz hj.1 hx hj.2 n).symm

theorem mixed_vanish (H : Chain S θ N u) (hv : ∀ᶠ j in atTop, v j ∈ testFunctions (D j))
    {C : ℝ} (hc : ∀ᶠ j in atTop, (∫ x in D j, v j x ^ 2) ≤ C)
    {m : ℕ} (hm : m ≤ N)
    (hd : ∀ k : ℤ, k.natAbs = m → ∀ᶠ j in atTop, (∫ x, u j k x * v j x) = 0) :
    Tendsto (fun j => atTime (S j) (θ j) (v j) (u j 0) m) atTop (𝓝 0) := by
  have ht := (H.mixed_approx hv hc).branches 0 m (by simpa)
  have h := ht.div_const 2
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [hv,H.test m (by simpa),H.test (-(m:ℤ)) (by simpa),hd m (by simp),
    hd (-(m:ℤ)) (by simp)] with j hj hp hn he hf
  simp only [zero_add,zero_sub,start _ _ hp hj,start _ _ hn hj,he,hf,swap (S j) (θ j) (v j) (u j 0) m]
  ring

/-- The final time can include a reflection. Stop one step before
it and transfer one application of the cosine to the initial data. -/
theorem extra (H : Chain S θ (N+1) u)
    (hb : ∀ k : ℤ, k.natAbs = 1 → ∃ C : ℝ, ∀ᶠ j in atTop, (∫ x in D j, u j k x ^ 2) ≤ C)
    (hd : ∀ k l : ℤ, k.natAbs = N+1 → l.natAbs = 1 →
      ∀ᶠ j in atTop, (∫ x, u j k x * u j l x) = 0)
    (hs : ∀ k : ℤ, k.natAbs = N → ∀ᶠ j in atTop, (∫ x, u j k x * u j 0 x) = 0) :
    Tendsto (fun j => atTime (S j) (θ j) (u j 0) (u j 0) (N+2)) atTop (𝓝 0) := by
  have he (l : ℤ) (hl : l.natAbs = 1) :
      Tendsto (fun j => atTime (S j) (θ j) (u j l) (u j 0) (N+1)) atTop (𝓝 0) := by
    obtain ⟨C,hC⟩ := hb l hl
    exact H.mixed_vanish (H.test l (by omega)) hC le_rfl (fun k hk => hd k l hk hl)
  obtain ⟨C,hC⟩ := H.bound
  have h₀ := H.mixed_vanish (H.test 0 (by simp)) hC (Nat.le_succ N) hs
  obtain ⟨e,he',ht⟩ := H.errors (k := 0) (by simp) (N+1)
  have h := ((ht.add ((he 1 (by simp)).add (he (-1) (by simp)))).sub h₀)
  simp only [zero_add,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [he',H.mem 0 (by simp),H.mem 1 (by simp),H.mem (-1) (by simp)]
    with j hj ha hx hy
  have hstep := recursion (S j) (θ j) ha hx hy hj.1 ha hj.2 N
  linarith only [hstep]

end Chain
end Stacks.Packets
