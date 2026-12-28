-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Analysis

@[expose] public noncomputable section

open Set Filter Topology

namespace Stacks.Packets

/-- Once a time occurs on a grid with denominator `q`, it cannot occur at a
nonzero interior node of a grid with prime denominator larger than `q`. -/
private theorem eventually_miss_time {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ k : ℤ, k ≠ 0 → k.natAbs < p →
      (k : ℝ) * (t / p) ≠ x := by
  by_cases hx : ∃ q : ℕ, 0 < q ∧ ∃ j : ℤ, (j : ℝ) * (t / q) = x
  · obtain ⟨q, hq, j, rfl⟩ := hx
    filter_upwards [eventually_gt_atTop q] with p hqp hp k hk hkp heq
    have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq₀ : (q : ℝ) ≠ 0 := by positivity
    have hmul : k * (q : ℤ) = j * (p : ℤ) := by
      have h : (k : ℝ) * q = (j : ℝ) * p := by
        apply mul_right_cancel₀ ht
        rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff hp₀ hq₀] at heq
        linear_combination heq
      exact_mod_cast h
    have habs := congrArg Int.natAbs hmul
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
    have hd : p ∣ k.natAbs * q := by rw [habs]; exact dvd_mul_left _ _
    exact (hp.dvd_mul.mp hd).elim
      (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hk) hkp)
      (Nat.not_dvd_of_pos_of_lt hq hqp)
  · exact Eventually.of_forall fun p hp k _ _ heq => hx ⟨p, hp.pos, k, heq⟩

/-- Subdivide a nonzero time with a short step, missing the forbidden times
at all nonzero interior nodes in both directions. -/
theorem divide {E : Set ℝ} (hE : E.Finite) {t : ℝ} (ht : t ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ (N : ℕ) (l : ℝ), 0 < N ∧ t = ((N+2 : ℕ):ℝ)*l ∧ |l| < ε ∧
      ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N+1 → (k:ℝ)*l ∉ E := by
  have havoid : ∀ᶠ p : ℕ in atTop, ∀ x ∈ E, p.Prime → ∀ k : ℤ, k ≠ 0 →
      k.natAbs < p → (k : ℝ) * (t / p) ≠ x :=
    (eventually_all_finite hE).mpr fun x _ => eventually_miss_time ht x
  obtain ⟨m, hm⟩ := eventually_atTop.1 havoid
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / ε)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (m + n + 3)
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
  refine ⟨p - 2, t / p, by omega, ?_, ?_, ?_⟩
  · rw [show p - 2 + 2 = p by omega, mul_div_cancel₀ _ hp₀.ne']
  · rw [abs_div, abs_of_pos hp₀, div_lt_iff₀ hp₀, mul_comm, ← div_lt_iff₀ he]
    exact hn.trans_le (by exact_mod_cast (show n ≤ p by omega))
  · intro k hk hkp hmem
    exact hm p (by omega) _ hmem hprime k hk (by omega) rfl

/-- The number of steps and a positive lower bound on all distances to
forbidden times can be fixed throughout a neighborhood of `t`. -/
theorem divide_clear {E : Set ℝ} (hE : E.Finite) {t : ℝ} (ht : t ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ δ > (0 : ℝ), ∀ᶠ s in 𝓝 t, ∃ l : ℝ,
      s = ((N+2 : ℕ):ℝ)*l ∧ |l| < ε ∧
      ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N+1 → ∀ e ∈ E, δ < dist ((k:ℝ)*l) e := by
  obtain ⟨N, l, hN, htl, hl, hmiss⟩ := divide hE ht he
  let K := {k : ℤ | k ≠ 0 ∧ k.natAbs ≤ N + 1}
  have hK : K.Finite := by
    refine (finite_Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1)).subset ?_
    intro k hk
    have hb := hk.2
    rw [mem_Icc]
    omega
  -- Choose the margin at t, also covering the case of an empty E.
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k ∈ K, ∀ e ∈ E, δ < dist ((k : ℝ) * l) e := by
    refine (eventually_all_finite hK).mpr fun k hk =>
      (eventually_all_finite hE).mpr fun e he' => ?_
    have hne : (k : ℝ) * l ≠ e := fun h => hmiss k hk.1 hk.2 (h.symm ▸ he')
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (dist_pos.mpr hne))
  obtain ⟨δ, hδ, hsep⟩ := (eventually_mem_nhdsWithin.and hsmall).exists
  let L (s : ℝ) := s / ((N + 2 : ℕ) : ℝ)
  have hL : Continuous L := by unfold L; fun_prop
  have hLt : L t = l := by
    unfold L
    rw [htl, mul_div_cancel_left₀ _ (by positivity)]
  have hshort : ∀ᶠ s in 𝓝 t, |L s| < ε :=
    hL.abs.continuousAt.tendsto.eventually_lt_const (by rwa [hLt])
  have hclear : ∀ᶠ s in 𝓝 t, ∀ k ∈ K, ∀ e ∈ E, δ < dist ((k : ℝ) * L s) e := by
    refine (eventually_all_finite hK).mpr fun k hk =>
      (eventually_all_finite hE).mpr fun e he' => ?_
    have hc : Continuous fun s => dist ((k : ℝ) * L s) e := by fun_prop
    exact hc.continuousAt.tendsto.eventually_const_lt (by rw [hLt]; exact hsep k hk e he')
  refine ⟨N, hN, δ, hδ, ?_⟩
  filter_upwards [hshort, hclear] with s hs hdist
  exact ⟨L s, (mul_div_cancel₀ s (by positivity)).symm, hs, fun k hk hb => hdist k ⟨hk, hb⟩⟩

/-- A single subdivision works for all nearby times. -/
theorem divide_open {E : Set ℝ} (hE : E.Finite) {t : ℝ} (ht : t ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ s in 𝓝 t, ∃ l : ℝ, s = ((N+2 : ℕ):ℝ)*l ∧ |l| < ε ∧
      ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N+1 → (k:ℝ)*l ∉ E := by
  obtain ⟨N, hN, δ, hδ, hclear⟩ := divide_clear hE ht he
  refine ⟨N, hN, ?_⟩
  filter_upwards [hclear] with s hs
  obtain ⟨l, hsl, hl, hdist⟩ := hs
  refine ⟨l, hsl, hl, ?_⟩
  intro k hk hb hmem
  exact (dist_pos.mp (hδ.trans (hdist k hk hb _ hmem))) rfl

end Stacks.Packets
