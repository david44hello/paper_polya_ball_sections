-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.EvenDensity

@[expose] public section

noncomputable section

namespace Stacks.Even

open MeasureTheory Set Filter Polynomial
open scoped Topology Real ContDiff

/-! ### Real zeros and sign changes -/

/-- A continuous real function without a zero on an interval has constant sign. -/
theorem sign_on_interval {u v : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Ioo u v))
    (hne : ∀ x ∈ Ioo u v, f x ≠ 0) :
    (∀ x ∈ Ioo u v, 0 < f x) ∨ (∀ x ∈ Ioo u v, f x < 0) := by
  by_cases h : ∀ x ∈ Ioo u v, 0 < f x
  · exact .inl h
  push Not at h
  obtain ⟨x, hx, hfx⟩ := h
  right
  intro y hy
  by_contra! hfy
  obtain ⟨z, hz, he⟩ := isPreconnected_Ioo.intermediate_value hx hy hc
    (show (0 : ℝ) ∈ Icc (f x) (f y) from ⟨hfx, hfy⟩)
  exact hne z hz he

/-- Starting at the right end, attach a linear factor at a zero precisely when the
current product is negative on the next interval to its left. The nonvanishing
condition to the left of the interval is the induction invariant. -/
theorem sign_polynomial {a b : ℝ} {h : ℝ → ℝ} (s : Finset ℝ)
    (hc : ContinuousOn h (Ioo a b))
    (hs : ∀ x, x ∈ s ↔ x ∈ Ioo a b ∧ h x = 0) :
    ∃ p : ℝ[X], p.natDegree ≤ s.card ∧ (∀ x ≤ a, p.eval x ≠ 0) ∧
      ∀ x ∈ Ioo a b, h x ≠ 0 → 0 < p.eval x * h x := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · let z := s.min' hne
      have hz : z ∈ s := s.min'_mem hne
      obtain ⟨⟨haz, hzb⟩, hzero⟩ := (hs z).mp hz
      have sub : Ioo z b ⊆ Ioo a b := Ioo_subset_Ioo haz.le le_rfl
      have hs' : ∀ x, x ∈ s.erase z ↔ x ∈ Ioo z b ∧ h x = 0 := by
        intro x
        rw [Finset.mem_erase]
        constructor
        · rintro ⟨hxz, hx⟩
          have hzx : z < x := lt_of_le_of_ne (s.min'_le x hx) hxz.symm
          exact ⟨⟨hzx, ((hs x).mp hx).1.2⟩, ((hs x).mp hx).2⟩
        · rintro ⟨hx, hx0⟩
          exact ⟨hx.1.ne', (hs x).mpr ⟨sub hx, hx0⟩⟩
      obtain ⟨p, hp, hleft, hright⟩ :=
        ih _ (Finset.erase_ssubset hz) (hc.mono sub) hs'
      have hd : p.natDegree + 1 ≤ s.card := by
        rw [Finset.card_erase_of_mem hz] at hp
        have := Finset.card_pos.mpr hne
        omega
      have sub' : Ioo a z ⊆ Ioo a b := Ioo_subset_Ioo le_rfl hzb.le
      have hnon : ∀ x ∈ Ioo a z, p.eval x * h x ≠ 0 := by
        intro x hx
        refine mul_ne_zero (hleft x hx.2.le) fun hx0 => ?_
        exact hx.2.not_ge (s.min'_le x ((hs x).mpr ⟨sub' hx, hx0⟩))
      rcases sign_on_interval (p.continuousOn.mul (hc.mono sub')) hnon with hpos | hneg
      · refine ⟨p, by omega, fun x hx => hleft x (hx.trans haz.le), ?_⟩
        intro x hx hx0
        rcases lt_trichotomy x z with hxz | rfl | hzx
        · exact hpos x ⟨hx.1, hxz⟩
        · exact (hx0 hzero).elim
        · exact hright x ⟨hzx, hx.2⟩ hx0
      · refine ⟨p * (X - C z), ?_, ?_, ?_⟩
        · exact natDegree_mul_le.trans (by rwa [natDegree_X_sub_C])
        · intro x hx
          simp only [eval_mul, eval_sub, eval_X, eval_C]
          exact mul_ne_zero (hleft x (hx.trans haz.le)) (sub_ne_zero.mpr (hx.trans_lt haz).ne)
        · intro x hx hx0
          rw [eval_mul, eval_sub, eval_X, eval_C, mul_right_comm]
          rcases lt_trichotomy x z with hxz | rfl | hzx
          · exact mul_pos_of_neg_of_neg (hneg x ⟨hx.1, hxz⟩) (sub_neg.mpr hxz)
          · exact (hx0 hzero).elim
          · exact mul_pos (hright x ⟨hzx, hx.2⟩ hx0) (sub_pos.mpr hzx)
    · have hnon : ∀ x ∈ Ioo a b, h x ≠ 0 :=
        fun x hx hx0 => hne ⟨x, (hs x).mpr ⟨hx, hx0⟩⟩
      rcases sign_on_interval hc hnon with hpos | hneg
      · exact ⟨1, by simp, by simp, fun x hx _ => by simpa using hpos x hx⟩
      · exact ⟨-1, by simp, by simp, fun x hx _ => by simpa using hneg x hx⟩

/-- Orthogonality to the first n+1 monomials forces vanishing if there are at most n
distinct interior zeros. Only the product with the weight must be integrable. -/
theorem eq_zero_of_weighted_moments {a b : ℝ} {n : ℕ} {h w : ℝ → ℝ}
    (hc : ContinuousOn h (Ioo a b)) (hw : ∀ x ∈ Ioo a b, 0 < w x)
    (hi : IntegrableOn (fun x => h x * w x) (Ioo a b))
    (hm : ∀ j ≤ n, (∫ x in Ioo a b, x ^ j * (h x * w x)) = 0)
    (s : Finset ℝ) (hcard : s.card ≤ n)
    (hs : ∀ x ∈ Ioo a b, h x = 0 → x ∈ s) :
    ∀ x ∈ Ioo a b, h x = 0 := by
  classical
  let t := s.filter fun x => x ∈ Ioo a b ∧ h x = 0
  have ht : ∀ x, x ∈ t ↔ x ∈ Ioo a b ∧ h x = 0 := by
    intro x
    exact Finset.mem_filter.trans ⟨And.right, fun h0 => ⟨hs x h0.1 h0.2, h0⟩⟩
  obtain ⟨p, hp, _, hsign⟩ := sign_polynomial t hc ht
  have hd := hp.trans ((Finset.card_filter_le _ _).trans hcard)
  have hpos (x : ℝ) (hx : x ∈ Ioo a b) (hx0 : h x ≠ 0) :
      0 < p.eval x * (h x * w x) := by
    rw [← mul_assoc]
    exact mul_pos (hsign x hx hx0) (hw x hx)
  have he : (fun x => p.eval x * (h x * w x)) =ᵐ[volume.restrict (Ioo a b)] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae _ (integrable_mul_on_interval hi p.continuousOn)).mp
    · exact integral_eval_mul_eq_zero hi hm hd
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      by_cases h0 : h x = 0
      · simp [h0]
      · exact (hpos x hx h0).le
  have hae : h =ᵐ[volume.restrict (Ioo a b)] 0 := by
    filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with x heq hx
    by_contra h0
    exact (hpos x hx h0).ne' heq
  exact fun _ hx => Measure.eqOn_Ioo_of_ae_eq volume hae hc continuousOn_const hx

/-- Package a uniform bound for the cardinalities of finite subsets as a finite
cover. This avoids presupposing finiteness of the zero set in Rolle's argument. -/
theorem finite_cover_of_card_le {s : Set ℝ} {n : ℕ}
    (h : ∀ t : Finset ℝ, (↑t : Set ℝ) ⊆ s → t.card ≤ n) :
    ∃ t : Finset ℝ, t.card ≤ n ∧ s ⊆ ↑t := by
  have hs : s.Finite := by
    by_contra hinf
    obtain ⟨t, ht, ht'⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have := h t ht
    omega
  exact ⟨hs.toFinset, h _ (by simp), by simp⟩

/-- The Rolle bound for the exponential plus polynomial, with a nonzero exponential
coefficient. The derivative has the same form with a smaller degree bound. -/
theorem exp_poly_zeros {n : ℕ} {p : ℝ[X]} {c : ℝ}
    (hc : c ≠ 0) (hp : p.degree < n) :
    ∃ t : Finset ℝ, t.card ≤ n ∧ {x : ℝ | c * Real.exp (-x) + p.eval x = 0} ⊆ ↑t := by
  induction n generalizing p c with
  | zero =>
    have h0 : p = 0 := by
      by_contra hne
      exact (Nat.not_lt_zero _) ((natDegree_lt_iff_degree_lt hne).mpr hp)
    refine ⟨∅, by simp, ?_⟩
    simp [h0, hc, Real.exp_ne_zero]
  | succ n ih =>
    have hdp : p.derivative.degree < n := by
      by_cases hz : p.derivative = 0
      · simp [hz]
      have hn : p ≠ 0 := fun h => hz (by simp [h])
      have hl := (natDegree_lt_iff_degree_lt hn).mpr hp
      have hd : p.derivative.natDegree < p.natDegree := by
        simpa [degree_eq_natDegree hz, degree_eq_natDegree hn] using degree_derivative_lt hn
      exact (natDegree_lt_iff_degree_lt hz).mp (by omega)
    obtain ⟨t, ht, hcov⟩ := ih (neg_ne_zero.mpr hc) hdp
    apply finite_cover_of_card_le
    intro s hs
    refine le_trans (Finset.card_le_of_interleaved (t := t) ?_) (Nat.succ_le_succ ht)
    intro x hx y hy hxy _
    have hderiv (u : ℝ) (_ : u ∈ Ioo x y) :
        HasDerivAt (fun z => c * Real.exp (-z) + p.eval z)
          (-c * Real.exp (-u) + p.derivative.eval u) u := by
      convert (((hasDerivAt_id' u).neg.exp.const_mul c).add (p.hasDerivAt u)) using 1
      simp only [Pi.neg_apply]
      ring
    obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero hxy (by fun_prop)
      (Eq.trans (show c * Real.exp (-x) + p.eval x = 0 from hs hx)
        (Eq.symm (hs hy))) hderiv
    exact ⟨z, hcov hz0, hz⟩

/-- The smooth representative of the interior solution. -/
def profile (c : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  c * Real.exp x + Real.exp (2 * x) * p.eval x

theorem continuous_profile (c : ℝ) (p : ℝ[X]) : Continuous (profile c p) := by
  unfold profile
  fun_prop

theorem profile_factor (c : ℝ) (p : ℝ[X]) (x : ℝ) :
    profile c p x = Real.exp (2 * x) * (c * Real.exp (-x) + p.eval x) := by
  unfold profile
  rw [mul_add, ← mul_assoc, mul_comm (Real.exp (2 * x)) c, mul_assoc, ← Real.exp_add,
    show 2 * x + -x = x by ring]

/-- A profile of order n orthogonal to the monomials of degrees 0 through n
vanishes throughout the interval, including for order zero. -/
theorem profile_eq_zero_of_moments {a b c : ℝ} {p : ℝ[X]} {n : ℕ} {w : ℝ → ℝ}
    (hp : p.degree < n) (hi : IntegrableOn w (Ioo a b))
    (hw : ∀ x ∈ Ioo a b, 0 < w x)
    (hm : ∀ j ≤ n, moment a b (fun x => profile c p x * w x) j = 0) :
    ∀ x ∈ Ioo a b, profile c p x = 0 := by
  have hc := continuous_profile c p
  have hint := integrable_mul_on_interval hi hc.continuousOn
  by_cases h : c = 0
  · subst c
    by_cases h0 : p = 0
    · simp [profile, h0]
    apply eq_zero_of_weighted_moments hc.continuousOn hw hint hm p.roots.toFinset
    · exact (Multiset.toFinset_card_le _).trans
        (p.card_roots'.trans ((natDegree_lt_iff_degree_lt h0).mpr hp).le)
    intro x _ hx
    rw [Multiset.mem_toFinset, mem_roots h0]
    simpa [profile, Real.exp_ne_zero, IsRoot] using hx
  obtain ⟨s, hs, hcov⟩ := exp_poly_zeros h hp
  apply eq_zero_of_weighted_moments hc.continuousOn hw hint hm s hs
  intro x _ hx
  rw [profile_factor] at hx
  exact hcov ((mul_eq_zero.mp hx).resolve_left (Real.exp_ne_zero _))

end Stacks.Even
end
