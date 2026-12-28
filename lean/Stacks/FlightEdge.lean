-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolySequence
public import Drum.Analysis

@[expose] public noncomputable section

open Drum MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace Stacks.Polytope

variable {d M : ℕ} {W : ℕ → Planes d M} {D : ℕ → Directions d M}
  {G : Planes d M} {L : Directions d M} {z : Euc d}

/-- If every ball contained crossings arbitrarily late, we could choose
a sequence of these crossings converging to the nonexceptional point. -/
private theorem eventually_no_crossings
    (hW : Tendsto W atTop (𝓝 G)) (hD : Tendsto D atTop (𝓝 L))
    (hh : ∀ j, Meets (W j) (D j)) (ha : z ∉ exceptionalPlanes G L) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, ∀ w ∈ ball z R, w ∉ crossings (W n) := by
  by_contra hn
  have bad (m : ℕ) : ∃ (n : ℕ) (w : Euc d), m ≤ n ∧
      w ∈ ball z (1 / ((m : ℝ) + 1)) ∧ w ∈ crossings (W n) := by
    by_contra! h
    refine hn ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hmn w hw
    exact h n w hmn hw
  choose φ w hφ hw hc using bad
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hwz : Tendsto w atTop (𝓝 z) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with m hm
    exact (mem_ball.mp (hw m)).trans hm
  obtain ⟨m, hm⟩ := (away_from_planes (hW.comp ht) (hD.comp ht) (fun m => hh (φ m)) hwz ha).exists
  exact hm (hc m)

/-- Away from the exceptional planes, any two active limit walls coincide. -/
theorem unique_active (hW : Tendsto W atTop (𝓝 G)) (hD : Tendsto D atTop (𝓝 L))
    (hh : ∀ j, Meets (W j) (D j)) (ha : z ∉ exceptionalPlanes G L)
    (i j : Fin M) (hi : ⟪G i,z⟫ = 1) (hj : ⟪G j,z⟫ = 1) : G j = G i := by
  by_contra hne
  -- Project onto the plane where the two evaluations agree.
  let v n := W n j - W n i
  have hv : Tendsto v atTop (𝓝 (G j - G i)) :=
    (tendsto_pi_nhds.mp hW j).sub (tendsto_pi_nhds.mp hW i)
  have hd : ⟪G j - G i,G j - G i⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have horth : ⟪G j - G i,z⟫ = 0 := by rw [inner_sub_left, hj, hi, sub_self]
  have hnum : Tendsto (fun n => ⟪v n,z⟫) atTop (𝓝 0) := by
    rw [← horth]
    exact hv.inner tendsto_const_nhds
  let u n := z - (⟪v n,z⟫ / ⟪v n,v n⟫) • v n
  have hu : Tendsto u atTop (𝓝 z) := by
    simpa only [u, Pi.div_apply, zero_div, zero_smul, sub_zero] using
      (tendsto_const_nhds (x := z)).sub ((hnum.div (hv.inner hv) hd).smul hv)
  -- Rescale to make both evaluations equal to one, still converging to z.
  let b n := ⟪W n i,u n⟫
  have hb : Tendsto b atTop (𝓝 1) := by
    rw [← hi]
    exact (tendsto_pi_nhds.mp hW i).inner hu
  have hx : Tendsto (fun n => (b n)⁻¹ • u n) atTop (𝓝 z) := by
    simpa only [inv_one, one_smul] using (hb.inv₀ one_ne_zero).smul hu
  obtain ⟨n, hn, hd', hb'⟩ := ((away_from_planes hW hD hh hx ha).and
    (((hv.inner hv).eventually_ne hd).and (hb.eventually_ne one_ne_zero))).exists
  have hvn : W n j ≠ W n i := by
    intro he
    exact hd' (by simp [v, he])
  have he : ⟪W n j,u n⟫ = ⟪W n i,u n⟫ := by
    rw [← sub_eq_zero, ← inner_sub_left]
    change ⟪v n,u n⟫ = 0
    unfold u
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hd', sub_self]
  apply hn
  refine ⟨i, j, hvn.symm, ?_, ?_⟩
  · rw [real_inner_smul_right]
    exact inv_mul_cancel₀ hb'
  · rw [real_inner_smul_right, he]
    exact inv_mul_cancel₀ hb'

/-- By finiteness, eventually even a tie with the active label forces
the competing label to be active in the limit. -/
private theorem eventually_active_of_ge (hW : Tendsto W atTop (𝓝 G))
    (hz : z ∈ closure (cell G)) (i : Fin M) (hi : ⟪G i,z⟫ = 1) :
    ∀ᶠ n in atTop, ∀ j, ⟪W n i,z⟫ ≤ ⟪W n j,z⟫ → ⟪G j,z⟫ = 1 := by
  have he (k : Fin M) : Tendsto (fun n => ⟪W n k,z⟫) atTop (𝓝 ⟪G k,z⟫) :=
    (tendsto_pi_nhds.mp hW k).inner tendsto_const_nhds
  apply eventually_all.mpr
  intro j
  rcases ((cell_closure G z).mp hz j).eq_or_lt with hj | hj
  · exact Eventually.of_forall fun _ _ => hj
  have hneg : ⟪G j,z⟫ - ⟪G i,z⟫ < 0 := sub_neg.mpr (hj.trans_eq hi.symm)
  filter_upwards [((he j).sub (he i)).eventually_lt_const hneg] with n hn hle
  exact ((sub_neg.mp hn).not_ge hle).elim

/-- Near a nonexceptional limit wall, one original inequality describes the
entire cell locally. The radius works for all sufficiently late indices. -/
theorem flat_limit (hW : Tendsto W atTop (𝓝 G)) (hD : Tendsto D atTop (𝓝 L))
    (hh : ∀ j, Meets (W j) (D j)) (hb : ∀ j, ‖W j‖ ≤ 1)
    (hz : z ∈ closure (cell G)) (ha : z ∉ exceptionalPlanes G L)
    (i : Fin M) (hi : ⟪G i,z⟫ = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∃ j : Fin M, G j = G i ∧
      ∀ y ∈ ball z r, y ∈ cell (W n) ↔ ⟪W n j, y⟫ < 1 := by
  obtain ⟨R, hR, hclear⟩ := eventually_no_crossings hW hD hh ha
  -- The center and the test point can each lie up to r from z.
  let r := min (1/4 : ℝ) (R / (2 * (2*‖z‖+3) + 1))
  have hr : 0 < r := by unfold r; positivity
  have hsmall : r ≤ 1/4 := min_le_left _ _
  have hrad : r * (2 * (2*‖z‖+3) + 1) ≤ R :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  -- A slight radial contraction preserves the ordering of the evaluations.
  have hlim : Tendsto (fun t : ℝ => t • z) (𝓝[<] 1) (𝓝 z) := by
    have h : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
    simpa using (h.continuousWithinAt (x := (1:ℝ)) (s := Iio 1)).tendsto
  obtain ⟨t, ht, huz⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).and
    (Metric.tendsto_nhds.mp hlim r hr)).exists
  let u := t • z
  change dist u z < r at huz
  have hub : ‖u‖ ≤ ‖z‖ := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have hu : ∀ᶠ n in atTop, u ∈ cell (W n) := by
    apply eventually_all.mpr
    intro k
    have huG : ⟪G k,u⟫ < 1 := by
      unfold u
      rw [real_inner_smul_right]
      exact (mul_le_of_le_one_right ht.1.le ((cell_closure G z).mp hz k)).trans_lt ht.2
    exact ((tendsto_pi_nhds.mp hW k).inner tendsto_const_nhds).eventually_lt_const huG
  refine ⟨r, hr, ?_⟩
  filter_upwards [hclear, hu, eventually_active_of_ge hW hz i hi] with n hn hc hact
  let _ : Nonempty (Fin M) := ⟨i⟩
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun k => ⟪W n k,z⟫) Finset.univ_nonempty
  have hmax (k : Fin M) : ⟪W n k,u⟫ ≤ ⟪W n j,u⟫ := by
    unfold u
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hj k (Finset.mem_univ k)) ht.1.le
  refine ⟨j, unique_active hW hD hh ha i j hi (hact j (hj i (Finset.mem_univ i))), ?_⟩
  intro y hy
  refine ⟨fun h => h j, fun hjy k => ?_⟩
  by_contra! hk
  have huy : dist u y < r + r := by
    refine (dist_triangle u z y).trans_lt (add_lt_add huz ?_)
    rw [dist_comm]
    exact mem_ball.mp hy
  obtain ⟨w, hw, hdw⟩ := intersection_near (hb n) (subset_closure hc) hub (hmax k) hjy hk
    (by linarith only [huy, hsmall])
  refine hn w (mem_ball.mpr ?_) hw
  calc
    dist w z ≤ dist w u + dist u z := dist_triangle _ _ _
    _ < (2*‖z‖+3) * (r+r) + r := by
      rw [dist_comm w u]
      exact add_lt_add (hdw.trans_lt (mul_lt_mul_of_pos_left huy (by positivity))) huz
    _ ≤ R := by linarith only [hrad]

end Stacks.Polytope
