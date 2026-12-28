-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.InfimumRecovery
public import Stacks.StretchPatches

@[expose] public section

noncomputable section
namespace Stacks.Infimum

open Drum MeasureTheory Filter Set Topology Stacks.Stretch
open scoped ENNReal ContDiff
open Classical

/-!
## Matching the high-frequency endpoint

First extract a limit for the scalar boundary coefficients. Changing
frequency leaves the coefficients unchanged. At each new fixed
frequency apply the box theorem and choose a sufficiently late term
before invoking the high-frequency estimate on the diagonal.
-/

variable {d q : ℕ} {x : ℕ → Test d} {U : Set (Euc d)} {C : Family d} {b : ℝ}

/-- Change only the normalized frequency. -/
def tune (a : Test d) (k : ℝ) (hk : 0 < k) : Test d :=
  {a with k := k / a.short, hk := div_pos hk a.short_pos}

theorem tune_freq (a : Test d) {k : ℝ} (hk : 0 < k) : (tune a k hk).freq = k :=
  mul_div_cancel₀ _ a.short_pos.ne'

theorem deficit_eq (a : Test d) :
    a.deficit = (1 + a.freq⁻¹) * (a.boundaryCoeff - a.err) := by
  rw [Test.err_eq, sub_sub_cancel, Test.deficit, ← mul_assoc, add_mul 1 a.freq⁻¹, one_mul,
    inv_mul_cancel₀ a.freq_pos.ne', add_comm a.freq]

theorem high_limit (tr : LocalPatches d) (hu : Limit x U) (hq : 1 ≤ q) (hl : Long x q)
    (hk : Tendsto (fun j => (x j).freq) atTop atTop)
    (hb : Tendsto (fun j => (x j).boundaryCoeff) atTop (𝓝 b)) :
    Tendsto (fun j => (x j).deficit) atTop (𝓝 b) := by
  have he := tr.traces.vanish hu hk
    (.inl (tendsto_atTop_mono (fun j => (x j).ratio_le hq) hl))
  have h := (tendsto_const_nhds (x := (1 : ℝ)) |>.add hk.inv_tendsto_atTop).mul (hb.sub he)
  simp only [add_zero, sub_zero, one_mul] at h
  exact h.congr' (Eventually.of_forall fun j => (deficit_eq _).symm)

theorem boundary_pos (hu : Limit x U)
    (hb : Tendsto (fun j => (x j).boundaryCoeff) atTop (𝓝 b)) : 0 < b := by
  obtain ⟨R, hr, hR⟩ := hu.enclosure
  have hc := c_pos (d - 1)
  refine lt_of_lt_of_le (show 0 < c (d - 1)/4 * (1/R) by positivity) (ge_of_tendsto hb ?_)
  filter_upwards [hR] with j hj
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ hr (vol_pos (x j).domain), one_mul, mul_comm _ R]
  exact (Slabs.slab (x j).hd).area (x j) R (hu.members j) hr hj

/-- Uniform boundedness on the escaping sequence follows from the trace
estimate at a single sufficiently high frequency and nonnegativity of the
count. No surface change of variables is needed here. -/
theorem boundary_subseq (tr : LocalPatches d) (hc : CompactFamily C)
    (hx : ∀ j, (x j).U ∈ C) (hq : 1 ≤ q) (hl : Long x q) :
    ∃ b : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => (x (φ j)).boundaryCoeff) atTop (𝓝 b) := by
  obtain ⟨K, hK⟩ := uniform_weyl tr.traces hc 1 one_pos
  let t := max K 1
  have ht : 0 < t := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hh : ∀ᶠ j in atTop, (x j).boundaryCoeff ∈ Icc 0 (1 + t * c d) := by
    filter_upwards [tendsto_atTop.mp hl K] with j hj
    let a := tune (x j) t ht
    have hf : a.freq = t := tune_freq _ _
    have he := (le_abs_self a.err).trans
      (hK a (hx j) (hf.symm ▸ le_max_left _ _) (.inl (hj.trans ((x j).ratio_le hq))))
    rw [Test.err_eq, hf] at he
    have hn : 0 ≤ count a.D a.k / a.weight := div_nonneg (by unfold count; positivity)
      a.weight_pos.le
    change 0 ≤ a.boundaryCoeff ∧ a.boundaryCoeff ≤ _
    constructor
    · have := c_pos (d - 1)
      have := vol_pos a.domain
      have := a.short_pos
      unfold Test.boundaryCoeff area
      unfold unitBallVol
      positivity
    exact (sub_le_iff_le_add.mp he).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_self _ hn) ht.le))
  obtain ⟨b, _, φ, hφ, hb⟩ := tendsto_subseq_of_frequently_bounded isCompact_Icc.isBounded
    hh.frequently
  exact ⟨b, φ, hφ, hb⟩

/-- Read off all finite stretches from a previously extracted split. -/
def Fits (x : ℕ → Test d) (p : ℕ) (G : Frame d) : Prop :=
  G.p = p ∧ ∀ i : Fin G.m,
    Tendsto (fun j => (x j).ratio (d - i.val)) atTop (𝓝 (G.B i))

theorem split_profile (box : SplitBoxes d) (hu : Limit x U) (hs : Split x q)
    {k : ℝ} (hk : 0 < k) (ht : Tendsto (fun j => (x j).freq) atTop (𝓝 k)) :
    ∃ (G : Frame d) (φ : ℕ → ℕ), Fits x q G ∧ StrictMono φ ∧ Integrable (G.density U k) ∧
      Tendsto (fun j => (x (φ j)).deficit) atTop (𝓝 (G.profile U k)) := by
  obtain ⟨G, φ, hg, hφ, ha, hv, ⟨a⟩⟩ := box _ _ _ _ hu hs hk ht
  have hw : Tendsto (fun j => (x (φ j)).weight / (x (φ j)).jacobian q)
      atTop (𝓝 (G.size U * k ^ d)) := by
    refine (hv.mul ((ht.comp hφ.tendsto_atTop).pow d)).congr' (Eventually.of_forall fun j => ?_)
    have hpos := (x (φ j)).short_pos
    have hj := (x (φ j)).jacobian_pos hs.hd.le
    simp only [Function.comp_apply, Test.freq, Test.weight, mul_pow]
    field_simp
  have hn := a.limit.div hw (mul_pos (G.size_pos hu.smooth.1) (pow_pos hk _)).ne'
  have hl := (tendsto_const_nhds (x := (1 : ℝ)) |>.add (ht.comp hφ.tendsto_atTop)).mul
    ((tendsto_const_nhds (x := c d)).sub hn)
  refine ⟨G, φ, ⟨hg, ?_⟩, hφ, a.integrable, hl.congr' (Eventually.of_forall fun i => ?_)⟩
  · intro i
    have := G.dim
    obtain ⟨r, _, hr⟩ := hs.finite (d-i.val) (by omega) (by omega)
    rwa [← tendsto_nhds_unique (hr.comp hφ.tendsto_atTop) (ha i)]
  · simp only [Function.comp_apply, Pi.div_apply, Test.deficit,
      div_div_div_cancel_right₀ ((x (φ i)).jacobian_pos hs.hd.le).ne']

/-- The diagonal can be taken with one common splitting and one common
list of finite stretches at all frequencies. -/
theorem split_diagonal (tr : LocalPatches d) (box : SplitBoxes d) (hu : Limit x U)
    (hs : Split x q)
    (hb : Tendsto (fun j => (x j).boundaryCoeff) atTop (𝓝 b))
    {k : ℕ → ℝ} (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop) :
    ∃ G : ℕ → Frame d, (∀ n, Fits x q (G n) ∧ Integrable ((G n).density U (k n))) ∧
      Tendsto (fun n => (G n).profile U (k n)) atTop (𝓝 b) := by
  let y := fun n j => tune (x j) (k n) (hp n)
  have h (n : ℕ) : ∃ G : Frame d, ∃ i : ℕ, Fits x q G ∧ Integrable (G.density U (k n)) ∧
      n ≤ i ∧ dist (y n i).deficit (G.profile U (k n)) < 1 / (n + 1 : ℝ) := by
    have hu' : Limit (y n) U := ⟨hu.smooth, hu.members, hu.conv⟩
    have hf : Tendsto (fun j => (y n j).freq) atTop (𝓝 (k n)) := by
      simp only [y, tune_freq]
      exact tendsto_const_nhds
    have hs' : Split (y n) q := ⟨hs.hp, hs.hd, hs.long, hs.finite⟩
    obtain ⟨G, φ, ha, hφ, hi, ht⟩ := split_profile box hu' hs' (hp n) hf
    obtain ⟨j, hj, hj'⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop n)).and
      (Metric.tendsto_nhds.mp ht (1 / (n + 1 : ℝ)) (by positivity))).exists
    exact ⟨G, φ j, ⟨ha.1, ha.2⟩, hi, hj, hj'⟩
  choose G i hg hi hn he using h
  have ht : Tendsto i atTop atTop := tendsto_atTop_mono hn tendsto_id
  let z := fun n => y n (i n)
  have hz : Limit z U := ⟨hu.smooth, fun _ => hu.members _, hu.conv.comp ht⟩
  have hfreq : Tendsto (fun n => (z n).freq) atTop atTop := by
    simp only [z, y, tune_freq]
    exact hk
  have hlong : Long z q := Tendsto.comp (hs.long q hs.hp le_rfl) ht
  have hboundary : Tendsto (fun n => (z n).boundaryCoeff) atTop (𝓝 b) := hb.comp ht
  have hlim := high_limit tr hz hs.hp hlong hfreq hboundary
  refine ⟨G, fun n => ⟨hg n, hi n⟩, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hε)] with n ha hb'
  refine (dist_triangle _ (z n).deficit _).trans_lt ?_
  rw [dist_comm]
  exact (add_lt_add ((he n).trans hb') ha).trans_eq (add_halves ε)

/-- If the boundary coefficients converge along the maps, every prescribed
sequence of escaping frequencies admits profiles converging to that very
coefficient. Each finite frequency gets its own application of the box
theorem. The frames may vary because the theorem selects them existentially. -/
theorem high_diagonal (tr : LocalPatches d) (box : SplitBoxes d) (hu : Limit x U)
    (hq : 1 ≤ q) (hd : q < d) (hl : Long x q)
    (hb : Tendsto (fun j => (x j).boundaryCoeff) atTop (𝓝 b))
    {k : ℕ → ℝ} (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop) :
    ∃ G : ℕ → Frame d, (∀ n, q ≤ (G n).p ∧ Integrable ((G n).density U (k n))) ∧
      Tendsto (fun n => (G n).profile U (k n)) atTop (𝓝 b) := by
  obtain ⟨φ, p, hφ, hp', hs⟩ := split_axes hq hd hl
  obtain ⟨G, hg, h⟩ := split_diagonal tr box (hu.comp hφ) hs (hb.comp hφ.tendsto_atTop) hp hk
  exact ⟨G, fun n => ⟨hp'.trans (hg n).1.1.ge, (hg n).2⟩, h⟩

end Stacks.Infimum
end
