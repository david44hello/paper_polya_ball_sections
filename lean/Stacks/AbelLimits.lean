-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.AbelStretch
public import Stacks.AbelProfile
public import Stacks.Slabs
public import Stacks.StretchPatches

@[expose] public section

noncomputable section
namespace Stacks.Abel

open MeasureTheory Filter Set Topology
open scoped ENNReal

open Drum Stretch

variable {d : ℕ} {F : Frame d} {V : Stretch.Domain d}
  {x : ℕ → Test d} {L : ℕ → ℝ} {k : ℝ}

/-- The maps have a fixed splitting, with no changes in the input domain. -/
structure Along (F : Frame d) (V : Stretch.Domain d) (x : ℕ → Test d) (L : ℕ → ℝ) : Prop where
  ge : ∀ j, 1 ≤ L j
  orig : ∀ j, (x j).U = V
  maps : ∀ j, (x j).A = linear F (zero_lt_one.trans_le (ge j))
  large : Tendsto L atTop atTop

theorem Along.comp {φ : ℕ → ℕ} (a : Along F V x L) (hφ : StrictMono φ) :
    Along F V (x ∘ φ) (L ∘ φ) :=
  ⟨fun _ => a.ge _, fun _ => a.orig _, fun _ => a.maps _, a.large.comp hφ.tendsto_atTop⟩

theorem Along.limit (a : Along F V x L) (hV : Smooth V) : Limit x V := by
  refine ⟨hV, fun j => by rw [a.orig]; exact hV, fun n => Eventually.of_forall fun j => ?_⟩
  simp only [a.orig]
  exact hV.near_self n

theorem Along.short (a : Along F V x L) (ho : Orthogonal F) (j : ℕ) : (x j).short = 1 := by
  rw [Test.short, a.maps]
  exact ho.short _ (a.ge j)

theorem Along.freq (a : Along F V x L) (ho : Orthogonal F) (j : ℕ) :
    (x j).freq = (x j).k := by rw [Test.freq, a.short ho, one_mul]

theorem Along.long (a : Along F V x L) (ho : Orthogonal F) :
    Tendsto (fun j => (x j).ratio 1) atTop atTop := by
  refine tendsto_atTop_mono (fun j => ?_) a.large
  rw [Test.ratio, a.short ho, div_one, a.maps]
  exact (ho.axes _).2

theorem Along.image (a : Along F V x L) (j : ℕ) :
    (x j).D = stretch F (L j) '' V := by rw [Test.D, a.orig, a.maps, linear_eq]

theorem Along.vol (a : Along F V x L) (ho : Orthogonal F) (hp : F.p = 1)
    (hV : IsBoundedPosOpen V) (j : ℕ) : Drum.vol (x j).D = L j * F.size V := by
  have hd := (x j).domain
  rw [a.image] at hd ⊢
  exact ho.volume_stretch hp hV (zero_lt_one.trans_le (a.ge j)) hd

/-- Local spectral input, restricted to this particular stretching family.
The existing patch estimates include exceptional regions and all errors. -/
def FixedPatches (F : Frame d) (V : Stretch.Domain d) : Prop :=
  ∀ (x : ℕ → Test d) (L : ℕ → ℝ), Along F V x L →
    Tendsto (fun j => (x j).k) atTop atTop →
    ∃ (φ : ℕ → ℕ) (P : (j : ℕ) → Partition (x (φ j))), StrictMono φ ∧ Nonempty (PatchEstimates P)

theorem fixedPatches_of_local (tr : LocalPatches d) (ho : Orthogonal F) (hV : Smooth V) :
    FixedPatches F V := by
  intro x L a hk
  apply tr x V (a.limit hV) _ (.inl (a.long ho))
  simpa only [a.freq ho] using hk

/-- At high frequency it suffices to have patch estimates on one
subsequence of each purported sequence of violations. -/
theorem Along.high (a : Along F V x L) (ho : Orthogonal F) (hV : Smooth V)
    (tr : FixedPatches F V) (hs : Small x)
    (hk : Tendsto (fun j => (x j).freq) atTop atTop) : False := by
  simp only [a.freq ho] at hk
  obtain ⟨φ, P, hφ, ⟨H⟩⟩ := tr x L a hk
  obtain ⟨R, hr, hR⟩ := ((a.limit hV).comp hφ).enclosure
  let b := c (d-1) / 4 * (1/R)
  have hb : 0 < b := by have := c_pos (d-1); unfold b; positivity
  obtain ⟨j, hj, hj', he⟩ := (((hs.comp hφ) (b/2) (by positivity)).and
    (hR.and (H.cover.vanish.eventually_lt_const (show 0 < b/2 by positivity)))).exists
  let t := x (φ j)
  have ht : Smooth t.U := (a.limit hV).members _
  have ha : b ≤ t.boundaryCoeff := by
    apply mul_le_mul_of_nonneg_left _ (by have := c_pos (d-1); positivity)
    rw [div_le_div_iff₀ hr (vol_pos t.domain), one_mul, mul_comm _ R]
    exact (Slabs.slab t.hd).area t R ht hr hj'
  change t.err < b/2 at he
  rw [Test.err_eq] at he
  let z := c d - count t.D t.k / t.weight
  have hz : b/2 < t.freq * z := by unfold z; linarith
  have hp := pos_of_mul_pos_right ((half_pos hb).trans hz) t.freq_pos.le
  change (1 + t.freq) * z < b/2 at hj
  linarith

/-- Only the outer boxes at a single fixed positive frequency are used.
The frequency is held fixed during both limits, and the box estimates
need not be uniform in the mesh index. -/
structure UpperBracket {p : ℕ} (q : ℕ → ℝ) (f : Euc p → ℝ) where
  hi : ℕ → Euc p → ℝ
  g : Euc p → ℝ
  int : Integrable g
  meas : ∀ i, AEStronglyMeasurable (hi i) volume
  dom : ∀ i, ∀ᵐ y, ‖hi i y‖ ≤ g y
  reg : ∀ᵐ y, Tendsto (fun i => hi i y) atTop (𝓝 (f y))
  boxes : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, q j ≤ (∫ y, hi i y) + ε

/-- The usual two-sided brackets supply these data by forgetting the lower side. -/
def upperOfBrackets {p : ℕ} {q : ℕ → ℝ} {f : Euc p → ℝ} (B : Brackets q f) :
    UpperBracket q f :=
  ⟨B.hi, B.g, B.hg, fun i => (B.meas i).2, fun i => (B.dom i).mono fun _ h => h.2,
   B.reg.mono fun _ h => h.2, fun i ε hε => (B.boxes i ε hε).mono fun _ h => h.2⟩

theorem UpperBracket.eventually_le {p : ℕ} {q : ℕ → ℝ} {f : Euc p → ℝ}
    (B : UpperBracket q f) {M : ℝ} (hm : (∫ y, f y) < M) :
    ∀ᶠ j in atTop, q j ≤ M := by
  have ht := tendsto_integral_of_dominated_convergence B.g B.meas B.int B.dom B.reg
  obtain ⟨i, hi⟩ := (ht.eventually_lt_const hm).exists
  simpa only [add_sub_cancel] using B.boxes i _ (sub_pos.mpr hi)

/-- The remaining bounded-frequency input uses the prescribed frame
throughout the sequence and the limit. -/
def FixedBrackets (F : Frame d) (V : Stretch.Domain d) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ L : ℕ → ℝ, (∀ j, 1 ≤ L j) → Tendsto L atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (UpperBracket
      (fun j => count (stretch F (L (φ j)) '' V) t / L (φ j)) (F.density V t))

theorem count_mono (t : Test d) {b : ℝ} (hb : t.k ≤ b) : count t.D t.k ≤ count t.D b := by
  have hne := (nonempty_of_measure_ne_zero t.domain.2.2.ne').ne_empty
  unfold count dirichletCount
  rw [ite_eq_right hne, ite_eq_right hne]
  exact Nat.cast_le.mpr (Set.ncard_le_ncard
    (fun i hi => le_trans hi (pow_le_pow_left₀ t.hk.le hb 2))
    (discrete (by have := t.hd; omega) t.D t.domain _))

theorem Along.finite (a : Along F V x L) (ho : Orthogonal F) (hp : F.p = 1)
    (hV : IsBoundedPosOpen V) (box : FixedBrackets F V) (hs : Small x)
    (hk : 0 < k) (ht : Tendsto (fun j => (x j).freq) atTop (𝓝 k))
    {t : ℝ} (hkt : k < t) (hu : F.model V t < c d * F.size V * k^d) : False := by
  obtain ⟨M, hm, hm'⟩ := exists_between hu
  obtain ⟨φ, hφ, ⟨B⟩⟩ := box t (hk.trans hkt) L a.ge a.large
  let b := (1+k) * (c d - M / (F.size V * k^d))
  have hv := mul_pos (F.size_pos hV) (pow_pos hk d)
  have hb : 0 < b := by
    apply mul_pos (by positivity)
    rw [sub_pos, div_lt_iff₀ hv, ← mul_assoc]
    exact hm'
  have hl : Tendsto (fun j => (1+(x j).freq) *
      (c d - M / (F.size V * (x j).freq^d))) atTop (𝓝 b) :=
    (tendsto_const_nhds.add ht).mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.div (tendsto_const_nhds.mul (ht.pow d)) hv.ne'))
  obtain ⟨i, hi, hj, hu', hq⟩ := ((B.eventually_le hm).and (hφ.tendsto_atTop.eventually
    ((ht.eventually_lt_const hkt).and ((hs (b/2) (by positivity)).and
      (hl.eventually_const_lt (show b/2 < b by linarith)))))).exists
  apply (hq.trans_le _).not_ge hu'.le
  unfold Test.deficit
  apply mul_le_mul_of_nonneg_left _ (by have := (x (φ i)).freq_pos; positivity)
  apply sub_le_sub_left
  have hL := zero_lt_one.trans_le (a.ge (φ i))
  rw [a.freq ho] at hj
  have he := div_le_div_of_nonneg_right (count_mono (x (φ i)) hj.le) hL.le
  rw [← a.image] at hi
  have hm'' := he.trans hi
  rw [Test.weight, a.vol ho hp hV, a.freq ho, mul_assoc, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right hm'' (mul_pos (F.size_pos hV) (pow_pos (x _).hk _)).le

theorem Along.impossible {K : Stretch.Domain F.m} {r : Euc F.p → ℝ} {w : ℝ → ℝ}
    (a : Along F V x L) (ho : Orthogonal F) (hV : Smooth V) (h : Sections F V K r w)
    (tr : FixedPatches F V) (box : FixedBrackets F V) (hs : Small x) : False := by
  rcases split_limit (fun j => (x j).freq) (fun j => (x j).freq_pos.le) with
    hk | ⟨k, hk, φ, hφ, ht⟩
  · exact a.high ho hV tr hs hk
  rcases hk.eq_or_lt with rfl | hk
  · exact (hs.comp hφ).zero (Slabs.slab (x 0).hd) ((a.limit hV).comp hφ) ht
  obtain ⟨t, hkt, hu⟩ := h.right_margin hV.1 hk
  exact (a.comp hφ).finite ho h.one hV.1 box (hs.comp hφ) hk ht hkt hu

end Stacks.Abel
end
