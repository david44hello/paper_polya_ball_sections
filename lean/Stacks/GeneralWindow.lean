-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.GeneralRegion

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Stacks.Polytope Metric
namespace Stacks.Short
variable {d : ℕ} {D : Set (Euc d)} {U : ℕ → Set (Euc d)} {q : ℕ → ℝ}
  (T : ∀ j, Patch.Spectrum (U j) (q j))

def Decays (D : Set (Euc d)) (a b : ℝ) (R : Connections d) :=
  ∀ ω : Direction d, ∀ v ∈ testFunctions D,
    (∀ x ∈ tsupport v, ∀ y ∈ tsupport v, (x,y,ω) ∉ R) →
    ∀ l : ℕ → ℝ, Tendsto l atTop atTop →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ t : ℝ, |2*π*t| ∈ Icc a b →
      Tendsto (fun j => together (T (φ (ψ j))) v (l (φ (ψ j)) • ω.val) t) atTop (𝓝 0)

/-- A closed set of connections on a bounded interval away from zero.
Only pairs with the same incoming and outgoing direction are tested. -/
def Connects (D : Set (Euc d)) (a b : ℝ) (R : Connections d) :=
  IsClosed R ∧
  (∀ x ∈ D, ∀ y ∈ D, ∀ ω : Direction d, (x,y,ω) ∈ R →
    ∃ t ∈ Icc a b, Linked D x y ω.val t) ∧
  Decays T D a b R

def Separated (D : Set (Euc d)) :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ R : Connections d, IsClosed R ∧
    (∀ᵐ x : Euc d ∂volume, x ∈ D →
      ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere, (x,x,ω) ∉ R) ∧ Decays T D a b R

def ConnectionsExist (D : Set (Euc d)) :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ R, Connects T D a b R

theorem ConnectionsExist.separated (h : ConnectionsExist T D) (hd : 2 ≤ d)
    (hs : Standard D) (ho : IsOpen D) : Separated T D := by
  intro a b ha hb
  obtain ⟨R,hR⟩ := h a b ha hb
  refine ⟨R,hR.1,hs.diagonal hd ho hR.1 ?_,hR.2.2⟩
  intro x hx ω hω
  obtain ⟨t,ht,hl⟩ := hR.2.1 x hx x hx ω hω
  exact ⟨t,ha.trans_le ht.1,hl⟩

theorem Separated.escape (h : Separated T D) (ho : IsOpen D) (L : ℝ) :
    ∀ᵐ x : Euc d ∂volume, x ∈ D →
      ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere, Escapes T x ω.val L := by
  let b := 2*π*(|L|+1)
  let a (n : ℕ) := 1/((n:ℝ)+1)
  have ha n : 0 < a n := by unfold a; positivity
  choose R hR using fun n => h (a n) b (ha n) (by unfold b;positivity)
  have he n := (hR n).2.1
  filter_upwards [ae_all_iff.mpr he] with x hx hi
  filter_upwards [ae_all_iff.mpr (fun n => hx n hi)] with ω hω A hA
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hA).exists
  obtain ⟨r,hr,hs'⟩ := Billiard.separate (hR n).1 (hω n)
  obtain ⟨s,hp,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hi)
  refine ⟨min r s,lt_min hr hp,?_⟩
  intro v hv hv' l hl
  have hsupp := hv'.trans (closedBall_subset_closedBall (min_le_left r s))
  have hvD : v ∈ testFunctions D :=
    ⟨hv.1,hv.2.1,hv'.trans ((closedBall_subset_closedBall (min_le_right r s)).trans hu)⟩
  have hq := (hR n).2.2 ω v hvD (fun y hy z hz => hs' _ (hsupp hy) _ (hsupp hz)) l hl
  intro φ hφ
  obtain ⟨ψ,hψ,hq'⟩ := hq φ hφ
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [hq'] with t ht ht' ht''
  refine ht ⟨hn.le.trans ht'',?_⟩
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self L]) (by positivity)

theorem Separated.regular (h : Separated T D) (ho : IsOpen D)
    (hi : ∀ x ∈ D, ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, closedBall x r ⊆ U j)
    (he : ∀ᵐ x : Euc d ∂volume, x ∉ D → Outside U x) :
    RegularWindow T := by
  intro L
  filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae (h.escape T ho L)] with x hx hh
  by_cases hD : x ∈ D
  · obtain ⟨r,hr,hj⟩ := hi x hD
    let A := r / (1+Real.sqrt d)
    have hl : A + Real.sqrt d * A = r := by
      rw [← one_add_mul]
      exact mul_div_cancel₀ r (by positivity : 1+Real.sqrt d ≠ 0)
    exact .inl ⟨⟨A,by unfold A;positivity,by rw [hl];exact hj⟩,hh hD⟩
  exact .inr (hx hD)

end Stacks.Short
