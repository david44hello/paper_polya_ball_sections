-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Tubes
public import Stacks.Crude

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Stacks.Face
open Stretch

variable {m d : ℕ} {U K D : Set (Euc m)} {W : ℕ → Set (Euc m)} {k : ℝ}


/-! When the closed top face has interior, each fixed expansion of that
interior eventually contains the high sections. Conversely the face is
compactly contained in each selected section. This gives both spectral
convergence and the strict decrease of the first eigenvalue. -/

def Closes (W : ℕ → Set (Euc m)) (K : Set (Euc m)) : Prop :=
  ∀ S : Set (Euc m), IsOpen S → K ⊆ S → ∀ᶠ j in atTop, W j ⊆ S

theorem outer {a : Euc m} (ha : a ∈ interior K) (hc : Convex ℝ K)
    {r : ℝ} (hr : 1 < r) : K ⊆ shrink a r (interior K) := by
  intro x hx
  have h : 0 < r := zero_lt_one.trans hr
  have ht := hc.combo_interior_self_mem_interior ha hx
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)) (inv_pos.mpr h).le (sub_add_cancel _ _)
  refine ⟨_,ht,?_⟩
  dsimp only
  rw [show (1-r⁻¹) • a + r⁻¹ • x - a = r⁻¹ • (x-a) by
    rw [sub_smul,one_smul,smul_sub]; abel,smul_inv_smul₀ h.ne']
  abel

theorem after_one {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝 1, p r) : ∃ r, 1 < r ∧ p r := by
  have he : ∀ᶠ r in 𝓝[>] (1:ℝ), 1 < r := self_mem_nhdsWithin
  exact (he.and (h.filter_mono nhdsWithin_le_nhds)).exists

theorem inner (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ r : ℝ, 1 < r ∧ shrink 0 r (interior K) ⊆ U := by
  have he : ∀ᶠ r : ℝ in 𝓝 1, ∀ x ∈ K, r • x ∈ U := by
    refine hk.induction_on (p := fun T => ∀ᶠ r : ℝ in 𝓝 1, ∀ x ∈ T, r • x ∈ U)
      (by simp) ?_ ?_ ?_
    · intro A B hab hb
      exact hb.mono fun _ hr x hx => hr x (hab hx)
    · intro A B ha hb
      filter_upwards [ha,hb] with r hra hrb x hx
      exact hx.elim (hra x) (hrb x)
    · intro x hx
      have hm : {p : ℝ × Euc m | p.1 • p.2 ∈ U} ∈ 𝓝 ((1:ℝ),x) :=
        (ho.preimage (continuous_fst.smul continuous_snd)).mem_nhds
          (show (1:ℝ) • x ∈ U by simpa using hs hx)
      obtain ⟨J,hJ,B,hB,h⟩ := mem_nhds_prod_iff.mp hm
      exact ⟨B,mem_nhdsWithin_of_mem_nhds hB,Eventually.mono hJ
        (fun r hr y hy => h (show (r,y) ∈ J ×ˢ B from ⟨hr,hy⟩))⟩
  obtain ⟨r,hr,hr'⟩ := after_one he
  refine ⟨r,hr,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  simpa using hr' x (interior_subset hx)

theorem monotone_eig (hm : 1 ≤ m) (hu : IsBoundedPosOpen U) (hi : U ⊆ D) (i : ℕ) :
    dirichletEig0 D i ≤ dirichletEig0 U i :=
  dirichletEig0_anti_domain hm hu.1 (nonempty_of_measure_ne_zero hu.2.2.ne') hi i

theorem strict_eig (hm : 1 ≤ m) (hk : IsCompact K) (hu : IsBoundedPosOpen (interior K))
    (ho : IsOpen D) (hs : K ⊆ D) :
    dirichletEig0 D 0 < dirichletEig0 (interior K) 0 := by
  obtain ⟨r,hr,hi⟩ := inner hk ho hs
  have hp := zero_lt_one.trans hr
  refine lt_of_le_of_lt (monotone_eig hm (Tubes.shrink_good hu 0 hp) hi _) ?_
  rw [Tubes.shrink_eig _ hp]
  exact div_lt_self (eigenvalue_pos hm hu.isFiniteVolOpen _) (one_lt_pow₀ hr (by decide))

theorem spectrum_limit (hm : 1 ≤ m) (hc : Convex ℝ K)
    (hu : IsBoundedPosOpen (interior K)) (hw : ∀ j, IsBoundedPosOpen (W j))
    (hi : ∀ j, K ⊆ W j) (hs : Closes W K) (i : ℕ) :
    Tendsto (fun j => dirichletEig0 (W j) i) atTop (𝓝 (dirichletEig0 (interior K) i)) := by
  obtain ⟨a,ha⟩ := nonempty_of_measure_ne_zero hu.2.2.ne'
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    have h : ContinuousAt (fun r : ℝ => dirichletEig0 (interior K) i / r^2) 1 := by
      fun_prop (disch := norm_num)
    have hh := h.eventually (Ioi_mem_nhds (show b < dirichletEig0 (interior K) i / (1:ℝ)^2 by
      simpa using hb))
    obtain ⟨r,hr,hr'⟩ := after_one hh
    have hp := zero_lt_one.trans hr
    filter_upwards [hs _ (Tubes.shrink_good hu a hp).1 (outer ha hc hr)] with j hj
    apply lt_of_lt_of_le _ (monotone_eig hm (hw j) hj i)
    rw [Tubes.shrink_eig a hp]
    exact hr'
  · intro b hb
    exact Eventually.of_forall fun j => lt_of_le_of_lt
      (monotone_eig hm hu (interior_subset.trans (hi j)) i) hb

theorem volume_limit (hc : Convex ℝ K) (hu : IsBoundedPosOpen (interior K))
    (hw : ∀ j, IsBoundedPosOpen (W j)) (hi : ∀ j, K ⊆ W j) (hs : Closes W K) :
    Tendsto (fun j => vol (W j)) atTop (𝓝 (vol (interior K))) := by
  obtain ⟨a,ha⟩ := nonempty_of_measure_ne_zero hu.2.2.ne'
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall fun j => hb.trans_le
      (ENNReal.toReal_mono (hw j).2.1.measure_lt_top.ne (measure_mono
        (interior_subset.trans (hi j))))
  · intro b hb
    have h : ContinuousAt (fun r : ℝ => r ^ m * vol (interior K)) 1 := by fun_prop
    have hh := h.eventually (Iio_mem_nhds (show (1:ℝ)^m * vol (interior K) < b by simpa using hb))
    obtain ⟨r,hr,hr'⟩ := after_one hh
    have hp := zero_lt_one.trans hr
    have hB := Tubes.shrink_good hu a hp
    filter_upwards [hs _ hB.1 (outer ha hc hr)] with j hj
    apply lt_of_le_of_lt (show vol (W j) ≤ vol (shrink a r (interior K)) from
      ENNReal.toReal_mono hB.2.1.measure_lt_top.ne (measure_mono hj))
    rw [Tubes.shrink_eq a hp,vol_translateSet,vol_dilateSet hp]
    exact hr'

end Stacks.Face
