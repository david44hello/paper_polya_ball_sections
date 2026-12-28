-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Ball
public import Drum.Proofs.ProjectionCompact
public import Drum.Proofs.AxialReal
public import Stacks.PairEnergy
@[expose] public noncomputable section

open Drum Drum.Projection MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace Stacks.Pair
open Stationary
variable {n : ℕ} {S : Set (Euc n)} {u v : H n} {a : ℝ}


def Bad (hs : MeasurableSet S) := {b : ℝ | 0 ≤ b ∧
  ∃ w : H n, Supported S w ∧ ‖low w‖^2 = 1 ∧ Q hs b w ≤ 0}

theorem normalize (hs : MeasurableSet S) (ha : 0 ≤ a) (hv : Supported S v)
    (hne : low v ≠ 0) (h : Q hs a v ≤ 0) : a ∈ Bad hs := by
  obtain ⟨hh,hn⟩ := normal hv hne
  refine ⟨ha,_,hh,hn,?_⟩
  rw [Q_smul]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h

theorem closed_limit (hn : 1 ≤ n) (hs : IsFiniteVolOpen S)
    {b : ℕ → ℝ} (hb : Antitone b) (ht : Tendsto b atTop (𝓝 a))
    (h : ∀ j, b j ∈ Bad hs.1.measurableSet) : a ∈ Bad hs.1.measurableSet := by
  have h0 (j) := (h j).1
  choose f hf h1 hq using fun j => (h j).2
  let C := 1 + b 0 ^ 2
  have hc : 0 < C := by unfold C; positivity
  have hb' (j) : ‖f j‖^2 ≤ C := by
    have hj := hq j
    rw [Q,h1,mul_one] at hj
    have hh := pow_le_pow_left₀ (h0 j) (hb (Nat.zero_le j)) 2
    unfold C
    linarith [sq_nonneg ‖output hs.1.measurableSet (b j) (f j)‖]
  obtain ⟨w,φ,hφ,hw⟩ := weakSubseq f (Real.sqrt C)
    (fun j => (Real.le_sqrt (norm_nonneg _) hc.le).mpr (hb' j))
  have hW := supp_weak hs.1.measurableSet (fun j => hf (φ j)) hw
  have hu := mass_limit hn hs (fun j => hf (φ j)) hw (fun j => h1 (φ j)) hc.le
    (fun j => hb' (φ j))
  have hstrong := strong_decode hw (fun j => h1 (φ j)) hu
  have he := ht.comp hφ.tendsto_atTop
  have hout := output_limit hs.1.measurableSet hstrong he
  have hv := hw.lower (b := fun j => 1+(b (φ j))^2 -
      ‖output hs.1.measurableSet (b (φ j)) (f (φ j))‖^2)
    (fun j => by
      have hj := hq (φ j)
      rw [Q,h1,mul_one] at hj
      dsimp only [Function.comp_apply]
      linarith only [hj])
    (((he.pow 2).const_add 1).sub hout)
  refine ⟨ge_of_tendsto' ht h0,w,hW,hu,?_⟩
  rw [Q,hu,mul_one]
  linarith only [hv]

theorem start_positive (hn : 1 ≤ n) (hs : IsFiniteVolOpen S)
    (h : a ∈ Bad hs.1.measurableSet) : 0 < a := by
  obtain ⟨ha,w,hw,h1,hq⟩ := h
  refine lt_of_le_of_ne ha ?_
  rintro rfl
  rw [Q_eq] at hq
  have hne : decode n w ≠ 0 := by
    intro hz
    rw [← norm_decode,hz,norm_zero] at h1
    norm_num at h1
  exact (Ball.zero_cutoff hn (supp_iff.mp hw) hne).not_ge hq

theorem critical (hn : 1 ≤ n) (hs : IsFiniteVolOpen S)
    (hne : (Bad hs.1.measurableSet).Nonempty) :
    ∃ b : ℝ, 0 < b ∧ ∃ w : H n, Supported S w ∧ ‖low w‖^2 = 1 ∧
      Q hs.1.measurableSet b w = 0 ∧
      ∀ y : H n, Supported S y → 0 ≤ Q hs.1.measurableSet b y := by
  let B := Bad hs.1.measurableSet
  have hb : BddBelow B := ⟨0,fun _ h => h.1⟩
  obtain ⟨c,hm,ht,hf⟩ := exists_seq_tendsto_sInf hne hb
  have h := closed_limit hn hs hm ht hf
  have ha := start_positive hn hs h
  obtain ⟨_,w,hw,h1,hq⟩ := h
  have hall (y : H n) (hy : Supported S y) : 0 ≤ Q hs.1.measurableSet (sInf B) y := by
    by_cases hz : low y = 0
    · rw [Q,hz,norm_zero]; nlinarith [sq_nonneg ‖y‖,
        sq_nonneg ‖output hs.1.measurableSet (sInf B) y‖]
    refine ge_of_tendsto ((continuous_Q hs.1.measurableSet y).continuousWithinAt
      (x := sInf B) (s := Iio (sInf B))) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)]
      with t ht' ht₀
    exact le_of_not_gt fun he => (not_le.mpr ht') (csInf_le hb
      (normalize hs.1.measurableSet (le_of_lt ht₀) hy hz he.le))
  exact ⟨_,ha,w,hw,h1,le_antisymm hq (hall w hw),hall⟩

end Stacks.Pair
