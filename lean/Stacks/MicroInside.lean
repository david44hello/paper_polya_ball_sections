-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroTest

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

open Stacks.Short Stacks.Polytope Stacks.Billiard
variable {U : ℕ → Set (Euc d)} {q R : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (q j))

theorem common_radius (H : LocalWalls U D) {K : Set (Euc d)} (hc : IsCompact K)
    (hk : K ⊆ D) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, ∀ x ∈ K, closedBall x a ⊆ U j := by
  by_contra hn
  have he (n : ℕ) : ∃ j ≥ n, ∃ x ∈ K, ¬ closedBall x (1/((n:ℝ)+1)) ⊆ U j := by
    by_contra! he
    exact hn ⟨1/((n:ℝ)+1),by positivity,eventually_atTop.mpr ⟨n,he⟩⟩
  choose j hj x hx hh using he
  obtain ⟨c,hc,φ,hφ,ht⟩ := hc.tendsto_subseq hx
  obtain ⟨r,hr,hu⟩ := H.inside c (hk hc)
  have ha : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hp : Tendsto (fun n => 1/((φ n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨n,h₁,h₂,h₃⟩ := (((ha.comp hφ.tendsto_atTop).eventually hu).and
    ((ht.eventually (ball_mem_nhds c (half_pos hr))).and
      (hp.eventually_lt_const (half_pos hr)))).exists
  apply hh (φ n)
  intro y hy
  apply h₁
  rw [mem_closedBall]
  change 1/((φ n:ℝ)+1) < r/2 at h₃
  linarith [dist_triangle y (x (φ n)) c,mem_closedBall.mp hy,
    show dist (x (φ n)) c < r/2 from h₂]

theorem test_eventually (H : LocalWalls U D) (hv : v ∈ testFunctions D) :
    ∀ᶠ j in atTop, tsupport v ⊆ U j := by
  obtain ⟨a,ha,hh⟩ := common_radius H hv.2.1.isCompact hv.2.2
  exact hh.mono fun _ hj _ hx => hj _ hx (mem_closedBall_self ha.le)

variable {ρ : ℝ}
include S in
theorem supported (hv : v ∈ testFunctions univ) {t : ℝ}
    (ht : Real.sqrt d * |t| < ρ)
    (hi : ∀ x ∈ tsupport v, closedBall x ρ ⊆ D) :
    wave (FreeWave.start v) t ∈ testFunctions D := by
  have hg := wave_test S.dim hv t
  refine ⟨hg.1,hg.2.1,?_⟩
  intro x hx
  have hd := sub_pos.mpr ht
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hx _ hd
  by_contra hn
  apply hy
  apply zero_here S.dim hv
  intro z hz
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hn (hi z h (mem_closedBall.mpr (by
    linarith [dist_triangle x y z,dist_comm y z])))

theorem local_speed (hv : v ∈ testFunctions univ) (ha : Real.sqrt d*A ≤ ρ)
    (hi : ∀ x ∈ tsupport v, closedBall x ρ ⊆ D) : LocalSolution S v A := by
  have h : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast S.dim)
  intro t ht j
  exact weak S j (supported S hv ((mul_lt_mul_of_pos_left ht h).trans_le ha) hi)

end Stacks.Micro
