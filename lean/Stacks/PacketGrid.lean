-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketBranch

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.FreeWave Stacks.Polytope Metric
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Packets
variable {d M : ℕ} {D : Set (Euc d)} {v : Euc d → ℝ} {δ : ℝ}

/-- The finite geometric hypotheses on a single subdivided path. -/
structure Grid (P : Body d M) (δ : ℝ) (c w : Euc d) (t : ℝ) (N : ℕ)
    (F : ℤ → Place d) : Prop where
  origin : F 0 = Place.base c
  fits : ∀ k : ℤ, k.natAbs ≤ N → closedBall (F k).c δ ⊆ P.region
  pass : ∀ k : ℤ, k.natAbs + 1 ≤ N →
    Passage P δ w t (F k) (F (k+1)) (F (k-1))
  plus : 2*δ < dist (F N).c c
  minus : 2*δ < dist (F (-(N:ℤ))).c c

variable {P : ℕ → Body d M} {q : ℕ → ℝ} {N : ℕ} {c w : Euc d} {t : ℝ}
    {F : ℕ → ℤ → Place d} (S : ∀ j, Patch.Spectrum (P j).region (q j))

theorem pulse_support (hs : tsupport v ⊆ closedBall 0 δ) (p : Euc d) (b : ℝ) :
    tsupport (pulse v p b) ⊆ closedBall 0 δ :=
  tsupport_mul_subset_right.trans hs

theorem pulse_sq (hv : v ∈ testFunctions univ) (p : Euc d) (b : ℝ) :
    (∫ x, pulse v p b x ^ 2) ≤ ∫ x, v x ^ 2 := by
  refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
    ((show MemLp v 2 from hv.1.continuous.memLp_of_hasCompactSupport hv.2.1).integrable_sq)
    (.of_forall fun x => ?_)
  dsimp only
  rw [pulse,mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (Real.abs_cos_le_one (2*Real.pi*⟪p,x⟫ + b)) 2

def copies (F : ℕ → ℤ → Place d) (v : Euc d → ℝ) (R : ℕ → ℝ) (w : Euc d) (b : ℕ → ℝ)
    (j : ℕ) (k : ℤ) := (F j k).carry (pulse v (R j • w) (b j))

theorem Grid.chain (hG : ∀ᶠ j in atTop, Grid (P j) δ c w t N (F j))
    (hδ : 0 ≤ δ) (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall 0 δ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hw : ‖w‖ = 1) (b : ℕ → ℝ) :
    Chain S (fun j => angle (P j).region t) N (copies F v R w b) := by
  have hm (k : ℤ) (hk : k.natAbs ≤ N) :
      ∀ᶠ j in atTop, copies F v R w b j k ∈ testFunctions (P j).region := by
    filter_upwards [hG] with j hj
    exact (F j k).test (pulse_test hv _ _) (pulse_support hs _ _) (hj.fits k hk)
  refine ⟨hm,⟨∫ x, v x ^ 2,?_⟩,?_⟩
  · filter_upwards [hm 0 (by simp)] with j hj
    have hi : MemLp (copies F v R w b j 0) 2 := hj.1.continuous.memLp_of_hasCompactSupport hj.2.1
    refine (setIntegral_le_integral hi.integrable_sq (.of_forall fun x => sq_nonneg _)).trans ?_
    rw [copies,Place.square]
    exact pulse_sq hv _ _
  intro k hk
  let u := copies F v R w b
  let E (j : ℕ) (e : Euc d → ℝ) := MemLp e 2 ∧
    Advances (S j) (angle (P j).region t) (u j k) (u j (k+1)) (u j (k-1)) e ∧
    (∫ x in (P j).region, e x ^ 2) ≤ 4 * ∫ x, defect (pulse v (R j • w) (b j)) t w x ^ 2
  let e j := Classical.epsilon (E j)
  have he : ∀ᶠ j in atTop, E j (e j) := by
    filter_upwards [hG] with j hj
    exact Classical.epsilon_spec ((hj.pass k hk).step (S j) hδ (pulse_test hv _ _)
      (pulse_support hs _ _) (hj.fits k (by omega)) (hj.fits (k+1) (by omega))
      (hj.fits (k-1) (by omega)))
  refine ⟨e,he.mono (fun j hj => ⟨hj.1,hj.2.1⟩),?_⟩
  have h := (real_translation hv hR (w := fun _ => w) (fun _ => hw) t b).const_mul 4
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun j => integral_nonneg fun _ => sq_nonneg _) (he.mono fun j hj => hj.2.2)

theorem Place.disjoint {F G : Place d} (hs : tsupport v ⊆ closedBall 0 δ)
    (hd : 2*δ < dist F.c G.c) : (∫ x, F.carry v x * G.carry v x) = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  by_contra hn
  have hx := mem_closedBall.mp (F.support hs (subset_tsupport _ (left_ne_zero_of_mul hn)))
  have hy := mem_closedBall.mp (G.support hs (subset_tsupport _ (right_ne_zero_of_mul hn)))
  linarith [dist_triangle F.c x G.c,dist_comm F.c x]

end Stacks.Packets
