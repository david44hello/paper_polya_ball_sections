-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothDesmooth

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}
open Stacks.Polytope Metric
variable {ω : Direction d} {g : ℝ → ℝ} {b : ℝ}

variable {U : ℕ → Set (Euc d)} {Q : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (Q j)) {c : Euc d} {δ A : ℝ}

variable {η : ℕ → Euc d → ℝ}

def TestFamily (η : ℕ → Euc d → ℝ) :=
  (∀ j, η j ∈ testFunctions univ) ∧ Tests (fun j x => η j x ^ 2) 5

theorem TestFamily.bound (H : TestFamily η) (j) (x) : η j x ^ 2 ≤ 1 :=
  (le_abs_self _).trans (H.2.bound j x)

theorem TestFamily.vol (H : TestFamily η) (U : ℕ → Set (Euc d)) (j) :
    |∫ x in U j, η j x ^ 2| ≤ volume.real (closedBall (0 : Euc d) 5) := by
  have he : tsupport (fun x => η j x ^ 2) ⊆ closedBall (0 : Euc d) 5 := H.2.support _
  let E := closedBall (0 : Euc d) 5
  have hi : Integrable (E.indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const isBounded_closedBall.measure_lt_top.ne).integrable_indicator
      isClosed_closedBall.measurableSet
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi.integrableOn (.of_forall fun x => ?_)).trans
    ((setIntegral_le_integral hi (.of_forall fun x => ?_)).trans_eq ?_)
  · rw [Real.norm_eq_abs]
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact H.2.bound j x
    rw [indicator_of_notMem hx,
      show η j x ^ 2 = 0 from image_eq_zero_of_notMem_tsupport (f := fun y => η j y ^ 2) (x := x) (fun h => hx (he h)),abs_zero]
  · simp only [E,indicator];split <;> norm_num
  rw [integral_indicator isClosed_closedBall.measurableSet,setIntegral_const,smul_eq_mul,mul_one]

theorem edge_trace (hv : v ∈ testFunctions univ) (hb : ∀ x, v x^2 ≤ 1)
    (hf : Profile f a) (q : ℝ) :
    (∫ s, edges f q s ∂S.frequencies v 1) / q^(d-1) =
      ∫ x, v x^2 * normalized S f q x := by
  have hh := S.weighted_test hv.1.continuous hb (LocalCount.summable_mode S zero_lt_one
    ((hf.test q).decay (hf.edge_rapid q))) (hf.test q).even
  simp only [hh,normalized,← mul_div_assoc,integral_div]

def Cluster (T : ∀ j, Patch.Spectrum (U j) (Q j)) :=
  ∀ {f : ℝ → ℝ} {a : ℝ}, Profile f a → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ j in atTop, ∀ᵐ x, ‖x‖ ≤ 41/8 → |normalized (T j) f (Q j) x| ≤ C

theorem RegularWindow.edges (H : RegularWindow T) (hc : Cluster T)
    (hη : TestFamily η) (hQ : Tendsto Q atTop atTop) (hf : Shortenable f a) :
    Band.EdgeLimit d (fun j => (T j).frequencies (η j) 1) Q
      (fun j => ∫ x in U j, η j x ^ 2) f := by
  obtain ⟨C,hC,hb⟩ := hc hf.profile
  exact (H.bulk T hf hQ hη.2 hC hb).congr' (.of_forall fun j =>
    congrArg (fun z => z - (∫ x in U j, η j x ^ 2)*coefficient d f)
      (edge_trace (T j) (hη.1 j) (hη.bound j) hf.profile (Q j)).symm)

end Stacks.Packets
