-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroLaws

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {ψ : ℝ → ℝ} {A C δ l τ : ℝ}

variable {E : Set (Euc d)} {r : ℝ} {I : Finset ℕ} {L : ℕ → ℝ} {u f : ℕ → Euc d → ℝ}

def linear (I : Finset ℕ) (c : ℕ → ℝ) (u : ℕ → Euc d → ℝ) (x : Euc d) :=
  ∑ i ∈ I, c i * u i x

def imageMode (L : ℕ → ℝ) (u f : ℕ → Euc d → ℝ) (i : ℕ) (x : Euc d) :=
  f i x - L i^2 * u i x

theorem linear_lp (c : ℕ → ℝ) (hu : ∀ i ∈ I, MemLp (u i) 2) : MemLp (linear I c u) 2 :=
  memLp_finsetSum I (f := fun i x => c i * u i x) fun i hi => (hu i hi).const_mul _

theorem Component.data (h : Component E r A C I L u f) (i : ℕ) (hi : i ∈ I) : MemLp (u i) 2 := by
  obtain ⟨_,hp,_⟩ := h.condition i hi
  exact hp.2.1

theorem Component.image (h : Component E r A C I L u f) (i : ℕ) (hi : i ∈ I) :
    MemLp (imageMode L u f i) 2 :=
  (h.source i hi).sub ((h.data i hi).const_mul _)

theorem Component.transfer (h : Component E r A C I L u f) (i : ℕ) (hi : i ∈ I)
    {v : Euc d → ℝ} (hv : v ∈ testFunctions E) :
    (∫ x, u i x * FreeWave.lap v x) = ∫ x, imageMode L u f i x * v x := by
  have ha : Integrable (fun x => f i x * v x) := (h.source i hi).integrable_mul (lp_test hv)
  have hb : Integrable (fun x => u i x * v x) := (h.data i hi).integrable_mul (lp_test hv)
  simp only [imageMode,sub_mul,mul_assoc (L i ^ 2)]
  rw [integral_sub ha (hb.const_mul _),integral_const_mul,eq_sub_iff_add_eq]
  exact h.equation i hi _ hv

theorem Component.distribution (h : Component E r A C I L u f) (c : ℕ → ℝ)
    {v : Euc d → ℝ} (hv : v ∈ testFunctions E) :
    (∫ x, linear I c u x * FreeWave.lap v x) = ∫ x, linear I c (imageMode L u f) x * v x := by
  have hi {z : ℕ → Euc d → ℝ} (hz : ∀ i ∈ I, MemLp (z i) 2)
      {w : Euc d → ℝ} (hw : w ∈ testFunctions E) (i) (hi : i ∈ I) :
      Integrable (fun x => c i*(z i x * w x)) :=
    ((hz i hi).integrable_mul (lp_test hw)).const_mul _
  simp only [linear,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (hi h.data (lap_mem hv)),integral_finsetSum _ (hi h.image hv)]
  exact Finset.sum_congr rfl fun i hx => by rw [integral_const_mul,integral_const_mul,h.transfer i hx hv]

theorem Component.graphNorm (h : Component E r A C I L u f) (c : ℕ → ℝ) :
    sumPower I c (imageMode L u f) ≤
      2 * (sumPower I (fun i => c i*L i^2) u + sumPower I c f) := by
  let a := fun i => c i*L i^2
  have hi := (linear_lp a h.data).integrable_sq
  have hj := (linear_lp c h.source).integrable_sq
  change mass _ ≤ 2 * (mass (linear I a u) + mass (linear I c f))
  unfold mass
  rw [← integral_add hi hj,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
    ((hi.add hj).const_mul _) (.of_forall fun x => ?_)
  have he (x) : (∑ i ∈ I, c i*imageMode L u f i x) = linear I c f x - linear I a u x := by
    simp [linear,imageMode,mul_sub,Finset.sum_sub_distrib,a,mul_assoc]
  dsimp only [Pi.add_apply]
  rw [he]
  nlinarith only [sq_nonneg (linear I c f x + linear I a u x)]

end Stacks.Micro
