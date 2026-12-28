-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroLap

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

def along (v : Euc d → ℝ) (w x : Euc d) := ∑ i, w i * pd i v x

theorem along_mem (hv : v ∈ testFunctions D) : along v w ∈ testFunctions D := by
  rw [show along v w = ∑ i, w i • pd i v by ext x;simp [along]]
  exact (testFunctions D).sum_mem fun i _ => (testFunctions D).smul_mem _ (pd_mem hv i)

def residue (v : Euc d → ℝ) (A : ℝ) (x : Euc d) := lap v x + A^2 * v x

theorem lp_test (hv : v ∈ testFunctions D) : MemLp v 2 :=
  hv.1.continuous.memLp_of_hasCompactSupport hv.2.1

theorem residue_test (hv : v ∈ testFunctions D) : residue v A ∈ testFunctions D :=
  (testFunctions D).add_mem (lap_mem hv) ((testFunctions D).smul_mem (A^2) hv)

theorem residue_id (hv : v ∈ testFunctions D) (hw : ‖w‖ = 1) (R b : ℝ) (x : Euc d) :
    residue (pulse v (R • w) b) (2*π*R) x =
      tone (2*π*R) w b x * lap v x +
      2*(2*π*R) * along v w x * tone (2*π*R) w (b+π/2) x := by
  have hp : pulse v (R • w) b = fun z => tone (2*π*R) w b z * v z := by
    ext z
    rw [pulse,tone,real_inner_smul_left,← mul_assoc]
  rw [residue,hp,lap]
  simp_rw [tone_second hv]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    ← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq,hw,
    one_pow,mul_one,sub_add_cancel]
  rfl

def cost (v : Euc d → ℝ) (w : Euc d) := 2 * mass (lap v) + 8 * mass (along v w)

theorem residue_bound (hv : v ∈ testFunctions D) (hw : ‖w‖ = 1)
    {R : ℝ} (hR : 1 ≤ 2*π*R) (b : ℝ) :
    mass (residue (pulse v (R • w) b) (2*π*R)) ≤ (2*π*R)^2 * cost v w := by
  have hi := (lp_test (lap_mem hv)).integrable_sq
  have hj := (lp_test (along_mem (w := w) hv)).integrable_sq
  have hu := (lp_test (residue_test (A := 2*π*R) (pulse_test hv (R • w) b))).integrable_sq
  unfold cost mass
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul 2)
    (hj.const_mul 8),← integral_const_mul]
  apply integral_mono hu (((hi.const_mul 2).add (hj.const_mul 8)).const_mul _)
  intro x
  dsimp only [Pi.add_apply]
  rw [residue_id hv hw]
  have ht (z : ℝ) : (tone (2*π*R) w z x)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _)
      (show |tone (2*π*R) w z x| ≤ 1 from Real.abs_cos_le_one _) 2
  have h₁ := mul_le_mul_of_nonneg_right (ht b) (sq_nonneg (lap v x))
  have h₂ := mul_le_mul_of_nonneg_left (ht (b+π/2)) (sq_nonneg (2*(2*π*R)*along v w x))
  have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ hR (n := 2)) (sq_nonneg (lap v x))
  nlinarith only [h₁,h₂,h₃,sq_nonneg
    (tone (2*π*R) w b x * lap v x -
      2*(2*π*R)*along v w x * tone (2*π*R) w (b+π/2) x)]

theorem project_residue (hv : v ∈ testFunctions D) (j : ℕ) (A : ℝ) :
    project S (residue v A) j = (A^2-dirichletEig0 D j) * project S v j := by
  simp only [project,residue,l2Inner,mul_add,mul_left_comm (S.φ j _) (A^2)]
  have hi : Integrable (fun x => S.φ j x * lap v x) :=
    (S.basis.rep j).lp.integrable_mul (lp_test (lap_mem hv))
  have hu : Integrable (fun x => S.φ j x * v x) :=
    (S.basis.rep j).lp.integrable_mul (lp_test hv)
  rw [integral_add hi (hu.const_mul _),integral_const_mul,weak S _ hv]
  ring

end Stacks.Micro
