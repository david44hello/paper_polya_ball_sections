-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FreeForm
public import Stacks.PolyRay

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.FreeWave
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Polytope.Body
variable {d M : ℕ} (P : Body d M) (j : Fin P.n)

def image (x : Euc d) := P.mirrors.reflect j x + P.mirrors.shift j

theorem image_eq (x : Euc d) :
    P.image j x = x + (2 * P.gap j x) • P.normal j := by
  rw [image,Mirrors.reflect_apply,Mirrors.shift,Body.mirrors,Body.gap,mul_sub,sub_smul]
  dsimp only
  abel

theorem gap_image (x : Euc d) : P.gap j (P.image j x) = - P.gap j x := by
  rw [P.image_eq,gap,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,P.unit]
  unfold gap
  ring

theorem involution (x : Euc d) : P.image j (P.image j x) = x := by
  rw [P.image_eq,P.gap_image,P.image_eq,mul_neg,neg_smul,add_neg_cancel_right]

theorem image_isometry : Isometry (P.image j) :=
  Isometry.of_dist_eq fun x y => by
    rw [image,image,dist_add_right]
    exact (P.mirrors.reflect j).isometry.dist_eq _ _

theorem image_smooth : ContDiff ℝ ∞ (P.image j) :=
  (P.mirrors.reflect j).contDiff.add contDiff_const

theorem image_volume : MeasurePreserving (P.image j) :=
  (measurePreserving_add_right volume (P.mirrors.shift j)).comp
    (P.mirrors.reflect j).measurePreserving

theorem gap_closure {z : Euc d} (hz : z ∈ closure P.region) : 0 ≤ P.gap j z :=
  closure_minimal (s := P.region) (t := {x | 0 ≤ P.gap j x})
    (fun _ h => (P.mem_region.mp h j).le)
    (isClosed_le continuous_const (P.gap_continuous j)) hz

theorem nearer {z x : Euc d} (hz : z ∈ closure P.region) (hx : x ∈ closure P.region) :
    dist z x ≤ dist (P.image j z) x := by
  have he : P.image j z - x = (z-x) + (2*P.gap j z) • P.normal j := by rw [P.image_eq];abel
  rw [dist_eq_norm,dist_eq_norm,he,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_add_sq_real,real_inner_smul_right,real_inner_comm (P.normal j) (z-x),
    inner_sub_right,norm_smul,P.unit,mul_one,Real.norm_eq_abs,sq_abs]
  have h := mul_nonneg (P.gap_closure j hz) (P.gap_closure j hx)
  unfold gap at h ⊢
  nlinarith

def oddExtension (v : Euc d → ℝ) (x) := v x - v (P.image j x)

theorem image_odd (v : Euc d → ℝ) (x) :
    P.oddExtension j v (P.image j x) = -P.oddExtension j v x := by
  rw [oddExtension,oddExtension,involution,neg_sub]

theorem odd_inside {v : Euc d → ℝ} (hv : v ∈ testFunctions P.region)
    (x : Euc d) (hx : x ∈ P.region) : P.oddExtension j v x = v x := by
  have he : P.image j x ∉ tsupport v := by
    intro h
    have hp := P.mem_region.mp (hv.2.2 h) j
    rw [P.gap_image] at hp
    linarith [P.mem_region.mp hx j]
  rw [oddExtension,image_eq_zero_of_notMem_tsupport he,sub_zero]

theorem odd_test {v : Euc d → ℝ} (hv : v ∈ testFunctions P.region) :
    P.oddExtension j v ∈ testFunctions univ := by
  have hc : HasCompactSupport (v ∘ P.image j) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hv.2.1.isCompact.image (P.image_isometry j).continuous) ?_
    intro x hx
    exact ⟨P.image j x,subset_tsupport _ hx,P.involution _ _⟩
  exact ⟨hv.1.sub (hv.1.comp (P.image_smooth j)),hv.2.1.sub hc,subset_univ _⟩

end Stacks.Polytope.Body
