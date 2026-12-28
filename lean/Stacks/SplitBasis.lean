-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.BoundedVolume
public import Stacks.StretchAxes
public import Stacks.SplitWeights

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff
namespace Stacks.Splitting
open Stretch

variable {m p d : ℕ} {U : Set (Euc d)} {x : ℕ → Test d}


open Bounded

abbrev Rotation (d : ℕ) := Euc d ≃ₗᵢ[ℝ] Euc d
def rotOp (R : Rotation d) : Op d := R.toContinuousLinearEquiv.toContinuousLinearMap

/-- Put the shortest axis first. There is no assumption that the singular
values are distinct. -/
def orientation (a : Test d) : Rotation d :=
  ((rightBasis (normalized a)).reindex Fin.revPerm).repr.symm

theorem orientation_eq (a : Test d) (v : Euc d) :
    ‖normalized a (orientation a v)‖^2 =
      ∑ i : Fin d, a.ratio (d-i.val)^2 * (v i)^2 := by
  rw [norm_sq_apply, ← Equiv.sum_comp (Fin.revPerm : Fin d ≃ Fin d)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ⟪rightBasis (normalized a) i.rev, orientation a v⟫ = v i := by
    let b := (rightBasis (normalized a)).reindex Fin.revPerm
    have h := b.repr_apply_apply (b.repr.symm v) i
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    unfold b at h
    rw [OrthonormalBasis.reindex_apply] at h
    exact h.symm
  have hv : sv (normalized a) i.rev = a.ratio (d-i.val) := by
    have hi : i.rev.val = d-i.val-1 := by simp; omega
    simpa only [sv,hi] using sv_normalized a (show d-i.val ≤ d by omega)
  change sv (normalized a) i.rev ^ 2 * ⟪rightBasis (normalized a) i.rev,orientation a v⟫^2 = _
  rw [he,hv]

theorem compact_rotation (R : ℕ → Rotation d) :
    ∃ Q : Rotation d, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => rotOp (R (φ j))) atTop (𝓝 (rotOp Q)) := by
  have hb (j) : rotOp (R j) ∈ Metric.closedBall (0 : Op d) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖R j z‖ ≤ 1 * ‖z‖
    rw [(R j).norm_map,one_mul]
  obtain ⟨A,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have he (z) : ‖A z‖ = ‖z‖ := by
    have ha : Continuous (fun B : Op d => ‖B z‖) := by fun_prop
    refine tendsto_nhds_unique ((ha.tendsto _).comp ht) ?_
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => ((R (φ j)).norm_map z).symm)
  let L : Euc d →ₗᵢ[ℝ] Euc d := ⟨A.toLinearMap,he⟩
  let Q := LinearIsometryEquiv.ofSurjective L
    (LinearMap.injective_iff_surjective.mp L.injective)
  exact ⟨Q,φ,hφ,ht⟩

/-- Inverse scaling of the transverse coordinates in a limiting frame. -/
def rescale (B : Fin m → ℝ) (hb : ∀ i, 0 < B i) : Stretch.Map m :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun z := WithLp.toLp 2 fun i => z i / B i
    invFun z := WithLp.toLp 2 fun i => z i * B i
    left_inv z := by ext i; exact div_mul_cancel₀ _ (hb i).ne'
    right_inv z := by ext i; exact mul_div_cancel_right₀ _ (hb i).ne'
    map_add' u v := by ext i; exact add_div (u i) (v i) (B i)
    map_smul' a v := by ext i; exact mul_div_assoc a (v i) (B i) }

def chart (h : m+p=d) (R : Rotation d) (B : Fin m → ℝ) (hb : ∀ i, 0 < B i) :
    (Euc m × Euc p) ≃L[ℝ] Euc d :=
  ((rescale B hb).prodCongr (ContinuousLinearEquiv.refl ℝ (Euc p))).trans
    ((Infimum.coords h).symm.trans R.toContinuousLinearEquiv)

theorem chart_metric (h : m+p=d) (R : Rotation d) (B : Fin m → ℝ) (hb : ∀ i, 0 < B i)
    (v : Euc m) (w : Euc p) :
    ‖chart h R B hb (v,w)‖^2 = (∑ i, (v i / B i)^2) + ‖w‖^2 := by
  change ‖R ((Infimum.coords h).symm (rescale B hb v,w))‖^2 = _
  rw [R.norm_map,Infimum.coords_norm h,ContinuousLinearEquiv.apply_symm_apply]
  rfl

end Stacks.Splitting
