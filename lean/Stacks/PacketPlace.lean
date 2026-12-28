-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketImage

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.FreeWave Stacks.Polytope Metric
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Packets
variable {d M : ℕ} {D : Set (Euc d)} {v : Euc d → ℝ} {δ : ℝ}

/-- A copy of a packet described in coordinates at its center. -/
structure Place (d : ℕ) where
  c : Euc d
  A : Euc d ≃ₗᵢ[ℝ] Euc d
  s : ℝ
  sign : s^2 = 1

namespace Place
variable (F : Place d)

def base (c : Euc d) : Place d := ⟨c,LinearIsometryEquiv.refl ℝ _,1,one_pow _⟩
def coord (x : Euc d) := F.A (x-F.c)
def carry (v : Euc d → ℝ) (x : Euc d) := F.s * v (F.coord x)
def drift (w : Euc d) (t : ℝ) : Place d :=
  { F with c := F.c + t • F.A.symm w }
def turnAt (P : Body d M) (i : Fin P.n) : Place d :=
  ⟨P.image i F.c,(P.mirrors.reflect i).trans F.A,-F.s,by rw [neg_sq,F.sign]⟩

theorem base_carry (c : Euc d) (v : Euc d → ℝ) (x : Euc d) :
    (base c).carry v x = v (x-c) := by simp [carry,base,coord]

theorem coord_smooth : ContDiff ℝ ∞ F.coord :=
  F.A.contDiff.comp (contDiff_id.sub contDiff_const)

theorem coord_norm (x : Euc d) : ‖F.coord x‖ = dist x F.c := by
  rw [coord,F.A.norm_map,dist_eq_norm]

theorem compact (hv : v ∈ testFunctions univ) : HasCompactSupport (F.carry v) := by
  have hc : Continuous (fun z => F.A.symm z + F.c) := by fun_prop
  refine HasCompactSupport.of_support_subset_isCompact (hv.2.1.isCompact.image hc) ?_
  intro x hx
  exact ⟨F.coord x,subset_tsupport _ (right_ne_zero_of_mul hx),by simp [coord]⟩

theorem support (hs : tsupport v ⊆ closedBall 0 δ) :
    tsupport (F.carry v) ⊆ closedBall F.c δ := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have h := mem_closedBall.mp (hs (subset_tsupport _ (right_ne_zero_of_mul
    (show F.s * v (F.coord x) ≠ 0 from hx))))
  rwa [dist_zero_right,coord_norm,← mem_closedBall] at h

theorem test (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall 0 δ)
    (hf : closedBall F.c δ ⊆ D) : F.carry v ∈ testFunctions D :=
  ⟨contDiff_const.mul (hv.1.comp F.coord_smooth),F.compact hv,(F.support hs).trans hf⟩

theorem coord_int (f : Euc d → ℝ) :
    (∫ x, f (F.coord x)) = ∫ x, f x := by
  rw [show (∫ x, f (F.coord x)) = ∫ x, f (F.A x) from
    integral_sub_right_eq_self (fun x => f (F.A x)) F.c]
  exact F.A.measurePreserving.integral_comp F.A.toMeasurableEquiv.measurableEmbedding f

theorem square (v : Euc d → ℝ) :
    (∫ x, F.carry v x ^ 2) = ∫ x, v x ^ 2 := by
  simp only [carry,mul_pow,F.sign,one_mul]
  exact F.coord_int fun x => v x ^ 2

theorem wave_carry (v : Euc d → ℝ) (t : ℝ) (x : Euc d) :
    wave (FreeWave.start (F.carry v)) t x =
      F.carry (wave (FreeWave.start v) t) x := by
  have h := move (v ∘ F.A) (-F.c) t x
  rw [turn] at h
  simp only [Function.comp_apply,← sub_eq_add_neg] at h
  exact (wave_mul F.s (v ∘ F.coord) t x).trans (congrArg (fun z => F.s * z) h)

theorem drift_carry (v : Euc d → ℝ) (w : Euc d) (t : ℝ) (x : Euc d) :
    (F.drift w t).carry v x = F.s * v (F.coord x - t • w) := by
  simp only [carry,coord,drift,← sub_sub,map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply]

theorem turn_carry (P : Body d M) (i : Fin P.n) (v : Euc d → ℝ) (x : Euc d) :
    (F.turnAt P i).carry v x = -F.carry v (P.image i x) := by
  have he : P.mirrors.reflect i (x - P.image i F.c) = P.image i x - F.c := by
    have hc (a b : Euc d) : P.image i a - P.image i b = P.mirrors.reflect i (a-b) := by
      rw [Body.image,Body.image,add_sub_add_right_eq_sub,map_sub]
    rw [← hc,P.involution]
  simp only [carry,coord,turnAt,LinearIsometryEquiv.trans_apply,he,neg_mul]

end Place
end Stacks.Packets
