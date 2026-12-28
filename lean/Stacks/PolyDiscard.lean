-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyGrid

@[expose] public noncomputable section
open Drum Set MeasureTheory Filter Topology
open scoped ENNReal
open Classical
namespace Stacks.Polytope.Sample

variable {d M : ℕ} {P : Body d M} {k R δ η : ℝ} (Q : Sample P k R)

def core (i : Fin Q.net.n) := Metric.ball (Q.net.c i) (Q.H.radii (Q.net.c i))

def discard (O : Set (Euc d)) : Finset (Fin Q.net.n) :=
  Finset.univ.filter fun i => ∀ z ∈ Q.core i, Q.H.origin z ∈ O

theorem witness {O : Set (Euc d)} {i : Fin Q.net.n} (hi : i ∉ Q.discard O) :
    ∃ z ∈ Q.core i, Q.H.origin z ∉ O := by
  simp only [discard,Finset.mem_filter,Finset.mem_univ,true_and] at hi
  push Not at hi
  exact hi

theorem union_subset (hk : k⁻¹ ≤ P.inradius) (O : Set (Euc d)) :
    (Q.charts hk).balls (Q.discard O) ⊆
      Q.H.forward '' (Metric.ball 0 (2*R+1) ∩ O) := by
  refine iUnion₂_subset fun i hi z hz => ?_
  have h : ∀ z ∈ Q.core i, Q.H.origin z ∈ O := by simpa [discard] using hi
  have hx : z ∈ Q.H.box := (Q.charts hk).contains i hz
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a,⟨ha,by simpa only [Q.H.inverse] using h _ hz⟩,rfl⟩

def budget (d : ℕ) (R δ η : ℝ) := factor d R * (δ*η) * unitBallVol d

theorem discard_volume (hk : k⁻¹ ≤ P.inradius) {O : Set (Euc d)}
    (hd : 0 < δ) (he : 0 < η) (hf : volume O < ⊤) (hv : vol O ≤ budget d R δ η) :
    vol ((Q.charts hk).balls (Q.discard O)) ≤
      (Q.charts hk).factor * (η * (δ * P.inradius) * P.surface) := by
  have hb : Q.H.forward '' (Metric.ball 0 (2*R+1) ∩ O) ⊆ Q.H.box :=
    image_mono inter_subset_left
  refine (measureReal_mono (Q.union_subset hk O)
    (Q.H.box_bdd.subset hb).measure_lt_top.ne).trans ?_
  change vol (Q.H.forward '' _) ≤ factor d R * _
  rw [Q.H.image_volume]
  refine (mul_le_mul_of_nonneg_left
    ((measureReal_mono inter_subset_right hf.ne).trans hv) (Boxes.jac_pos _).le).trans ?_
  have hp := factor_pos d Q.H.large
  calc
    _ = factor d R * (δ*η) * (Boxes.jac Q.H.x.A * unitBallVol d) := by unfold budget; ring
    _ ≤ factor d R * (δ*η) * (P.surface * P.inradius) :=
      mul_le_mul_of_nonneg_left Q.H.unit_le (by positivity)
    _ = _ := by ring

theorem small_open {Z : Set (Euc d)} (hz : volume Z = 0) (hr : 1 ≤ R)
    (hd : 0 < δ) (he : 0 < η) :
    ∃ O ⊇ Z, IsOpen O ∧ volume O < ⊤ ∧ vol O ≤ budget d R δ η := by
  have hp := factor_pos d hr
  have hu : 0 < unitBallVol d := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ one_pos).ne' Metric.isBounded_ball.measure_lt_top.ne
  have hb : 0 < budget d R δ η := by unfold budget; positivity
  obtain ⟨O,hO,ho,h⟩ := Z.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal (budget d R δ η))
    (by rw [hz]; exact ENNReal.ofReal_pos.mpr hb)
  exact ⟨O,hO,ho,h.trans ENNReal.ofReal_lt_top,(ENNReal.toReal_mono
    ENNReal.ofReal_ne_top h.le).trans_eq (ENNReal.toReal_ofReal hb.le)⟩

theorem offset {i : Fin Q.net.n} {z : Euc d} (hk : k⁻¹ ≤ P.inradius) (hz : z ∈ Q.core i) :
    ∃ u : Euc d, ‖u‖ ≤ R ∧
      Q.H.origin (Q.net.c i) = Q.H.origin z + Q.H.x.reverseMap u := by
  let w := Q.net.c i - z
  have hp := Q.H.x.short_pos
  refine ⟨Q.H.x.short⁻¹ • w,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp]
    have hs : shrinkFactor R ≤ 1 := by linarith [(factor_bounds Q.H.large).2.1]
    unfold w
    rw [← dist_eq_norm,dist_comm]
    exact (Metric.mem_ball.mp hz).le.trans ((mul_le_of_le_one_left (Q.H.g_pos _).le hs).trans
      ((Q.H.g_le hk _).trans Q.H.upper))
  · change Q.H.x.A.symm (Q.net.c i - Q.H.z) =
      Q.H.x.A.symm (z-Q.H.z) + Q.H.x.short • Q.H.x.A.symm (Q.H.x.short⁻¹ • w)
    rw [map_smul,smul_inv_smul₀ hp.ne',← map_add]
    unfold w
    congr 1
    abel

end Stacks.Polytope.Sample
