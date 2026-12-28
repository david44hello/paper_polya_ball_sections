-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyCrossing

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology

namespace Stacks.Polytope
variable {d M : ℕ} {P : Body d M} {R k : ℝ}

theorem tube_constant (d M : ℕ) (hd : 2 ≤ d) (R : ℝ) (hr : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ vol (Metric.ball (0 : Euc d) (2*R+1)) ≤ C ∧
      ∀ W : Planes d M, ∀ t : ℝ, 0 < t →
        vol (Metric.ball (0 : Euc d) (2*R+1) ∩ Metric.thickening t (crossings W)) ≤ C*t^2 := by
  obtain ⟨B,hB,h⟩ := Edges.finite_tube d M hd (2*R+1) (by linarith)
  let C := max B (vol (Metric.ball (0 : Euc d) (2*R+1)))
  have hc : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨C,hc,le_max_right _ _,fun W t ht => ?_⟩
  rcases le_total t 1 with he | he
  · exact (h W t ht he).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  exact (measureReal_mono inter_subset_left Metric.isBounded_ball.measure_lt_top.ne).trans
    ((le_max_right _ _).trans (le_mul_of_one_le_right hc.le (one_le_pow₀ he)))

namespace Position
variable (H : Position P k R)

theorem unit_le : Boxes.jac H.x.A * unitBallVol d ≤ P.surface * P.inradius := by
  refine le_trans ?_ P.volume_le_surface_mul_radius
  rw [H.member,vol_translateSet,Stretch.Test.D,Boxes.volume_map]
  exact mul_le_mul_of_nonneg_left (measureReal_mono H.inside H.x.hU.2.1.measure_lt_top.ne)
    (Boxes.jac_pos H.x.A).le

def tube (t : ℝ) := {z ∈ H.box | Metric.infDist (H.back z) H.edges ≤ 2*t}

theorem tube_vol {C : ℝ} (hc : 0 < C)
    (h : ∀ W : Planes d M, ∀ t : ℝ, 0 < t →
      vol (Metric.ball (0 : Euc d) (2*R+1) ∩ Metric.thickening t (crossings W)) ≤ C*t^2)
    {t : ℝ} (ht : 0 < t) :
    vol (H.tube t) ≤ Boxes.jac H.x.A * C * (3*R*t/P.inradius)^2 := by
  let S := Metric.ball (0 : Euc d) (2*R+1) ∩
    Metric.thickening (3*t/H.x.short) (crossings H.walls)
  have hb : H.forward '' S ⊆ H.box := image_mono inter_subset_left
  have hs := H.x.short_pos
  have hr := P.radius_pos
  have hle : 3*t/H.x.short ≤ 3*R*t/P.inradius := by
    rw [div_le_div_iff₀ hs hr]
    linarith [mul_le_mul_of_nonneg_left H.upper ht.le]
  refine (measureReal_mono (H.tube_subset ht) (H.box_bdd.subset hb).measure_lt_top.ne).trans ?_
  change vol (H.forward '' S) ≤ _
  rw [H.image_volume,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h _ _ (by positivity)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) hc.le)) (Boxes.jac_pos _).le

theorem bounds (d M : ℕ) (hd : 2 ≤ d) (R F : ℝ) (hr : 1 ≤ R) (hf : 0 < F) :
    ∃ A : ℝ, 0 < A ∧ ∀ {P : Body d M} {k : ℝ} (H : Position P k R),
      vol H.box ≤ F * (A * P.surface * P.inradius) ∧
      ∀ t : ℝ, 0 < t → vol (H.tube t) ≤ F * (A * P.surface / P.inradius * t^2) := by
  obtain ⟨C,hc,hb,h⟩ := tube_constant d M hd R hr
  have hv : 0 < unitBallVol d := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ zero_lt_one).ne' Metric.isBounded_ball.measure_lt_top.ne
  let B := C / unitBallVol d
  have hB : 0 < B := div_pos hc hv
  let A := B * (3*R)^2 / F
  have hp := zero_lt_one.trans_le hr
  refine ⟨A,by unfold A; positivity,fun {P} {k} H => ?_⟩
  have hs := P.radius_pos
  have hdet := Boxes.jac_pos H.x.A
  have hvol : Boxes.jac H.x.A * C ≤ B * (P.surface * P.inradius) :=
    calc
      _ = B * (Boxes.jac H.x.A * unitBallVol d) := by unfold B; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left H.unit_le hB.le
  constructor
  · rw [box,H.image_volume]
    refine (mul_le_mul_of_nonneg_left hb hdet.le).trans (hvol.trans ?_)
    calc
      _ ≤ B * (P.surface * P.inradius) * (3*R)^2 :=
        le_mul_of_one_le_right (mul_nonneg hB.le (mul_pos P.surface_pos hs).le)
          (one_le_pow₀ (by linarith))
      _ = _ := by unfold A; field_simp
  intro t ht
  refine (H.tube_vol hc h ht).trans
    ((mul_le_mul_of_nonneg_right hvol (sq_nonneg _)).trans_eq ?_)
  unfold A
  field_simp

end Position
end Stacks.Polytope
