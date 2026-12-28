-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.ThinProduct
public import Drum.Proofs.Axial

@[expose] public noncomputable section
open Drum Real MeasureTheory Set Filter
open scoped ENNReal
namespace Stacks.Paper

/-- The directional Fourier kernel vanishes only on the frequency line.
In dimension at least two this is a null set. The Fourier power of the
indicator has positive integral by Plancherel. -/
theorem axis_positive (B : Domain) (hq : 2 ≤ B.dim) (e : Euc B.dim) (he : ‖e‖ = 1) :
    0 < ceB B.carrier e 1 := by
  obtain ⟨R,rfl⟩ := Axial.direction hq he
  let e := Axial.coords R (1,0)
  have hi := (GaussianShift.shift_average B.good.1 B.good.2.2 he 1).1
  by_contra! hn
  have hz := (integral_eq_zero_iff_of_nonneg (fun ξ => show
      0 ≤ ceK B.dim (1 * ceR e ξ) * ‖ceP B.carrier ξ‖^2 by
      unfold ceK; dsimp; positivity) hi).mp
    (le_antisymm hn (Moment.ceB_nonneg _ _ _))
  have : Nonempty (Fin (B.dim-1)) := ⟨⟨0,by omega⟩⟩
  have hpos : ∀ᵐ z : Axial.Plane B.dim, z ≠ 0 := by rw [ae_iff]; simp
  apply B.size_pos.ne'
  unfold Domain.size
  rw [← (Axial.cePlancherel B.good.1.measurableSet B.good.2.2).2,
    ← (Axial.coords_mp R).integral_comp (Axial.coords R).toHomeomorph.measurableEmbedding
      (fun ξ => ‖ceP B.carrier ξ‖^2)]
  apply integral_eq_zero_of_ae
  filter_upwards [(Axial.coords_mp R).quasiMeasurePreserving.ae hz,
    Measure.quasiMeasurePreserving_snd.ae hpos] with p hp hp'
  have hne : 0 < ceK B.dim (1 * ceR e (Axial.coords R p)) := by
    have hn' : 0 < ‖p.2‖ := norm_pos_iff.mpr hp'
    unfold e
    rw [Axial.coords_ceR, ceK]
    dsimp
    positivity
  exact (mul_eq_zero.mp hp).resolve_left hne.ne'

theorem perimeter_positive (B : Domain) (hq : 2 ≤ B.dim) (e : Euc B.dim) (he : ‖e‖ = 1) :
    0 < B.sectionPerimeter e := by
  by_contra! h
  have hz : B.sectionPerimeter e = 0 := nonpos_iff_eq_zero.mp h
  have hh := SectionBV.ceB_bound B hq e he (by rw [hz]; exact ENNReal.zero_ne_top) 1 one_pos
  rw [hz, ENNReal.toReal_zero, mul_zero] at hh
  exact (axis_positive B hq e he).not_ge hh

/-- The upper endpoint of the explicit scale in B1.3 is itself a
positive admissible scale whenever the section perimeter is finite. -/
theorem scale_positive (A B : Domain) (hq : 2 ≤ B.dim) (e : Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤) :
    0 < A.iso * B.size / (32 * (B.sectionPerimeter e).toReal) := by
  have hd : 0 < A.dim := A.hd
  have hw : 0 < unitBallVol A.dim := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc A.dim) zero_lt_one).ne' measure_ball_lt_top.ne
  have ha := A.size_pos
  have hb := B.size_pos
  have hp := ENNReal.toReal_pos (perimeter_positive B hq e he).ne' hf
  unfold Domain.iso
  positivity

end Stacks.Paper
