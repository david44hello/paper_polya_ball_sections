-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyRegular

@[expose] public noncomputable section
open Drum Set Filter MeasureTheory Topology

namespace Stacks.Polytope
variable {d M : ℕ}

/-- The only local inputs in this version are the rough bound at all scales
and the limit on patches with regular affine limiting sections. -/
def LocalEstimates (d M : ℕ) : Prop :=
  ∀ {P : ℕ → Body d M} {k : ℕ → ℝ} (S : Sequence P k), S.Rough ∧ S.Refined

theorem localization (hd : 2 ≤ d) (hw : LocalEstimates d M) : Localization d M := by
  intro P k hk ht
  obtain ⟨φ,hφ,⟨S⟩⟩ := prepare hd hk ht
  obtain ⟨⟨B,hB,hb⟩,hh⟩ := hw S
  obtain ⟨A,hA,ha⟩ := Sample.volume_bounds d M hd S.R S.large
  refine ⟨φ,max A B,hφ,hA.trans_le (le_max_left _ _),fun δ hδ _ η hη => ?_⟩
  obtain ⟨O,hs,ho,hf,hv⟩ := Sample.small_open S.bad_null S.large hδ hη
  filter_upwards [hb,S.uniform hh ho hs hδ (mul_pos hη hδ)] with j hj hu
  obtain ⟨hbox,hedge⟩ := ha (S.Q j) (S.high j)
  have h₁ := (P (φ j)).surface_pos
  have h₂ := (P (φ j)).radius_pos
  have h₃ : 0 < (S.charts j).factor := (S.charts j).factor_pos
  refine ⟨_,S.patches j,S.charts j,(S.Q j).discard O,?_,?_,
    (S.Q j).discard_volume (S.high j) hδ hη hf hv,?_,?_⟩
  · refine hbox.trans ?_
    apply mul_le_mul_of_nonneg_left _ h₃.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h₁.le) h₂.le
  · intro t h _
    refine (hedge t h).trans ?_
    apply mul_le_mul_of_nonneg_left _ h₃.le
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h₁.le) h₂.le) (sq_nonneg _)
  · intro i
    exact (S.relative_le j i _).mp ((hj i).trans (le_max_right _ _))
  intro i hi hi'
  refine ((S.relative_le _ _ _).mp (hu i hi hi')).trans ?_
  have hki := hk (φ j)
  have hg : 0 < (S.patches j).g i := (S.patches j).positive i
  have hle : δ ≤ (S.patches j).g i / (P (φ j)).inradius := (le_div_iff₀ h₂).mpr hi.le
  change η * δ * k (φ j) ^ (d-1) * (S.patches j).g i ^ (d-1) ≤ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle hη.le) (pow_pos hki _).le) (pow_pos hg _).le).trans_eq ?_
  rw [show (S.patches j).g i ^ d = (S.patches j).g i ^ (d-1) * (S.patches j).g i by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  ring

theorem weyl (hd : 2 ≤ d) (hw : LocalEstimates d M) : UniformWeyl d M :=
  uniformWeyl_of_localization hd (localization hd hw)

theorem three (hM : 4 ≤ M) (hw : LocalEstimates 3 M) (tw : Stretch.PlanarCount) :
    UniformWeyl 3 M ∧ UniformGap M ∧ HighIndex M :=
  ⟨weyl (by decide) hw,gap_and_index hM (weyl (by decide) hw) tw⟩

end Stacks.Polytope
