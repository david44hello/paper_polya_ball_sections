-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeLimit

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
open scoped ContDiff
namespace Stacks.Edges
variable {d : ℕ}

/-- Physical local trace data. The surface term is the actual weighted
wall area in the original length units. -/
structure PatchData (d : ℕ) extends Interior d where
  wall : ℝ

namespace PatchData
variable (P : PatchData d)

def normalized := P.value + Stretch.c (d-1) / 4 * P.wall / P.r^(d-1)

structure Cut where
  inner : Euc d → ℝ
  strip : Euc d → ℝ
  smooth : ContDiff ℝ ∞ inner
  smoothStrip : ContDiff ℝ ∞ strip
  sum : ∀ z, P.η z ^ 2 = inner z ^ 2 + strip z ^ 2

namespace Cut
variable {P} (Z : P.Cut)

theorem inner_bound (z) : Z.inner z ^ 2 ≤ 1 :=
  (le_add_of_nonneg_right (sq_nonneg (Z.strip z))).trans ((Z.sum z).symm.le.trans (P.bound z))

theorem strip_bound (z) : Z.strip z ^ 2 ≤ 1 :=
  (le_add_of_nonneg_left (sq_nonneg (Z.inner z))).trans ((Z.sum z).symm.le.trans (P.bound z))

def inside : Interior d := { P.toInterior with
  η := Z.inner
  cont := Z.smooth.continuous
  bound := Z.inner_bound }

def boundary : PatchData d := { P with
  η := Z.strip
  cont := Z.smoothStrip.continuous
  bound := Z.strip_bound }

def volumeFraction :=
  (∫ z in P.D, Z.strip z^2) / P.r^d

theorem split : P.normalized = Z.inside.value + Z.boundary.normalized := by
  have help {η : Euc d → ℝ} (hc : Continuous η) (hb : ∀ z, η z^2 ≤ 1) :
      IntegrableOn (fun z => η z^2 * (P.S.ρ z - Stretch.c d * P.k^d)) P.D := by
    refine (P.S.integrable.integrableOn.sub (integrableOn_const P.S.domain.2.2.ne)).bdd_mul
      (c := 1) (hc.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb _
  have hh : Short.deficit P.S P.η = Short.deficit P.S Z.inner + Short.deficit P.S Z.strip := by
    rw [Short.deficit_eq _ P.cont P.bound,Short.deficit_eq _ Z.smooth.continuous Z.inner_bound,
      Short.deficit_eq _ Z.smoothStrip.continuous Z.strip_bound,
      ← integral_add (help Z.smooth.continuous Z.inner_bound)
        (help Z.smoothStrip.continuous Z.strip_bound)]
    exact integral_congr_ae (.of_forall fun z => by simp only [Z.sum,add_mul])
  unfold normalized Interior.value
  rw [hh,add_div,add_assoc]
  rfl

end Cut

/-- Desired data upstream of the two scalar Tauberian comparisons.
The constants controlling the first strip term stay fixed as the width
shrinks. The lower-order constant is allowed to depend on that width. -/
def Separated (X : ℕ → PatchData d) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ (Z : ∀ j, (X j).Cut) (L : ℝ),
    (∀ᶠ j in atTop, (Z j).volumeFraction ≤ δ ∧
      |(Z j).boundary.normalized| ≤ C * (Z j).volumeFraction + L / (X j).q) ∧
    Interior.TwoTimes (fun j => (Z j).inside)

theorem limit {X : ℕ → PatchData d} (hq : Tendsto (fun j => (X j).q) atTop atTop)
    (h : Separated X) : Tendsto (fun j => (X j).normalized) atTop (𝓝 0) := by
  obtain ⟨C,hc,H⟩ := h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := (ε/3)/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨Z,L,hz,hi⟩ := H _ hd
  have hl : Tendsto (fun j => L/(X j).q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq
  have ht := Interior.two_times (X := fun j => (Z j).inside) hq hi
  filter_upwards [hz,hl.eventually (gt_mem_nhds (by positivity : 0 < ε/3)),
    Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with j hj h₁ h₂
  rw [Real.dist_eq,sub_zero] at h₂ ⊢
  rw [(Z j).split]
  have hh : δ * (C+1) = ε/3 := div_mul_cancel₀ _ (by positivity : (C+1) ≠ 0)
  apply (abs_add_le _ _).trans_lt
  linarith only [h₁,h₂,hj.2,mul_le_mul_of_nonneg_left hj.1 hc,hh,hd]

end PatchData
end Stacks.Edges
