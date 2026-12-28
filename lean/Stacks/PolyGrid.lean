-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyNet
public import Stacks.FacetArea

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Stacks.Polytope
variable {d M : ℕ} {P : Body d M} {k R : ℝ}

/-- Data for one polytope and frequency. The spatial measure is characterized
by the inner layer limit against every continuous test function. -/
structure Sample (P : Body d M) (k R : ℝ) where
  H : Position P k R
  net : Patch.Net (closure P.region) H.radii
  spec : Patch.Spectrum P.region k
  μ : Measure (Euc d)
  finite : IsFiniteMeasure μ
  area : μ.real univ = P.surface
  wall : ∀ᵐ x ∂μ, x ∈ frontier P.region
  layer : ∀ f : Euc d → ℝ, Continuous f →
    Tendsto (fun t : ℝ => (∫ z in P.layer t, f z) / t) (𝓝[>] 0) (𝓝 (∫ z, f z ∂μ))

theorem sample (H : Position P k R) : Nonempty (Sample P k R) := by
  have hd := H.x.hd
  obtain ⟨N⟩ := H.net
  obtain ⟨S⟩ := Patch.spectrum (by omega : 1 ≤ d) (U := P.region)
    ⟨P.isOpen,P.isOpen.measure_pos volume P.nonempty,P.bounded.measure_lt_top⟩ k
  obtain ⟨μ,hf,ha,hw,hl⟩ := facet_area hd P
  exact ⟨⟨H,N,S,μ,hf,ha,hw,hl⟩⟩

namespace Sample
variable (Q : Sample P k R)

def patches : Patches P k Q.net.n where
  g i := Q.H.g (Q.net.c i)
  positive i := Q.H.g_pos _
  ψ := Q.net.ψ
  boundary := Q.μ
  spectral := Q.spec.diagonal
  area := Q.area
  count := by
    rw [Measure.real,Q.spec.diagonal_mass, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
    rfl
  bulkPartition := ⟨fun i => Q.net.integrableOn i _ _ P.bounded.measure_lt_top,
    (ae_restrict_mem P.isOpen.measurableSet).mono fun z hz => Q.net.unity z (subset_closure hz)⟩
  wallPartition := by
    have := Q.finite
    exact ⟨fun i => Q.net.integrable i _,
      Q.wall.mono fun z hz => Q.net.unity z hz.1⟩
  tracePartition := ⟨fun i => Q.net.integrable i _,
    Q.spec.supported.mono fun z hz => Q.net.unity z (subset_closure hz)⟩

def charts (hk : k⁻¹ ≤ P.inradius) : Charts Q.patches where
  center := Q.net.c
  σ := shrinkFactor R
  positive := (factor_bounds Q.H.large).1
  small := by linarith [(factor_bounds Q.H.large).2.1]
  F := Q.H.back
  contraction := Q.H.contraction
  edges := Q.H.edges
  scales _ := rfl
  smooth := Q.net.smooth
  local_support i := by
    rw [mul_assoc]
    exact Q.net.support i
  disjoint := Q.net.disjoint
  box := Q.H.box
  bounded := Q.H.box_bdd
  contains i := Q.H.contained hk (Q.net.mem i)

theorem flat {i : Fin Q.net.n} (hi : k⁻¹ < Q.patches.g i) :
    ∃ l : Fin M, ∀ z ∈ Metric.ball (Q.net.c i) (6 * Q.H.radii (Q.net.c i)),
      z ∈ P.region ↔ ⟪Q.H.walls l,Q.H.origin z⟫ < 1 :=
  Q.H.free_or_flat (Q.net.mem i) hi

theorem uniform (d M : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    ∃ C : ℝ, ∀ (P : Body d M) (k R : ℝ) (Q : Sample P k R)
      (i : Fin Q.net.n) (y : Euc d), ‖y‖ ≤ 5 →
        ‖iteratedFDeriv ℝ n (Q.patches.ψ i ∘ Q.net.point i) y‖ ≤ C := by
  obtain ⟨C,hC⟩ := Patch.Net.uniform (show 0 < d by omega) n
  exact ⟨C,fun _ _ _ Q => hC _ _ Q.net Q.H.slow⟩

def factor (d : ℕ) (R : ℝ) := unitBallVol d * shrinkFactor R ^ d

theorem factor_pos (d : ℕ) (hr : 1 ≤ R) : 0 < factor d R :=
  mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
    Metric.isBounded_ball.measure_lt_top.ne) (pow_pos (factor_bounds hr).1 d)

theorem volume_bounds (d M : ℕ) (hd : 2 ≤ d) (R : ℝ) (hr : 1 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ {P : Body d M} {k : ℝ} (Q : Sample P k R) (hk : k⁻¹ ≤ P.inradius),
      vol (Q.charts hk).box ≤ (Q.charts hk).factor * (A * P.surface * P.inradius) ∧
      ∀ t : ℝ, 0 < t → vol ((Q.charts hk).tube t) ≤
        (Q.charts hk).factor * (A * P.surface / P.inradius * t^2) := by
  obtain ⟨A,hA,h⟩ := Position.bounds d M hd R _ hr (factor_pos d hr)
  exact ⟨A,hA,fun Q _ => h Q.H⟩

end Sample
end Stacks.Polytope
