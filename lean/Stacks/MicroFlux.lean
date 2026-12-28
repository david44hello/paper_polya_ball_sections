-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroDetect

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r : ℝ}

/-- A covector consists of time, position, spatial momentum and temporal momentum. -/
abbrev Phase (d : ℕ) := Point d × ℝ
abbrev Impact (d : ℕ) := Phase d × Euc d

def hamilton (f : Phase d → ℝ) (z : Phase d) :=
  fderiv ℝ f z ((-2*z.2, (2:ℝ) • z.1.2.2, 0),0)

def inward (E : Set (Euc d)) (b : Impact d) :=
  b.1.1.2.1 ∈ frontier E ∧ ‖b.2‖ = 1 ∧ Conormal E b.1.1.2.1 (-b.2) ∧
    0 ≤ ⟪b.2,b.1.1.2.2⟫ ∧ ‖b.1.1.2.2‖ = |b.1.2| ∧ b.1.2 ≠ 0

/-- The reflected pair at a wall. At glancing the difference quotient
acts by the normal momentum derivative. -/
def jump (f : Phase d → ℝ) (b : Impact d) :=
  let z := b.1
  let n := b.2
  let p := z.1.2.2
  let s := ⟪n,p⟫
  if s = 0 then fderiv ℝ f z ((0,0,n),0) else
    (f z - f ((z.1.1,z.1.2.1,p-(2*s) • n),z.2))/(2*s)

/-- Source-free transport in the observation region for the Euclidean
limiting metric. The boundary measure is written on the outgoing lift
together with the inward unit normal. -/
structure Flux (E : Set (Euc d)) (r : ℝ) (μ : Measure (Phase d)) (ν : Measure (Impact d)) : Prop where
  finite : IsLocallyFiniteMeasure μ
  wallFinite : IsLocallyFiniteMeasure ν
  characteristic : ∀ z ∈ μ.support, z.1.2.1 ∈ closure E ∧
    ‖z.1.2.2‖ = |z.2| ∧ |z.2| ∈ Icc (1/2 : ℝ) 2
  wall : ∀ b ∈ ν.support, inward E b
  equation : ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ z ∈ tsupport f, ‖z.1.2.1‖ < r) →
    Integrable (hamilton f) μ ∧ Integrable (jump f) ν ∧
      -(∫ z, hamilton f z ∂μ) = ∫ b, jump f b ∂ν

variable {μ : Measure (Phase d)} {ν : Measure (Impact d)}

theorem Flux.closed_image (h : Flux E r μ ν) : IsClosed (Prod.fst '' μ.support) := by
  let I := Icc (-2:ℝ) 2
  let p := fun z : Point d × I => (z.1,z.2.val)
  have hp : Continuous p := by unfold p;fun_prop
  have he : Prod.fst '' μ.support = Prod.fst '' (p ⁻¹' μ.support) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have ht : z.2 ∈ I := abs_le.mp (h.characteristic z hz).2.2.2
      exact ⟨(z.1,⟨z.2,ht⟩),hz,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨p z,hz,rfl⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (μ.isClosed_support.preimage hp)

theorem Flux.image (h : Flux E r μ ν) :
    (μ.map Prod.fst).support = Prod.fst '' μ.support := by
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hx
    by_contra hn
    have he := hx _ (h.closed_image.isOpen_compl.mem_nhds hn)
    rw [Measure.map_apply measurable_fst h.closed_image.isOpen_compl.measurableSet] at he
    refine he.ne' (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [μ.support_mem_ae] with z hz
    exact fun hf => hf (mem_image_of_mem Prod.fst hz)
  rintro ⟨z,hz,rfl⟩ U hU
  obtain ⟨V,hV,hO,hz'⟩ := _root_.mem_nhds_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono hV)
  rw [Measure.map_apply measurable_fst hO.measurableSet]
  exact (Measure.mem_support_iff_forall z).mp hz _ (continuous_fst.continuousAt (hO.mem_nhds hz'))

end Stacks.Micro
