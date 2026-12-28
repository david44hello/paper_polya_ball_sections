-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.AbelProfile
public import Stacks.AbelStretch
public import Stacks.SlabsCoordinates

@[expose] public section

noncomputable section
namespace Stacks.Abel

open MeasureTheory Filter Set Topology
open scoped ENNReal

open Drum Stretch

variable {m : ℕ} {C : Slabs.Chart m} {V : Stretch.Domain (m+1)}
  {K : Stretch.Domain m} {r w : ℝ → ℝ}

/-- A fixed identification of a one-coordinate Euclidean space with the real line. -/
def ordinate : Euc 1 ≃ₗᵢ[ℝ] ℝ := (Classical.choice real_axis).symm

def chartMap (C : Slabs.Chart m) : (Euc m × Euc 1) ≃L[ℝ] Euc (m+1) :=
  ((ContinuousLinearEquiv.refl ℝ _).prodCongr ordinate.toContinuousLinearEquiv).trans
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.trans C.toContinuousLinearEquiv)

/-- Convert an arbitrary orthogonal splitting with a real height to a frame. -/
def frame (hm : 0 < m) (C : Slabs.Chart m) : Frame (m+1) where
  m := m
  p := 1
  hm := hm
  hp := one_pos
  dim := rfl
  B := fun _ => 1
  sorted := monotone_const
  first := rfl
  chart := chartMap C
  metric x y := by
    change ‖Slabs.join C (x,ordinate y)‖^2 = _
    rw [Slabs.join_norm_sq, EuclideanSpace.norm_sq_eq x,
      ← ordinate.norm_map y, Real.norm_eq_abs, sq_abs]
    simp [Real.norm_eq_abs]

theorem frame_orthogonal (hm : 0 < m) (C : Slabs.Chart m) : Orthogonal (frame hm C) :=
  fun _ => rfl

def slice (C : Slabs.Chart m) (V : Stretch.Domain (m+1)) (y : ℝ) : Stretch.Domain m :=
  {x | Slabs.join C (x,y) ∈ V}

def heightMeasure (C : Slabs.Chart m) (V : Stretch.Domain (m+1)) :=
  volume.restrict {y | (slice C V y).Nonempty}

theorem heightMeasure_map (hm : 0 < m) (C : Slabs.Chart m) (V : Stretch.Domain (m+1)) :
    (heights (frame hm C) V).map ordinate = heightMeasure C V := by
  have he := ordinate.toMeasurableEquiv.restrict_map volume {y | (slice C V y).Nonempty}
  change (volume.map ordinate).restrict _ = _ at he
  rw [ordinate.measurePreserving.map_eq] at he
  exact he.symm

theorem heightMeasure_finite (hm : 0 < m) (C : Slabs.Chart m) (hV : IsBoundedPosOpen V) :
    IsFiniteMeasure (heightMeasure C V) := by
  rw [← heightMeasure_map hm]
  let μ : Measure (Euc 1) := heights (frame hm C) V
  have : IsFiniteMeasure μ := heights_finite (frame hm C) hV
  exact inferInstanceAs (IsFiniteMeasure (μ.map ordinate))

theorem sections_of_chart (hm : 0 < m) (hK : IsBoundedPosOpen K)
    (hr : Law (heightMeasure C V) r w)
    (hs : ∀ᵐ y ∂heightMeasure C V, ∃ q, slice C V y = translateSet (dilateSet (r y) K) q) :
    Sections (frame hm C) V K (r ∘ ordinate) w := by
  rw [← heightMeasure_map hm] at hr hs
  have he : AEMeasurable ordinate (heights (frame hm C) V) :=
    ordinate.continuous.measurable.aemeasurable
  refine ⟨rfl, hK, ⟨hr.meas.comp_aemeasurable he, ae_of_ae_map he hr.range,
    hr.density, ?_⟩, ?_⟩
  · exact (AEMeasurable.map_map_of_aemeasurable (hr.meas.pow_const 2) he).symm.trans hr.map
  · exact ae_of_ae_map he hs

/-- Apply the identity to the transverse coordinates and multiply the
real height by L, in the original fixed chart. -/
def axial (C : Slabs.Chart m) (L : ℝ) (z : Euc (m+1)) :=
  Slabs.join C (Slabs.base C z, L * Slabs.height C z)

theorem stretch_frame (hm : 0 < m) (C : Slabs.Chart m) (L : ℝ) :
    stretch (frame hm C) L = axial C L := by
  funext z
  obtain ⟨⟨x,y⟩, rfl⟩ := (frame hm C).chart.surjective z
  rw [stretch_chart]
  change Euc m at x
  change Euc 1 at y
  change Slabs.join C (x, ordinate (L • y)) = axial C L (Slabs.join C (x,ordinate y))
  rw [axial, Slabs.base_join, Slabs.height_join, map_smul, smul_eq_mul]

/-- The spectral comparison in real coordinates. Empty sections contribute
zero by the definition of the Riesz mean. No bracketing, patch or smoothness
input is required for this strict inequality. -/
theorem strict_real (hm : 0 < m) (hV : IsBoundedPosOpen V) (hK : IsBoundedPosOpen K)
    (hr : Law (heightMeasure C V) r w)
    (hs : ∀ᵐ y ∂heightMeasure C V, ∃ q, slice C V y = translateSet (dilateSet (r y) K) q)
    {k : ℝ} (hk : 0 < k) :
    Integrable (fun y => rieszMean (1/2) (slice C V y) (k^2)) ∧
    c 1 * (∫ y, rieszMean (1/2) (slice C V y) (k^2)) < c (m+1) * vol V * k^(m+1) := by
  have h := sections_of_chart hm hK hr hs
  obtain ⟨_, hm'⟩ := h.model hV k
  have hi := (hm' k ⟨hk, le_rfl⟩).1
  have he := h.strict hV hk
  rw [(frame_orthogonal hm C).size hV] at he
  let f := fun y => rieszMean (1/2) (slice C V y) (k^2)
  have hf : (frame hm C).density V k = (fun y => c 1 * f y) ∘ ordinate := by
    funext y
    change c 1 * rieszMean (((1 : ℕ) : ℝ)/2) (slice C V (ordinate y)) (k^2) = _
    rw [Nat.cast_one]
    rfl
  have hemb := ordinate.toMeasurableEquiv.measurableEmbedding
  have hi' : Integrable (fun y => c 1 * f y) :=
    (ordinate.measurePreserving.integrable_comp_emb hemb).mp (hf ▸ hi)
  constructor
  · simpa only [← mul_assoc, inv_mul_cancel₀ (c_pos 1).ne', one_mul] using
      hi'.const_mul (c 1)⁻¹
  · have eq : (frame hm C).model V k = c 1 * ∫ y, f y := by
      rw [Frame.model, hf]
      exact (ordinate.measurePreserving.integral_comp hemb (fun y => c 1 * f y)).trans
        (integral_const_mul _ _)
    rw [eq] at he
    exact he

end Stacks.Abel
end
