-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.GeneralTable

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Billiard Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Micro
variable {d : ℕ} {D E : Set (Euc d)} {x y v w : Euc d} {t a b r : ℝ}

private theorem fixed {f : ℝ → ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, HasDerivAt f 0 s)
    {s : ℝ} (hs : s ∈ Icc 0 t) : f s = f 0 := by
  have hu := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (h u hu).differentiableAt)
    (C := 0) (fun u hu => by rw [← norm_deriv_eq_norm_fderiv,(h u hu).deriv,norm_zero])
    (left_mem_Icc.mpr ht) hs
  rw [zero_mul] at hu
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hu (norm_nonneg _)))

theorem track_axis {X V : ℝ → Euc d} (h : Track E X V)
    (hw : ∀ z, z ∉ D → ∀ s : ℝ, z + s • w ∉ D)
    (he : ∀ z : Euc d, ‖z‖ ≤ r → (z ∈ E ↔ z ∈ D))
    (ht : 0 ≤ t) (hx : ∀ s ∈ Icc 0 t, ‖X s‖ < r) :
    ⟪X t,w⟫ = ⟪X 0,w⟫ + t * ⟪V 0,w⟫ := by
  have hn (s : ℝ) (hs : s ∈ Icc 0 t) (n) (h' : Conormal E (X s) n) : ⟪n,w⟫ = 0 := by
    refine Conormal.orthogonal (D := D) (x := X s) ?_ hw
    obtain ⟨f,h₀,hd,hn,hf⟩ := h'
    refine ⟨f,h₀,hd,hn,?_⟩
    filter_upwards [hf,continuous_norm.continuousAt.eventually (gt_mem_nhds (hx s hs))]
      with z hz hu
    exact (he z hu.le).symm.trans hz
  have hp s hs := h.axial_deriv s (hn s hs)
  have hv (s) (hs : s ∈ Icc 0 t) : ⟪V s,w⟫ = ⟪V 0,w⟫ := fixed ht
    (fun s hs => (hp s hs).1) hs
  have hd (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun u : ℝ => ⟪X u,w⟫ - u*⟪V 0,w⟫) 0 s := by
    simpa only [hv s hs,one_mul,sub_self] using
      (hp s hs).2.fun_sub ((hasDerivAt_id' s).mul_const ⟪V 0,w⟫)
  simpa [sub_eq_iff_eq_add] using fixed ht hd (right_mem_Icc.mpr ht)

def drift (w : Euc d) (a : ℝ) : Connections d :=
  {p | a * |⟪p.2.2.val,w⟫| ≤ |⟪p.2.1,w⟫ - ⟪p.1,w⟫|}

theorem drift_closed (w : Euc d) (a : ℝ) : IsClosed (drift w a) :=
  isClosed_le (by fun_prop) (by fun_prop)

theorem drift_clear (hn : w ≠ 0) (ha : 0 < a) (x : Euc d) :
    ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere, (x,x,ω) ∉ drift w a := by
  let L := (innerSL ℝ w).toLinearMap
  have hl : L ≠ 0 := fun h => hn (inner_self_eq_zero.mp (DFunLike.congr_fun h w))
  have he : ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere, ω.val ∉ L.ker := by
    rw [ae_iff]
    simpa only [not_not] using directions_null L.ker (fun h => hl (LinearMap.ker_eq_top.mp h))
  filter_upwards [he] with ω hω h
  change a*|⟪ω.val,w⟫| ≤ |⟪x,w⟫ - ⟪x,w⟫| at h
  have hu : ⟪w,ω.val⟫ ≠ 0 := hω
  rw [real_inner_comm w ω.val,sub_self,abs_zero] at h
  exact (mul_pos ha (abs_pos.mpr hu)).not_ge h

end Stacks.Micro
