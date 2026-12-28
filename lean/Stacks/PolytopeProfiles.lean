-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.PolytopeSpectral

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped Pointwise RealInnerProductSpace

namespace Stacks.Polytope

/-! ### Strict inequalities for the bounded-frequency limits

We integrate the transverse count against radial Lebesgue measure in the
long directions. Replacing the count by its phase volume gives the denominator
of the profile ratio. The common angular factor cancels. In dimension three
the transverse dimension is either one or two, so the same counting argument
works in both cases.
-/

variable {m p M : ℕ}

/-- The two section estimates are the interval bound proved below in the
interval module and the planar convex counting bound of Tang and Wang. -/
def SectionBound (m : ℕ) : Prop :=
  ∀ U : Set (Euc m), U.Nonempty → IsOpen U → Bornology.IsBounded U → Convex ℝ U →
    ∀ E : ℝ, 0 < E → (dirichletCount U E : ℝ) ≤ c m * vol U * Real.sqrt E ^ m

/-- Strict comparison on a set of positive measure, allowing equality elsewhere. -/
theorem strict_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {s t : Set X} {f g : X → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hs : MeasurableSet s) (hle : ∀ x ∈ s, f x ≤ g x)
    (ht : t ⊆ s) (hp : 0 < μ t) (hlt : ∀ x ∈ t, f x < g x) :
    ∫ x in s, f x ∂μ < ∫ x in s, g x ∂μ := by
  have hn : 0 ≤ᵐ[μ.restrict s] fun x => g x - f x :=
    (ae_restrict_mem hs).mono fun x hx => sub_nonneg.mpr (hle x hx)
  rw [← sub_pos, ← integral_sub hg hf]
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn (hg.sub hf)).mpr
  exact hp.trans_le (measure_mono fun x hx => ⟨(sub_pos.mpr (hlt x hx)).ne',ht hx⟩)

def radialCount (p : ℕ) (U : Set (Euc m)) (k u : ℝ) :=
  u^(p-1) * (dirichletCount U (k^2-u^2) : ℝ)

def radialPhase (p : ℕ) (U : Set (Euc m)) (k u : ℝ) :=
  u^(p-1) * (c m * vol U * Real.sqrt (k^2-u^2) ^ m)

/-- The strict margin comes from an interval just below the top axial
frequency, where the transverse phase volume lies strictly between zero and
one. Integrality then forces the transverse count to vanish. -/
theorem section_strict (hm : 0 < m) (hb : SectionBound m) {U : Set (Euc m)}
    (hne : U.Nonempty) (ho : IsOpen U) (hbd : Bornology.IsBounded U) (hc : Convex ℝ U)
    {k : ℝ} (hk : 0 < k) (hi : IntegrableOn (radialCount p U k) (Ioo 0 k)) :
    ∫ u in Ioo 0 k, radialCount p U k u < ∫ u in Ioo 0 k, radialPhase p U k u := by
  have hv : 0 < vol U := ENNReal.toReal_pos (ho.measure_pos volume hne).ne'
    hbd.measure_lt_top.ne
  let phase := fun u : ℝ => c m * vol U * Real.sqrt (k^2-u^2) ^ m
  have hcont : Continuous phase := by unfold phase; fun_prop
  have hi' : IntegrableOn (radialPhase p U k) (Ioo 0 k) :=
    ((show Continuous (radialPhase p U k) by unfold radialPhase; fun_prop).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hzero : phase k = 0 := by simp [phase, zero_pow hm.ne']
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hcont.continuousAt.preimage_mem_nhds (gt_mem_nhds (show phase k < 1 by linarith)))
  have ha : max a 0 < k := max_lt hab.1 hk
  have ht : Ioo (max a 0) k ⊆ Ioo 0 k := Ioo_subset_Ioo (le_max_right _ _) le_rfl
  have he (u : ℝ) (hu : u ∈ Ioo 0 k) : 0 < k^2-u^2 := by
    nlinarith [hu.1,hu.2]
  have bound (u : ℝ) (hu : u ∈ Ioo 0 k) :
      (dirichletCount U (k^2-u^2) : ℝ) ≤ phase u := hb U hne ho hbd hc _ (he u hu)
  refine strict_integral hi hi' measurableSet_Ioo
    (fun u hu => mul_le_mul_of_nonneg_left (bound u hu) (pow_pos hu.1 _).le)
    ht (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr ha)) ?_
  intro u hu
  have hu' := ht hu
  have hlt : phase u < 1 := hsub
    (show u ∈ Ioo a b from ⟨(le_max_left _ _).trans_lt hu.1,hu.2.trans hab.2⟩)
  have hl : dirichletCount U (k^2-u^2) < 1 := by exact_mod_cast (bound u hu').trans_lt hlt
  have hz : dirichletCount U (k^2-u^2) = 0 := by omega
  unfold radialCount radialPhase
  rw [hz,Nat.cast_zero]
  exact mul_lt_mul_of_pos_left (mul_pos (mul_pos (c_pos m) hv)
    (pow_pos (Real.sqrt_pos.mpr (he u hu')) _)) (pow_pos hu'.1 _)

/-- Limit table in transverse and axial coordinates. -/
structure Table (m p : ℕ) where
  V : Set (Euc m × Euc p)
  nonempty : V.Nonempty
  convex : Convex ℝ V
  isOpen : IsOpen V
  bounded : Bornology.IsBounded V

namespace Table

variable (T : Table m p)

def base := Prod.snd '' T.V

def fiber (y : Euc p) : Set (Euc m) := {x | (x,y) ∈ T.V}

theorem base_open : IsOpen T.base := isOpenMap_snd _ T.isOpen

theorem fiber_nonempty {y : Euc p} (hy : y ∈ T.base) : (T.fiber y).Nonempty := by
  obtain ⟨⟨x,z⟩,hx,rfl⟩ := hy
  exact ⟨x,hx⟩

theorem fiber_open (y : Euc p) : IsOpen (T.fiber y) :=
  T.isOpen.preimage (continuous_id.prodMk continuous_const)

theorem fiber_convex (y : Euc p) : Convex ℝ (T.fiber y) := by
  intro x hx z hz a b ha hb hab
  have h := T.convex (show (x,y) ∈ T.V from hx) (show (z,y) ∈ T.V from hz) ha hb hab
  change (a • x + b • z, a • y + b • y) ∈ T.V at h
  rw [← add_smul, hab, one_smul] at h
  exact h

theorem fiber_bounded (y : Euc p) : Bornology.IsBounded (T.fiber y) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Euc m × Euc p)).mp T.bounded
  refine (Metric.isBounded_iff_subset_ball 0).mpr ⟨R,fun x hx => ?_⟩
  have h := hR (show (x,y) ∈ T.V from hx)
  rw [Metric.mem_ball, Prod.dist_eq] at h
  exact Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) h)

/-- On the interior projection, taking a section commutes with closure.
This is the interpolation step for the outer bracket. -/
theorem fiber_closure {y : Euc p} (hy : y ∈ T.base) :
    closure (T.fiber y) = {x | (x,y) ∈ closure T.V} := by
  have hcont : Continuous (fun x : Euc m => (x,y)) :=
    continuous_id.prodMk continuous_const
  refine Set.Subset.antisymm (hcont.closure_preimage_subset _) ?_
  obtain ⟨z,hz⟩ := T.fiber_nonempty hy
  intro x hx
  have hi : (z,y) ∈ interior T.V := T.isOpen.interior_eq.symm ▸
    (show (z,y) ∈ T.V from hz)
  have hseg : openSegment ℝ z x ⊆ T.fiber y := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    have hh := T.convex.openSegment_interior_closure_subset_interior hi
      (show (x,y) ∈ closure T.V from hx) (show a • (z,y) + b • (x,y) ∈ openSegment ℝ
        (z,y) (x,y) from ⟨a,b,ha,hb,hab,rfl⟩)
    change (a • z + b • x, a • y + b • y) ∈ interior T.V at hh
    rw [← add_smul,hab,one_smul] at hh
    rw [T.isOpen.interior_eq] at hh
    exact hh
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ z x))

def sliceCount (k : ℝ) (y : Euc p) :=
  ∫ u in Ioo 0 k, radialCount p (T.fiber y) k u

def slicePhase (k : ℝ) (y : Euc p) :=
  ∫ u in Ioo 0 k, radialPhase p (T.fiber y) k u

def profile (k : ℝ) := c 3 * (∫ y in T.base, T.sliceCount k y) /
  (∫ y in T.base, T.slicePhase k y)

/-- Integrability facts used in the section bracket. -/
structure Regular (k : ℝ) : Prop where
  radial : ∀ y ∈ T.base, IntegrableOn (radialCount p (T.fiber y) k) (Ioo 0 k)
  counts : IntegrableOn (T.sliceCount k) T.base
  phases : IntegrableOn (T.slicePhase k) T.base

theorem profile_strict {k : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hb : SectionBound m) (h : T.Regular k) : T.profile k < c 3 := by
  have hlt (y) (hy : y ∈ T.base) : T.sliceCount k y < T.slicePhase k y :=
    section_strict hm hb (T.fiber_nonempty hy) (T.fiber_open y) (T.fiber_bounded y)
      (T.fiber_convex y) hk (h.radial y hy)
  have hcomp := strict_integral h.counts h.phases T.base_open.measurableSet
    (fun y hy => (hlt y hy).le) (Set.Subset.refl T.base)
    (T.base_open.measure_pos volume (T.nonempty.image Prod.snd)) hlt
  have hn : 0 ≤ ∫ y in T.base, T.sliceCount k y := by
    apply integral_nonneg
    intro y
    exact setIntegral_nonneg measurableSet_Ioo fun u hu => mul_nonneg
      (pow_pos hu.1 _).le (Nat.cast_nonneg _)
  exact (div_lt_iff₀ (hn.trans_lt hcomp)).mpr (mul_lt_mul_of_pos_left hcomp (c_pos 3))

end Table

end Stacks.Polytope
end
