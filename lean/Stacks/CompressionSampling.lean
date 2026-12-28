-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Proofs.Axial
public import Stacks.Ball
public import Stacks.Ellipsoid
public import Stacks.CompressionTrace

@[expose] public noncomputable section
open Drum Drum.Axial Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Stacks.Compression

variable {n d m : ℕ}

/-- Representatives can be required to satisfy any almost everywhere
condition. On the exceptional set put a value exceeding the entire
integral divided by the mesh width. -/
theorem sample_good {f : ℝ → ℝ} {P : ℝ → Prop} (hf : Integrable f)
    (hp : ∀ᵐ t, P t) (hn : ∀ t, P t → 0 ≤ f t)
    (a : ℝ) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ∃ t : Fin m → ℝ, (∀ i : Fin m, t i ∈ Ioc (tick a h i) (tick a h (i.val+1))) ∧
      (∀ i, P (t i)) ∧ (∑ i, h * f (t i)) ≤ ∫ s, f s := by
  classical
  let c := (∫ s, f s) / h + 1
  let g := fun t => if P t then f t else c
  have he : g =ᵐ[volume] f := hp.mono fun t ht => ite_eq_left ht
  have hi := integral_congr_ae he
  have hc : 0 ≤ c := add_nonneg (div_nonneg (integral_nonneg_of_ae
    (hp.mono hn)) hh.le) zero_le_one
  have hnn (t) : 0 ≤ g t := by
    unfold g
    split
    · exact hn t ‹_›
    · exact hc
  obtain ⟨t,ht,hb⟩ := sample_all (hf.congr he.symm) hnn a hh m
  rw [hi] at hb
  have hg (i) : P (t i) := by
    by_contra hbad
    have hle : h * g (t i) ≤ ∫ s, f s :=
      le_trans (Finset.single_le_sum (f := fun j => h * g (t j))
        (fun j _ => mul_nonneg hh.le (hnn _)) (Finset.mem_univ i)) hb
    rw [show g (t i) = c from ite_eq_right hbad, show h * c = (∫ s, f s) + h by
      unfold c; rw [mul_add,mul_div_cancel₀ _ hh.ne',mul_one]] at hle
    linarith
  refine ⟨t,ht,hg,?_⟩
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
    congrArg (h * ·) (show g (t i) = f (t i) from ite_eq_left (hg i)).symm)) hb

variable {U : Set (Euc d)} {S B : Set (Plane d)} {k : ℕ}

/-- The slice volume identity holds without boundedness of the open set. -/
theorem section_volume (R : Direction d) (ho : IsOpen U) (hv : volume U < ⊤) :
    Integrable (fun t => vol (sectionAt R U t)) ∧ (∫ t, vol (sectionAt R U t)) = vol U := by
  let f := U.indicator (fun _ => (1:ℝ))
  have hi : Integrable f := (integrableOn_const hv.ne).integrable_indicator ho.measurableSet
  have hp := ((coords_mp R).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (fun t => vol (sectionAt R U t)) = (fun t => ∫ z, (f ∘ coords R) (t,z)) := by
    funext t
    have h : (fun z => (f ∘ coords R) (t,z)) = (sectionAt R U t).indicator (fun _ => (1:ℝ)) := by
      funext z; by_cases h : coords R (t,z) ∈ U <;> simp [f,h,sectionAt]
    rw [h, integral_indicator (open_section R ho t).measurableSet,setIntegral_const]
    simp [Measure.real,vol]
  rw [he]
  refine ⟨hp.integral_prod_left,?_⟩
  rw [← integral_prod _ hp]
  change (∫ x, f (coords R x) ∂volume.prod volume) = _
  rw [(coords_mp R).integral_comp (coords R).toHomeomorph.measurableEmbedding,show
    (∫ x, f x) = ∫ x in U, (1:ℝ) from integral_indicator ho.measurableSet,setIntegral_const]
  simp [Measure.real,vol]

theorem Price.nonneg {p : ℝ} (h : Price d S k p) (ho : IsOpen S) : 0 ≤ p := by
  have hf : Orthonormal ℝ (fun i : Fin 0 => (0 : RealSpace (d-1))) := by
    rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i
  simpa using h ho 0 (Nat.zero_le _) _ hf (by intro i; exact Fin.elim0 i)

theorem bounded (h : Ellipsoid.EmptyOrBall S) : Bornology.IsBounded S := by
  rcases h with h|⟨c,r,_,h⟩
  · rw [h]; exact Bornology.isBounded_empty
  · rw [h]; exact Metric.isBounded_ball

def price (R : Direction d) (U : Set (Euc d)) (I : Set ℝ) (δ t : ℝ) :=
  π * weylConst 0 d * vol (sectionAt R U t) - I.indicator (fun _ => δ) t

theorem price_bound (hd : 2 ≤ d) (R : Direction d) {I : Set ℝ}
    (hin : ∀ t ∈ I, B ⊆ sectionAt R U t)
    {δ : ℝ} (hδ : Reserved B k δ)
    (t : ℝ) (ht : Ellipsoid.EmptyOrBall (sectionAt R U t)) :
    Price d (sectionAt R U t) k (price R U I δ t) := by
  by_cases h : t ∈ I
  · rw [price,indicator_of_mem h]
    exact cheaper hd R (bounded ht) hδ (hin t h)
  · rw [price,indicator_of_notMem h,sub_zero]
    exact fun ho _ _ _ hf hs => trace_le hd R ho (bounded ht) hf hs

theorem price_int (R : Direction d) (ho : IsOpen U) (hv : volume U < ⊤)
    {I : Set ℝ} (hi : MeasurableSet I) (hf : volume I < ⊤) (δ : ℝ) :
    Integrable (price R U I δ) ∧
      (∫ t, price R U I δ t) = π * weylConst 0 d * vol U - (volume I).toReal * δ := by
  obtain ⟨ht,he⟩ := section_volume R ho hv
  have hb : Integrable (I.indicator (fun _ => δ)) :=
    (integrableOn_const hf.ne).integrable_indicator hi
  refine ⟨(ht.const_mul _).sub hb,?_⟩
  unfold price
  rw [integral_sub (ht.const_mul _) hb, integral_const_mul,he,integral_indicator hi,
    setIntegral_const,Measure.real,smul_eq_mul]

end Stacks.Compression
