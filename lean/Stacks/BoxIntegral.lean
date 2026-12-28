-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxPartition

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ENNReal
namespace Stacks.Boxes
open Stretch

variable {d m p : ℕ} {K : Set (Euc p)} {f e : Euc p → ℝ} {a b : ℝ}

namespace Run
variable (R : Run d m p)

structure Band (R : Run d m p) (f e : Euc p → ℝ) where
  O : Set (Euc p)
  X : Set (Euc m)
  Y : Set (Euc m)
  ho : IsOpen O
  hb : Bornology.IsBounded O
  xo : IsOpen X
  xb : Bornology.IsBounded X
  yo : IsOpen Y
  yb : Bornology.IsBounded Y
  lower : ∀ᶠ j in atTop, X ×ˢ O ⊆ R.V j
  upper : ∀ᶠ j in atTop, ∀ z ∈ R.V j, z.2 ∈ O → z.1 ∈ Y
  lo : ∀ z ∈ O, f z - e z ≤ sectionSum p X R.h
  hi : ∀ z ∈ O, sectionSum p Y R.h ≤ f z + e z

variable {R}

theorem finite_bounds (hk : IsCompact K) (hk' : ∀ᶠ j in atTop, ∀ z ∈ R.V j, z.2 ∈ K)
    (hf : Integrable f) (he : IntegrableOn e K)
    {n : ℕ} (P : Fin n → Band R f e) (hc : K ⊆ ⋃ i, (P i).O)
    (ha : a < ∫ z in K, f z - e z) (hb : (∫ z in K, f z + e z) < b) :
    ∀ᶠ j in atTop, a < R.seq j ∧ R.seq j < b := by
  obtain ⟨S,hS,hsub,hdj,hu⟩ := assign hk (fun i => (P i).ho) hc
  have hK (i) : S i ⊆ K := (subset_iUnion S i).trans_eq hu
  have hfin (i) : volume (S i) < ⊤ := (hk.isBounded.subset (hK i)).measure_lt_top
  have h₁ (i) : IntegrableOn (fun z => f z - e z) (S i) :=
    hf.integrableOn.sub (he.mono_set (hK i))
  have h₂ (i) : IntegrableOn (fun z => f z + e z) (S i) :=
    hf.integrableOn.add (he.mono_set (hK i))
  rw [← hu,integral_iUnion_fintype hS hdj h₁] at ha
  rw [← hu,integral_iUnion_fintype hS hdj h₂] at hb
  have hlo : a < ∑ i, sectionSum p (P i).X R.h * vol (S i) := by
    refine ha.trans_le (Finset.sum_le_sum fun i _ => ?_)
    have h := setIntegral_mono_on (h₁ i) (integrableOn_const (hfin i).ne) (hS i)
      (fun z hz => (P i).lo z (hsub i hz))
    rw [setIntegral_const,smul_eq_mul,mul_comm] at h
    exact h
  have hhi : ∑ i, sectionSum p (P i).Y R.h * vol (S i) < b := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hb
    have h := setIntegral_mono_on (integrableOn_const (hfin i).ne) (h₂ i) (hS i)
      (fun z hz => (P i).hi z (hsub i hz))
    rw [setIntegral_const,smul_eq_mul,mul_comm] at h
    exact h
  obtain ⟨W,hw,hs,hj,hl⟩ := approximate_inside (fun i => (P i).ho)
    (fun i => (P i).hb) hS hsub hdj (fun i => Infimum.sections_nonneg _ _ _) hlo
  obtain ⟨T,ht,hs',hST,hr⟩ := approximate_outside (fun i => (P i).ho)
    (fun i => (P i).hb) hsub (fun i => Infimum.sections_nonneg _ _ _) hhi
  have hX : Pieces (fun i => (P i).X) W :=
    ⟨fun i => (P i).xo,fun i => (P i).xb,hw,fun i => (P i).hb.subset (hs i)⟩
  have hY : Pieces (fun i => (P i).Y) T :=
    ⟨fun i => (P i).yo,fun i => (P i).yb,ht,fun i => (P i).hb.subset (hs' i)⟩
  refine (R.lower hX hj ?_ hl).and (R.upper hY hk.isClosed
    (hu.symm.subset.trans (iUnion_mono hST)) hk' ?_ hr)
  · filter_upwards [eventually_all.mpr (fun i => (P i).lower)] with j hj
    exact fun i => (Set.prod_mono Subset.rfl (hs i)).trans (hj i)
  filter_upwards [eventually_all.mpr (fun i => (P i).upper)] with j hj
  exact fun i z hz hy => hj i z hz (hs' i hy)

theorem bounds (hk : IsCompact K) (hk' : ∀ᶠ j in atTop, ∀ z ∈ R.V j, z.2 ∈ K)
    (hf : Integrable f) (he : IntegrableOn e K)
    (hl : ∀ y ∈ K, ∃ P : Band R f e, y ∈ P.O)
    (ha : a < ∫ z in K, f z - e z) (hb : (∫ z in K, f z + e z) < b) :
    ∀ᶠ j in atTop, a < R.seq j ∧ R.seq j < b := by
  classical
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun P : Band R f e => P.O)
    (fun P => P.ho) (fun y hy => mem_iUnion.mpr (hl y hy))
  let F := (Fintype.equivFin s).symm
  refine finite_bounds hk hk' hf he (fun i => (F i).val) ?_ ha hb
  intro z hz
  obtain ⟨P,hp,hm⟩ := mem_iUnion₂.mp (hs hz)
  exact mem_iUnion.mpr ⟨F.symm ⟨P,hp⟩,by simpa using hm⟩

end Run
end Stacks.Boxes
