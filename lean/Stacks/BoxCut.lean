-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxCoordinates
public import Stacks.BoxMinmax

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Boxes
open Stretch Infimum
variable {d m p : ℕ} {ι : Type} [Fintype ι] {K : Set (Euc p)} {O : ι → Set (Euc p)}

def baseMap (h : m+p=d) (A : Stretch.Map p) : Euc d →L[ℝ] Euc p :=
  (ContinuousLinearMap.snd ℝ _ _).comp (undo h A).toContinuousLinearMap

theorem base_bound (h : m+p=d) (A : Stretch.Map p) :
    ‖baseMap h A‖ ≤ ‖A.symm.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  have h₁ : ‖(coords h z).2‖ ≤ ‖z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [coords_norm h]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (A.symm.toContinuousLinearMap.le_opNorm (coords h z).2).trans
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))

/-- The cutoffs only vary in expanding directions. Thus the localization
error tends to zero with no condition on relative expansion rates. -/
theorem cutting (h : m+p=d) (Q : Squares K O) (hb : ∀ i, Bornology.IsBounded (O i))
    {A : ℕ → Stretch.Map p} (hA : Expands A) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ (V : Set (Euc m × Euc p)) (X : ι → Set (Euc m)),
      (∀ z ∈ V, z.2 ∈ K) → (∀ i, ∀ z ∈ V, z.2 ∈ O i → z.1 ∈ X i) →
      Nonempty (Cut (region h (A j) V) (fun i => rect h (X i) (A j '' O i)) δ) := by
  obtain ⟨C,hC,hv⟩ := Q.seminorm hb
  have hlim : Tendsto (fun j => ‖baseMap h (A j)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA
      (fun _ => norm_nonneg _) (fun j => base_bound h _)
  have ht := (((hlim.const_mul C).pow 2).const_mul (Fintype.card ι : ℝ))
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0)] at ht
  filter_upwards [ht.eventually_lt_const hδ] with j hj
  intro V X hK hX
  refine ⟨⟨fun i => Q.ψ i ∘ baseMap h (A j),
    fun i => (Q.smooth i).comp (baseMap h (A j)).contDiff,
    ?_,fun _ hz => Q.unity _ (hK _ hz),fun z => (Q.gradient _ hv z).trans hj.le⟩⟩
  intro i z hz
  have hy : baseMap h (A j) z ∈ O i :=
    Q.support i (tsupport_comp_subset_preimage _ (baseMap h (A j)).continuous hz.2)
  rw [← region_prod]
  exact ⟨hX i _ hz.1 hy,hy⟩

/-- Add finitely many disjoint inner trial spaces, including empty ones. -/
theorem sum_trials {D : Set (Euc d)} {V : ι → Set (Euc d)}
    (hd : 1 ≤ d) (ho : ∀ i, IsOpen (V i)) (hD : IsBoundedPosOpen D)
    (hs : ∀ i, V i ⊆ D) (hj : Pairwise fun i j => Disjoint (V i) (V j)) (E : ℝ) :
    ∑ i, dirichletCount (V i) E ≤ dirichletCount D E := by
  classical
  refine count_of_trials hd hD.isFiniteVolOpen fun t ht => ?_
  have sub (s : Finset ι) : (⋃ i ∈ s, V i) ⊆ D := iUnion₂_subset fun i _ => hs i
  have H (s : Finset ι) : Trial (⋃ i ∈ s, V i) t (∑ i ∈ s, dirichletCount (V i) E) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact trial_zero _ _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.set_biUnion_insert]
      have hdj : Disjoint (V i) (⋃ j ∈ s, V j) := by
        refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun h => ?_
        exact hj (show i ≠ j by rintro rfl; contradiction)
      exact trial_add hdj subset_union_left subset_union_right
        (trial_of_count hd (ho i) (hD.2.1.subset (hs i)) ht) ih
  obtain ⟨W,hw,hle,hc,he⟩ := H Finset.univ
  exact ⟨W,hw,fun _ hu => ⟨(hle hu).1,(hle hu).2.1,(hle hu).2.2.trans (sub _)⟩,hc,he⟩

end Stacks.Boxes
