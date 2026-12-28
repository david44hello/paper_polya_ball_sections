-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxRegular

@[expose] public noncomputable section
open Drum Set Filter Topology
open scoped ContDiff

namespace Stacks.Boxes
open Stretch

variable {d : ℕ} {x : ℕ → Test d} {U : Stretch.Domain d}

section Linear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : ℕ → E ≃L[ℝ] F} {T : E ≃L[ℝ] F}

omit [FiniteDimensional ℝ F] in
theorem operator_limit (ha : ∀ z, Tendsto (fun j => A j z) atTop (𝓝 (T z))) :
    Tendsto (fun j => (A j).toContinuousLinearMap) atTop (𝓝 T.toContinuousLinearMap) := by
  let B := Module.finBasis ℝ E
  obtain ⟨C,hc,h⟩ := B.exists_opNorm_le (F := F)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hq : 0 < ε/2/C := by positivity
  filter_upwards [eventually_all.mpr (fun i => Metric.tendsto_nhds.mp (ha (B i)) _ hq)] with j hj
  rw [dist_eq_norm]
  refine (h hq.le ?_).trans_lt (by rw [mul_div_cancel₀ _ hc.ne']; exact half_lt_self he)
  intro i
  have hh := hj i
  rw [dist_eq_norm] at hh
  exact hh.le

theorem inverse_limit (ha : ∀ z, Tendsto (fun j => A j z) atTop (𝓝 (T z))) :
    Tendsto (fun j => (A j).symm.toContinuousLinearMap) atTop (𝓝 T.symm.toContinuousLinearMap) := by
  have h := (contDiffAt_map_inverse (n := ∞) T).continuousAt.tendsto.comp (operator_limit ha)
  simpa only [Function.comp_def,ContinuousLinearMap.inverse_equiv] using h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem evaluate {B : ℕ → E →L[ℝ] F} {S : E →L[ℝ] F} {v : ℕ → E} {u : E}
    (h : Tendsto B atTop (𝓝 S)) (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun j => B j (v j)) atTop (𝓝 (S u)) := by
  have hc : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) := by fun_prop
  exact (hc.tendsto _).comp (h.prodMk_nhds hv)

end Linear

variable {F : Frame d} {C : ℕ → (Euc F.m × Euc F.p) ≃L[ℝ] Euc d}

theorem compact_inclusion (hu : Limit x U)
    (hC : ∀ z, Tendsto (fun j => C j z) atTop (𝓝 (F.chart z)))
    (K : Set (Euc F.m × Euc F.p)) (hs : K ⊆ F.body U) (hk : IsCompact K) :
    ∀ᶠ j in atTop, K ⊆ C j ⁻¹' (x j).U := by
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  choose z hz hm using fun j => not_subset.mp (hbad j)
  obtain ⟨a,ha,ψ,hψ,hh⟩ := hk.tendsto_subseq hz
  have h := evaluate ((operator_limit hC).comp (hφ.comp hψ).tendsto_atTop) hh
  have hp : F.chart a ∈ U := hs ha
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hu.smooth.1.1 _ hp
  obtain ⟨n,hn⟩ := (Bounded.margin_zero.eventually_lt_const (half_pos hr)).exists
  obtain ⟨i,hi,hj⟩ := ((Metric.tendsto_nhds.mp h _ (half_pos hr)).and
    ((hφ.comp hψ).tendsto_atTop.eventually (hu.conv n))).exists
  obtain ⟨_,e,_,_,_,he,_,hb⟩ := hj
  let y := C (φ (ψ i)) (z (ψ i))
  change dist y (F.chart a) < _ at hi
  have he' := hb 0 (Nat.zero_le _) (e.symm y)
  rw [norm_iteratedFDeriv_zero,e.apply_symm_apply,← dist_eq_norm,dist_comm] at he'
  have hm' : e.symm y ∈ U := sub (Metric.mem_ball.mpr ((dist_triangle _ y _).trans_lt
    (by linarith [show dist (e.symm y) y < Bounded.margin n from he'])))
  apply hm (ψ i)
  change y ∈ (x (φ (ψ i))).U
  change e '' U = (x (φ (ψ i))).U at he
  rw [← he]
  exact ⟨_,hm',e.apply_symm_apply _⟩

theorem outer_inclusion (hu : Limit x U)
    (hC : ∀ z, Tendsto (fun j => C j z) atTop (𝓝 (F.chart z)))
    (W : Set (Euc F.m × Euc F.p)) (hs : closure (F.body U) ⊆ W) (ho : IsOpen W) :
    ∀ᶠ j in atTop, C j ⁻¹' (x j).U ⊆ W := by
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨ψ,hψ,hh⟩ := extraction_forall_of_eventually
    (P := fun n j => Near U (x (φ j)).U n) (hu.comp hφ).conv
  let ρ := φ ∘ ψ
  have hr : StrictMono ρ := hφ.comp hψ
  have bad (j : ℕ) : ∃ u ∈ U, ∃ v : Euc d, dist v u ≤ Bounded.margin j ∧
      (C (ρ j)).symm v ∉ W := by
    obtain ⟨z,hz,hout⟩ := not_subset.mp (hbad (ψ j))
    obtain ⟨_,e,_,_,_,he,_,hb⟩ := hh j
    change C (ρ j) z ∈ (x (φ (ψ j))).U at hz
    rw [← he] at hz
    obtain ⟨u,hu',heq⟩ := hz
    refine ⟨u,hu',e u,?_,?_⟩
    · have h := hb 0 (Nat.zero_le _) u
      rw [norm_iteratedFDeriv_zero,← dist_eq_norm] at h
      exact h.le
    rwa [heq,ContinuousLinearEquiv.symm_apply_apply]
  choose u hu' v hv hn' using bad
  obtain ⟨a,ha,ξ,hξ,ht⟩ := hu.smooth.1.2.1.isCompact_closure.tendsto_subseq
    (x := u) (fun j => subset_closure (hu' j))
  have hv' : Tendsto (v ∘ ξ) atTop (𝓝 a) := by
    refine ht.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Bounded.margin_zero.comp hξ.tendsto_atTop) (fun _ => dist_nonneg) (fun j => ?_))
    rw [dist_comm]
    exact hv _
  have hl := evaluate ((inverse_limit hC).comp (hr.comp hξ).tendsto_atTop) hv'
  have hw : F.chart.symm a ∈ W := by
    apply hs
    have hh : F.body U = F.chart.symm '' U := (F.chart.symm.image_eq_preimage_symm U).symm
    rw [hh, show closure (F.chart.symm '' U) = F.chart.symm '' closure U from
      (F.chart.symm.toHomeomorph.image_closure _).symm]
    exact mem_image_of_mem _ ha
  obtain ⟨j,hj⟩ := (hl.eventually (ho.mem_nhds hw)).exists
  exact hn' (ξ j) hj

end Stacks.Boxes
