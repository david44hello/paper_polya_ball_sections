-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxLaw

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Boxes
open Stretch
variable {d : ℕ} (F : Frame d) {U : Stretch.Domain d} {f : Euc d → ℝ} {k : ℝ}

def projection : Euc d →ₗ[ℝ] Euc F.p :=
  (LinearMap.snd ℝ _ _).comp F.chart.symm.toLinearEquiv.toLinearMap

def transverse : Euc F.m →L[ℝ] Euc d :=
  F.chart.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

theorem transverse_regular (hf : Defines U f) {y : Euc F.p}
    (hy : y ∉ projection F '' critical U f (projection F)) {x : Euc F.m}
    (hz : F.chart (x,y) ∈ frontier U) :
    (fderiv ℝ f (F.chart (x,y))).comp (transverse F) ≠ 0 := by
  let z := F.chart (x,y)
  have hq : projection F z = y := congrArg Prod.snd (F.chart.symm_apply_apply _)
  have hs : ∀ b, ∃ v, fderiv ℝ f z v = 0 ∧ projection F v = b := by
    by_contra h
    exact hy ⟨z,⟨hz,h⟩,hq⟩
  intro he
  apply hf.2.2 z hz
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,hv,hqv⟩ := hs (projection F w)
  have hz' : (F.chart.symm (w-v)).2 = 0 := by
    change projection F (w-v) = 0
    rw [map_sub,hqv,sub_self]
  have hw : transverse F (F.chart.symm (w-v)).1 = w-v := by
    change F.chart ((F.chart.symm (w-v)).1,0) = w-v
    rw [← hz',Prod.mk.eta,F.chart.apply_symm_apply]
  have hd := DFunLike.congr_fun he (F.chart.symm (w-v)).1
  change fderiv ℝ f z (transverse F _) = 0 at hd
  rwa [hw,map_sub,hv,sub_zero] at hd

theorem on_slice (hf : Defines U f) {y : Euc F.p} (x : Euc F.m) :
    HasFDerivAt (fun w => f (F.chart (w,y)))
      ((fderiv ℝ f (F.chart (x,y))).comp (transverse F)) x := by
  have he : (fun w => F.chart (w,y)) = fun w => transverse F w + F.chart (0,y) := by
    funext w
    change _ = F.chart (w,0) + F.chart (0,y)
    simp [← map_add]
  have hd : HasFDerivAt (fun w => F.chart (w,y)) (transverse F) x := by
    rw [he]
    exact (transverse F).hasFDerivAt.add_const _
  exact (hf.1.differentiable (by simp) _).hasFDerivAt.comp x hd

theorem closed_slice (hf : Defines U f) {y : Euc F.p}
    (hy : y ∉ projection F '' critical U f (projection F)) :
    slice (closure (F.body U)) y ⊆ closure (slice (F.body U) y) := by
  intro x hx
  by_contra hn
  have hcl : F.chart (x,y) ∈ closure U :=
    (closure_minimal (s := F.body U) (t := F.chart ⁻¹' closure U)
      (preimage_mono subset_closure) (isClosed_closure.preimage F.chart.continuous)) hx
  have hw : F.chart (x,y) ∈ frontier U :=
    ⟨hcl,fun h => hn (subset_closure (show F.chart (x,y) ∈ U from interior_subset h))⟩
  have hmax : IsLocalMax (fun w => f (F.chart (w,y))) x := by
    apply isClosed_closure.isOpen_compl.eventually_mem (show x ∈ (closure (slice (F.body U) y))ᶜ
      from hn) |>.mono
    intro w hw'
    change f (F.chart (w,y)) ≤ f (F.chart (x,y))
    rw [Slabs.zero_on_frontier hf hw]
    exact le_of_not_gt fun h => hw' (subset_closure (show F.chart (w,y) ∈ U by
      rw [hf.2.1]; exact h))
  exact transverse_regular F hf hy hw (hmax.hasFDerivAt_eq_zero (on_slice F hf x))

theorem smooth_slice (hu : Smooth U) (hf : Defines U f) {y : Euc F.p}
    (hy : y ∉ projection F '' critical U f (projection F))
    (hn : (slice (F.body U) y).Nonempty) : Smooth (slice (F.body U) y) := by
  have hg := F.fiber_domain hu.1 (y := y) hn
  have hc : ContDiff ℝ ∞ (fun w => F.chart (w,y)) :=
    F.chart.contDiff.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨hg,hg.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure,
    fun w => f (F.chart (w,y)), hf.1.comp hc, ?_,?_⟩
  · ext w
    change F.chart (w,y) ∈ U ↔ 0 < f (F.chart (w,y))
    rw [hf.2.1]
    rfl
  intro w hw
  rw [(on_slice F hf w).fderiv]
  exact transverse_regular F hf hy (hc.continuous.frontier_preimage_subset U hw)

theorem regular (sard : Sard d) (hu : Smooth U) (hk : 0 < k) :
    ∀ᵐ y, Regular (F.body U) y k := by
  obtain ⟨f,hf⟩ := hu.2.2
  have hh : ∀ᵐ y, y ∉ projection F '' critical U f (projection F) := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using sard U f hu hf F.p (projection F)
  filter_upwards [hh] with y hy
  exact regular_smooth F.hm F.hp hk (closed_slice F hf hy) (smooth_slice F hu hf hy)

end Stacks.Boxes
