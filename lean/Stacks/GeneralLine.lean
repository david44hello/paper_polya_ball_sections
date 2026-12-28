-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.GeneralRay

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Billiard
variable {d : ℕ} {D : Set (Euc d)} {x v w : Euc d} {t : ℝ}

variable {X V : ℝ → Euc d} {r s : ℝ}

def Follows (X V : ℝ → Euc d) (r : ℝ) (x v : Euc d) (t : ℝ) :=
  X t = x + (t-r) • v ∧ V t = v

/-- No first deviation from the straight line while that line is inside. -/
theorem Track.along (h : Track D X V) (hrs : r < s)
    (hi : ∀ t ∈ Ioo r s, x + (t-r) • v ∈ D)
    (hr : ∀ᶠ u in 𝓝[>] r, Follows X V r x v u) :
    ∀ t ∈ Ioo r s, Follows X V r x v t := by
  let U := Ioo r s ∩ {t | Follows X V r x v t}
  have hm {t} (ht : t ∈ Ioo r s) (he : X t = x + (t-r) • v) :
      ∀ᶠ u in 𝓝 t, X u = X t + (u-t) • V t ∧ V u = V t :=
    h.straight t (he.symm ▸ hi t ht)
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht.1,hm ht.1 ht.2.1] with u hu ha
    refine ⟨hu,ha.1.trans ?_,ha.2.trans ht.2.2⟩
    rw [ht.2.1,ht.2.2,add_assoc,← add_smul,show t-r+(u-t)=u-r by ring]
  have he : (Ioo r s ∩ U).Nonempty := by
    obtain ⟨u,hu,ha⟩ := ((show ∀ᶠ u in 𝓝[>] r, u ∈ Ioo r s from Ioo_mem_nhdsGT hrs).and hr).exists
    exact ⟨u,hu,hu,ha⟩
  have hc : closure U ∩ Ioo r s ⊆ U := by
    rintro t ⟨ht,hd⟩
    have hx : X t = x + (t-r) • v :=
      closure_minimal (s := U) (fun _ hu => hu.2.1)
        (isClosed_eq h.continuous (show Continuous (fun u : ℝ => x + (u-r) • v) by fun_prop)) ht
    obtain ⟨u,hu,ha⟩ := mem_closure_iff_nhds.mp ht _ (hm hd hx)
    exact ⟨hd,hx,hu.2.symm.trans ha.2.2⟩
  exact fun _ ht => (isPreconnected_Ioo.subset_of_closure_inter_subset ho he hc ht).2

theorem Track.segment (h : Track D X V) (hrs : r < s)
    (hi : ∀ t ∈ Ioo r s, x + (t-r) • v ∈ D)
    (hr : ∀ᶠ u in 𝓝[>] r, Follows X V r x v u) :
    X s = x + (s-r) • v ∧
    (∀ᶠ u in 𝓝[<] s, X u = X s + (u-s) • v ∧ V u = v) := by
  have ha := h.along hrs hi hr
  have he : X s = x + (s-r) • v := by
    have hc := isClosed_eq h.continuous
      (show Continuous (fun u : ℝ => x + (u-r) • v) by fun_prop)
    exact closure_minimal (s := Ioo r s) (fun t ht => (ha t ht).1) hc
      (by rw [closure_Ioo hrs.ne];exact right_mem_Icc.mpr hrs.le)
  refine ⟨he,?_⟩
  filter_upwards [Ioo_mem_nhdsLT hrs] with u hu
  exact ⟨by rw [(ha u hu).1,he,add_assoc,← add_smul,show s-r+(u-s)=u-r by ring],(ha u hu).2⟩

end Stacks.Billiard
