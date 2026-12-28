-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Core
public import Drum.Analysis

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Stacks.Micro

/-- Filling each exceptional time with its outgoing limit preserves the derivative
at every ordinary time, even when exceptional times accumulate there. -/
theorem fill_derivative {d : ℕ} {B : Set ℝ} {V : ℝ → Euc d} {a : Euc d} {s : ℝ}
    (h : HasDerivWithinAt V a Bᶜ s) (hs : s ∉ B)
    (hr : ∀ t ∈ B, (∀ᶠ u in 𝓝[>] t, u ∉ B) ∧ Tendsto V (𝓝[>] t) (𝓝 (V t))) :
    HasDerivAt V a s := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at h
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t hts ht => ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  by_cases hb : t ∈ B
  · have hne : t ≠ s := fun e => hs (e ▸ hb)
    obtain ⟨hout, hv⟩ := hr t hb
    have hu : Tendsto (fun u => u) (𝓝[>] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (slope V s) (𝓝[>] t) (𝓝 (slope V s t)) := by
      simp only [slope_def_module]
      exact ((hu.sub_const s).inv₀ (sub_ne_zero.mpr hne)).smul (hv.sub_const (V s))
    -- Keep the same radius around s while approaching t through ordinary times.
    apply le_of_tendsto (hlim.dist tendsto_const_nhds)
    filter_upwards [hout, (hu.dist tendsto_const_nhds).eventually_lt_const ht,
      hu.eventually (isOpen_compl_singleton.mem_nhds hts)] with u huB hud hus
    exact (hbound ⟨huB, hus⟩ hud).le
  · exact (hbound ⟨hb, hts⟩ ht).le

private theorem const_on_interval {d : ℕ} {F : ℝ → Euc d} {w : Euc d}
    {l : Filter ℝ} [l.NeBot] {a b : ℝ} (hi : ∀ᶠ s in l, s ∈ Ioo a b)
    (hf : Tendsto F l (𝓝 w)) (hd : ∀ s ∈ Ioo a b, HasDerivAt F 0 s) :
    ∀ s ∈ Ioo a b, F s = w := by
  intro s hs
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hf ?_
  filter_upwards [hi] with u hu
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs hu

private theorem straight_interval {d : ℕ} {X V : ℝ → Euc d} {v : Euc d} {t a b : ℝ}
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 t) (hi : ∀ᶠ s in l, s ∈ Ioo a b)
    (hx : ContinuousAt X t) (hv : Tendsto V l (𝓝 v))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt X (V s) s ∧ HasDerivAt V 0 s) :
    ∀ᶠ s in l, X s = X t + (s - t) • v ∧ V s = v := by
  have hV := const_on_interval hi hv (fun s hs => (hd s hs).2)
  have hlim : Tendsto (fun s => X s - (s - t) • v) l (𝓝 (X t)) := by
    have hc : ContinuousAt (fun s => X s - (s - t) • v) t := by fun_prop
    simpa using hc.tendsto.mono_left hl
  have hX := const_on_interval hi hlim (fun s hs => by
    simpa only [hV s hs, one_smul, sub_self] using
      (hd s hs).1.fun_sub (((hasDerivAt_id' s).sub_const t).smul_const v))
  filter_upwards [hi] with s hs
  exact ⟨sub_eq_iff_eq_add.mp (hX s hs), hV s hs⟩

theorem straight_left {d : ℕ} {X V : ℝ → Euc d} {v : Euc d} {t : ℝ}
    (hx : ContinuousAt X t) (hv : Tendsto V (𝓝[<] t) (𝓝 v))
    (hd : ∀ᶠ s in 𝓝[<] t, HasDerivAt X (V s) s ∧ HasDerivAt V 0 s) :
    ∀ᶠ s in 𝓝[<] t, X s = X t + (s - t) • v ∧ V s = v := by
  obtain ⟨a, ha, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hd
  exact straight_interval nhdsWithin_le_nhds (Ioo_mem_nhdsLT ha) hx hv (fun _ hs => h hs)

theorem straight_right {d : ℕ} {X V : ℝ → Euc d} {v : Euc d} {t : ℝ}
    (hx : ContinuousAt X t) (hv : Tendsto V (𝓝[>] t) (𝓝 v))
    (hd : ∀ᶠ s in 𝓝[>] t, HasDerivAt X (V s) s ∧ HasDerivAt V 0 s) :
    ∀ᶠ s in 𝓝[>] t, X s = X t + (s - t) • v ∧ V s = v := by
  obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  exact straight_interval nhdsWithin_le_nhds (Ioo_mem_nhdsGT hb) hx hv (fun _ hs => h hs)

end Stacks.Micro
