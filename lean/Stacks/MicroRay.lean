-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroContacts

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r : ℝ}

variable {X V : ℝ → Euc d} {B : Set ℝ} {s t : ℝ}
namespace Orbit
variable (h : Orbit E B X V) (ho : IsOpen E)
include h ho

theorem track : Track E X V := by
  refine ⟨h.continuous,fun _ => h.near_interior ho,?_,?_⟩
  · intro t v n hn hne hv
    have hl : Tendsto V (𝓝[<] t) (𝓝 v) :=
      tendsto_const_nhds.congr' (hv.mono fun _ hu => hu.2.symm)
    by_cases ht : t ∈ B
    · obtain ⟨u,hu,he⟩ := h.before_hit ho ht
      have hu' : Tendsto V (𝓝[<] t) (𝓝 u) :=
        tendsto_const_nhds.congr' (hu.mono fun _ hu => hu.2.symm)
      rw [tendsto_nhds_unique hl hu',← he n hn]
      exact h.after_hit ho ht
    obtain ⟨_,a,ha,_⟩ := h.filled ho ht
    have he := tendsto_nhds_unique hl (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    exact (hne (he.symm ▸ (h.regular t ht).2.2 n hn)).elim
  intro t
  by_cases ht : t ∈ B
  · obtain ⟨u,hu,he⟩ := h.before_hit ho ht
    obtain ⟨n,hn⟩ := (h.broken t ht).2.2.1
    refine .inr ⟨n,hn,?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp hu,eventually_nhdsWithin_iff.mp
      (h.after_hit ho ht)] with z hl hr
    rcases lt_trichotomy z t with hz|rfl|hz
    · obtain ⟨hx,hv⟩ := hl hz
      refine ⟨2*⟪n,u⟫ / ‖n‖^2,?_,by rw [hv,hx]⟩
      rw [hv,he n hn,reflected,sub_add_cancel]
    · exact ⟨0,by simp,by simp⟩
    obtain ⟨hx,hv⟩ := hr hz
    exact ⟨0,by simpa using hv,by rw [hv,hx]⟩
  obtain ⟨hx,u,hv,ha⟩ := h.filled ho ht
  exact .inl ⟨u,hx,hv,ha.imp_right And.right⟩

theorem right_derivative (t : ℝ) : HasDerivWithinAt X (V t) (Ici t) t := by
  by_cases ht : t ∈ B
  · have hh : HasDerivAt (fun z : ℝ => X t + (z-t) • V t) (V t) t := by
      simpa using (((hasDerivAt_id' t).sub_const t).smul_const (V t)).const_add (X t)
    apply hh.hasDerivWithinAt.congr_of_eventuallyEq _ (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp (h.after_hit ho ht)),
      self_mem_nhdsWithin] with z hz he
    rcases eq_or_lt_of_le (mem_Ici.mp he) with rfl|hl
    · simp
    exact (hz hl).1
  exact (h.filled ho ht).1.hasDerivWithinAt

theorem short (hst : s ≤ t) : dist (X t) (X s) ≤ t-s := by
  have ht := norm_image_sub_le_of_norm_deriv_right_le_segment
    (a := s) (b := t) (C := 1) h.continuous.continuousOn
    (fun z _ => h.right_derivative ho z) (fun z _ => (h.speed z).le)
    t (right_mem_Icc.mpr hst)
  rwa [one_mul,← dist_eq_norm] at ht

theorem speed_bound (t : ℝ) : dist (X t) (X 0) ≤ |t| := by
  rcases le_total 0 t with ht|ht
  · simpa [abs_of_nonneg ht] using h.short ho ht
  simpa [abs_of_nonpos ht,dist_comm] using h.short ho ht

end Orbit
end Stacks.Micro
