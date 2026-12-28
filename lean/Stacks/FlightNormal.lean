-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightMoving

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

variable {Y : ℕ → Place d} {x u : Euc d} {i : ∀ j, Fin (P j).n}

variable {s : ℝ} {G : ℕ → ℝ → Place d}

variable {m : ℕ} {B : Mirrors d m} {U Z : Set (Euc d)} {l : Fin m}

variable {W : Planes d M} {D : Directions d M} {L : Stacks.Bounded.Op d}
    {a : Euc d} {r : ℝ}

namespace Moving
variable (H : Moving P W D a L r)

variable {k : Fin M} {p : ℕ → Fin M}

theorem active_limit (he : ∀ᶠ n in atTop, W (p n) = W k) :
    Tendsto (fun n => H.walls n (p n)) atTop (𝓝 (W k)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he,eventually_all.mpr (fun j =>
    Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp H.hw j) ε hε)] with n hn hu
  rw [← hn]
  exact hu (p n)

theorem proj_limit (he : ∀ᶠ n in atTop, W (p n) = W k) :
    Tendsto (fun n => projected (H.map n) (H.walls n (p n)) (H.size n))
      atTop (𝓝 (projected L (W k) r)) := by
  have hm : Tendsto (fun n => ContinuousLinearMap.adjoint (H.map n)) atTop
      (𝓝 (ContinuousLinearMap.adjoint L)) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto _).comp H.hm
  have hc : Continuous (fun p : Stacks.Bounded.Op d × Euc d => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact H.hs.smul ((hc.tendsto _).comp (hm.prodMk_nhds (H.active_limit he)))

theorem normals (he : ∀ᶠ n in atTop, W (p n) = W k) (hn : projected L (W k) r ≠ 0)
    {e : Euc d} (hu : ‖e‖ = 1) :
    Tendsto (fun n => (P n).normal (H.index n (p n))) atTop
      (𝓝 ((panels W a L r e hu).normal k)) := by
  have h := H.proj_limit he
  simp only [panels,basisNormal,ite_eq_right hn,H.norm]
  exact (h.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul h

theorem offsets (he : ∀ᶠ n in atTop, W (p n) = W k) (hn : projected L (W k) r ≠ 0)
    {e : Euc d} (hu : ‖e‖ = 1) :
    Tendsto (fun n => (P n).offset (H.index n (p n))) atTop
      (𝓝 ((panels W a L r e hu).offset k)) := by
  simp only [panels,H.shift]
  exact (tendsto_const_nhds.sub ((H.active_limit he).inner H.hc)).div
    (H.proj_limit he).norm (norm_ne_zero_iff.mpr hn)

end Moving
end Stacks.Packets
