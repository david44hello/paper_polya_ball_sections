-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketGrid

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.FreeWave Stacks.Polytope Metric
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Packets
variable {d M : ℕ} {D : Set (Euc d)} {v : Euc d → ℝ} {δ : ℝ}

variable {P : ℕ → Body d M} {q : ℕ → ℝ} {N : ℕ} {c w : Euc d} {t : ℝ}
    (S : ∀ j, Patch.Spectrum (P j).region (q j))

def spot (c : Euc d) (v : Euc d → ℝ) (x : Euc d) := v (x-c)

theorem recenter (c p : Euc d) (b : ℝ) (v : Euc d → ℝ) :
    (Place.base c).carry (pulse v p (b + 2*Real.pi*⟪p,c⟫)) =
      pulse (spot c v) p b := by
  funext x
  rw [Place.base_carry,pulse,pulse,spot,inner_sub_right]
  ring_nf

theorem atTime_angle {D : Set (Euc d)} {k : ℝ} (A : Patch.Spectrum D k)
    (t : ℝ) (N : ℕ) (u v : Euc d → ℝ) :
    atTime A (angle D t) u v N = correlation A u v (angle D (N*t)) := by
  rw [atTime]
  congr 1
  funext j
  unfold angle
  ring

/-- If the geometry is regular on a common neighborhood through both
ends of a fixed time interval, the real packet correlation vanishes. -/
theorem Grid.vanish (hG : ∀ᶠ j in atTop, ∃ F, Grid (P j) δ c w t N F)
    (hδ : 0 ≤ δ) (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall 0 δ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hw : ‖w‖ = 1) (b : ℕ → ℝ) :
    Tendsto (fun j => correlation (S j) (pulse (spot c v) (R j • w) (b j))
      (pulse (spot c v) (R j • w) (b j)) (angle (P j).region (N*t))) atTop (𝓝 0) := by
  haveI : Nonempty (ℤ → Place d) := ⟨fun _ => Place.base c⟩
  let F j := Classical.epsilon (Grid (P j) δ c w t N)
  have hg : ∀ᶠ j in atTop, Grid (P j) δ c w t N (F j) :=
    hG.mono fun j hj => Classical.epsilon_spec hj
  let β j := b j + 2*Real.pi*⟪R j • w,c⟫
  let u := copies F v R w β
  have he (k : ℤ) (hk : ∀ᶠ j in atTop, 2*δ < dist (F j k).c c) :
      Tendsto (fun j => ∫ x, u j k x * u j 0 x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hg,hk] with j hj hx
    dsimp only [u,copies]
    rw [hj.origin]
    exact (Place.disjoint (F := F j k) (G := Place.base c)
      (pulse_support hs (R j • w) (β j)) hx).symm
  have H := Grid.chain S hg hδ hv hs hR hw β
  have h := H.vanish (he _ (hg.mono fun j hj => hj.plus))
    (he _ (hg.mono fun j hj => hj.minus))
  apply h.congr'
  filter_upwards [hg] with j hj
  dsimp only [copies,β]
  rw [hj.origin,recenter,atTime_angle]

end Stacks.Packets
