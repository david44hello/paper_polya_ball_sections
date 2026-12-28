-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketLanding

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.FreeWave Stacks.Polytope Metric
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Packets
variable {d M : ℕ} {D : Set (Euc d)} {v : Euc d → ℝ} {δ : ℝ}

variable {P : ℕ → Body d M} {q : ℕ → ℝ} {N : ℕ} {c w : Euc d} {t : ℝ}
    (S : ∀ j, Patch.Spectrum (P j).region (q j))

theorem Landing.vanish (hG : ∀ᶠ j in atTop, ∃ F, Landing (P j) δ c w t N F)
    (hδ : 0 ≤ δ) (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall 0 δ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hw : ‖w‖ = 1) (b : ℕ → ℝ) :
    Tendsto (fun j => correlation (S j) (pulse (spot c v) (R j • w) (b j))
      (pulse (spot c v) (R j • w) (b j)) (angle (P j).region ((N+2 : ℕ)*t))) atTop (𝓝 0) := by
  have : Nonempty (ℤ → Place d) := ⟨fun _ => Place.base c⟩
  let F j := Classical.epsilon (Landing (P j) δ c w t N)
  have hg : ∀ᶠ j in atTop, Landing (P j) δ c w t N (F j) :=
    hG.mono fun j hj => Classical.epsilon_spec hj
  let β j := b j + 2*Real.pi*⟪R j • w,c⟫
  let u := copies F v R w β
  have H := Grid.chain S (F := F) (hg.mono fun _ hj => hj.toGrid) hδ hv hs hR hw β
  have hb (k : ℤ) (hk : k.natAbs = 1) :
      ∃ C : ℝ, ∀ᶠ j in atTop, (∫ x in (P j).region, u j k x ^ 2) ≤ C := by
    refine ⟨∫ x, v x ^ 2,?_⟩
    filter_upwards [H.mem k (by omega)] with j hj
    refine (setIntegral_le_integral hj.integrable_sq (.of_forall fun _ => sq_nonneg _)).trans ?_
    dsimp only [copies]
    rw [Place.square]
    exact pulse_sq hv _ _
  have he (k l : ℤ) (hk : k.natAbs = N+1) (hl : l.natAbs = 1) :
      ∀ᶠ j in atTop, (∫ x, u j k x * u j l x) = 0 := by
    filter_upwards [hg] with j hj
    exact Place.disjoint (F := F j k) (G := F j l)
      (pulse_support hs (R j • w) (β j)) (hj.separated hδ hw hk hl)
  have hx (k : ℤ) (hk : k.natAbs = N) :
      ∀ᶠ j in atTop, (∫ x, u j k x * u j 0 x) = 0 := by
    filter_upwards [hg] with j hj
    exact Place.disjoint (F := F j k) (G := F j 0)
      (pulse_support hs (R j • w) (β j)) (hj.previous hδ hw hk)
  refine (H.extra hb he hx).congr' ?_
  filter_upwards [hg] with j hj
  dsimp only [copies,β]
  rw [hj.origin,recenter,atTime_angle]

end Stacks.Packets
