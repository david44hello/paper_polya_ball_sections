-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketCompare

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Packets Stacks.Edges
namespace Stacks.Polytope
open Sample.Window
variable {d M : ℕ} {P : ℕ → Body (d+1) M} {k : ℕ → ℝ}

namespace Sequence
variable (S : Sequence P k)

/-- A statement entirely about finitely many straight lines and
reflections on scaled tables. It contains no spectral comparison. -/
def RegularPaths : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ i : (n : ℕ) → Fin (S.Q (φ n)).net.n,
    ∀ a ∈ closure (cell S.G), RegularRestrictions S.G S.L S.T a →
    Tendsto (fun n => S.center (φ n) (i n)) atTop (𝓝 a) →
    ∀ r : ℝ, 0 < r → Tendsto (fun n => S.size (φ n) (i n)) atTop (𝓝 r) →
    Paths (fun n => (S.Q (φ n)).table (i n))

theorem shifted_of_paths (hd : 1 ≤ d) (H : S.RegularPaths) : S.Shifted := by
  intro φ hφ i a ha hreg hc r hr hs _ _ A
  have hp := H φ hφ i a ha hreg hc r hr hs
  have hq := S.high_q i (S.high_g i hφ hr hs)
  obtain ⟨B⟩ := nonempty_band
  let b := duration d / B.R
  have hb : 0 < b := div_pos (duration_pos d) B.pos
  have he : B.R*b = duration d := mul_div_cancel₀ _ B.pos.ne'
  refine ⟨B,b,hb,he,fun T hT => ?_⟩
  have ht := hb.trans_le hT
  have hg : Guard (B.guardProfile T) (B.R*T) (B.guardProfile b) (B.R*b) := by
    refine ⟨B.guard_profile ht,B.guard_profile hb,fun s => ?_⟩
    unfold Band.guardProfile
    rw [abs_of_nonneg (B.K.guard_nonneg _)]
    linarith [B.guard_smaller hb hT s,B.K.guard_nonneg (b*s)]
  exact ⟨Sample.compare_limit A hd hp hq B hb he
    ⟨B.tail_profile hb hT,B.guard_profile hb,B.tails_le hb hT⟩ (short_tail B hb hT),
    Sample.compare_limit A hd hp hq B hb he hg (short_guard B ht)⟩

end Sequence

def PathGeometry (d M : ℕ) : Prop :=
  ∀ {P : ℕ → Body (d+1) M} {k : ℕ → ℝ} (S : Sequence P k), S.RegularPaths

theorem packet_weyl (hd : 1 ≤ d) (H : PathGeometry d M) : UniformWeyl (d+1) M :=
  shifted_weyl hd fun S => S.shifted_of_paths hd (H S)

theorem packet_three (hm : 4 ≤ M) (H : PathGeometry 2 M) (tw : Stretch.PlanarCount) :
    UniformWeyl 3 M ∧ UniformGap M ∧ HighIndex M :=
  shifted_three hm (fun S => S.shifted_of_paths (by decide) (H S)) tw

end Stacks.Polytope
