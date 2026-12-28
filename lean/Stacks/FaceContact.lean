-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Tubes
public import Stacks.Crude
public import Stacks.FaceSpectrum
public import Stacks.TopFace

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Stacks.Face
open Stretch

variable {m d : ℕ} {U K D : Set (Euc m)} {W : ℕ → Set (Euc m)} {k : ℝ}


/-- The geometric input is independent of frequency. Every prescribed
set of full measure supplies a sequence at the outer supporting face. -/
def Top (d : ℕ) : Prop :=
  ∀ (V : Stretch.Domain d) (F : Frame d), Smooth V → Convex ℝ V → F.p = 1 →
    ∀ G : Set (Euc F.p), (∀ᵐ y, y ∈ G) →
    ∃ (y : ℕ → Euc F.p) (K : Set (Euc F.m)),
      IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧ (∀ j, y j ∈ G) ∧
      (∀ j, K ⊆ F.fiber V (y j)) ∧ Closes (fun j => F.fiber V (y j)) K

theorem faces (top : Top d) : Faces d := by
  intro V F k hv hc hp hk G hg
  obtain ⟨y,K,hK,hcK,hn,hy,hi,hs⟩ := top V F hv hc hp G hg
  have hne (j) := hn.mono (hi j)
  have hw (j) := F.fiber_domain hv.1 (hne j)
  rcases (interior K).eq_empty_or_nonempty with he | he
  · obtain ⟨j,hj⟩ := (inactive F.hm hk hK hcK he hw hs).exists
    exact Or.inl ⟨y j,hy j,hne j,hj⟩
  right
  obtain ⟨r,hr⟩ := ((F.body_bounded hv.1).isCompact_closure.image continuous_fst).isBounded.subset_ball
    (0 : Euc F.m)
  have hD (j) : F.fiber V (y j) ⊆ Metric.ball 0 r := fun x hx => hr ⟨(x,y j),subset_closure hx,rfl⟩
  have hd : IsBoundedPosOpen (Metric.ball (0 : Euc F.m) r) :=
    ⟨Metric.isOpen_ball,Metric.isBounded_ball,Metric.isOpen_ball.measure_pos volume
      ((hne 0).mono (hD 0))⟩
  exact ⟨y,interior K,hy,hne,face_limit F.hm hK hcK he hw hi hs hd hD k⟩

/-- Supporting faces of positive area as well as vanishing sections
are covered by the spectral alternative of Theorem A1.4. -/
theorem contact (d : ℕ) : Faces d := faces (fun V F => TopFace.sections V F)

end Stacks.Face
