-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketEcho

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}

open Stacks.Polytope Metric Band

variable {M : ℕ} {P : ℕ → Body d M} {q : ℕ → ℝ} {c w : Euc d} {δ : ℝ}

/-- The table is free around the input for an initial short time.
The remaining interval admits a common spatial radius but may
use a different number of cosine steps at each time. -/
structure Route (P : ℕ → Body d M) (c w : Euc d) (δ a : ℝ) : Prop where
  radius : 0 < δ
  travel : ∃ A : ℝ, 2*δ < A ∧
    (∀ᶠ j in atTop, closedBall c (δ+Real.sqrt d*A) ⊆ (P j).region) ∧
    ∀ᵐ t : ℝ, |t| ≤ a → A ≤ |2*π*t| →
      ∃ (N : ℕ) (l : ℝ), 2*π*t = (N+2 : ℕ)*l ∧
        ∀ᶠ j in atTop, ∃ F, Landing (P j) δ c w l N F

theorem spot_test (c : Euc d) (hv : v ∈ testFunctions univ) :
    spot c v ∈ testFunctions univ := by
  have he : spot c v = (Place.base c).carry v := funext fun _ => (Place.base_carry _ _ _).symm
  exact ⟨hv.1.comp (contDiff_id.sub contDiff_const),by rw [he];exact (Place.base c).compact hv,
    subset_univ _⟩

theorem spot_support (c : Euc d) (hs : tsupport v ⊆ closedBall 0 δ) :
    tsupport (spot c v) ⊆ closedBall c δ := by
  rw [show spot c v = (Place.base c).carry v from funext fun _ => (Place.base_carry _ _ _).symm]
  exact (Place.base c).support hs

variable (S : ∀ j, Patch.Spectrum (P j).region (q j))

theorem Route.echo_limit (H : Route P c w δ a) (hw : ‖w‖ = 1)
    (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall 0 δ) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (b : ℕ → ℝ) :
    ∀ᵐ t : ℝ, |t| ≤ a → Tendsto (fun j =>
      echo (S j) (pulse (spot c v) (R j • w) (b j)) t -
      freeEcho (pulse (spot c v) (R j • w) (b j)) t) atTop (𝓝 0) := by
  obtain ⟨A,ha,hd,ht⟩ := H.travel
  filter_upwards [ht] with t hh h
  rcases lt_or_ge |2*π*t| A with h₁|h₁
  · apply tendsto_const_nhds.congr'
    filter_upwards [hd] with j hj
    exact (sub_eq_zero.mpr (echo_free (S j) (pulse_test (spot_test c hv) _ _)
      (tsupport_mul_subset_right.trans (spot_support c hs)) hj h₁)).symm
  obtain ⟨N,l,he,hg⟩ := hh h h₁
  have hp := Landing.vanish S hg H.radius.le hv hs hR hw b
  have hn := free_miss (spot_test c hv) (spot_support c hs) hw (ha.trans_le h₁) hR b
  have hl := hp.sub hn
  rw [sub_zero] at hl
  simp only [echo,he]
  exact hl

theorem Route.form_limit (H : Route P c w δ a) (hw : ‖w‖ = 1)
    (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall 0 δ) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (b : ℕ → ℝ) (hf : Profile f a) :
    Tendsto (fun j => form (S j) (pulse (spot c v) (R j • w) (b j)) (edges f (q j)) -
      freeForm (pulse (spot c v) (R j • w) (b j)) (edges f (q j))) atTop (𝓝 0) :=
  limit_delta hf S (fun j => pulse_test (spot_test c hv) _ _)
    (fun j => pulse_sq (spot_test c hv) _ _) (H.echo_limit S hw hv hs hR b)

def freeResponse (v : Euc d → ℝ) (f : ℝ → ℝ) (p : Euc d) :=
  freeForm (pulse v p 0) f + freeForm (pulse v p (π/2)) f

theorem Route.response_limit (H : Route P c w δ a) (hw : ‖w‖ = 1)
    (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall 0 δ) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hf : Profile f a) :
    Tendsto (fun j => response (S j) (spot c v) (edges f (q j)) (R j • w) -
      freeResponse (spot c v) (edges f (q j)) (R j • w)) atTop (𝓝 0) := by
  have hh := (H.form_limit S hw hv hs hR (fun _ => 0) hf).add
    (H.form_limit S hw hv hs hR (fun _ => π/2) hf)
  rw [zero_add] at hh
  refine hh.congr' (.of_forall fun j => ?_)
  dsimp only
  rw [response_eq _ (spot_test c hv) (hf.test _) (hf.edge_rapid _),freeResponse]
  ring

end Stacks.Packets
