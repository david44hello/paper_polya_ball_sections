-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketAverage

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}
open Stacks.Polytope Metric
variable {ω : Direction d} {g : ℝ → ℝ} {b : ℝ}

variable {U : ℕ → Set (Euc d)} {Q : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (Q j)) {c : Euc d} {δ A : ℝ}

/-- Sum of the two real autocorrelations of one complex modulation.
A change in the overall phase has no effect on the sum. -/
def together (v : Euc d → ℝ) (p : Euc d) (t : ℝ) :=
  echo S (pulse v p 0) t + echo S (pulse v p (π/2)) t

def scattering (v : Euc d → ℝ) (f : ℝ → ℝ) (p : Euc d) (t : ℝ) :=
  delta S (pulse v p 0) f t + delta S (pulse v p (π/2)) f t

theorem scattering_int (hv : v ∈ testFunctions univ) (hf : Profile f a) (p : Euc d) (q : ℝ) :
    Integrable (scattering S v (edges f q) p) ∧
    (∫ t, scattering S v (edges f q) p t) =
      response S v (edges f q) p - freeResponse v (edges f q) p := by
  have h (β) := delta_time S (pulse_test hv p β) (hf.test q) (hf.edge_rapid q)
  refine ⟨(h 0).1.add (h (π/2)).1,?_⟩
  unfold scattering
  rw [integral_add (h 0).1 (h (π/2)).1,(h 0).2,(h (π/2)).2,
    response_eq S hv (hf.test _) (hf.edge_rapid _),freeResponse]
  ring

theorem scattering_bound (hv : v ∈ testFunctions univ) (hf : Profile f a) (p : Euc d)
    (q t : ℝ) :
    ‖scattering S v (edges f q) p t‖ ≤
      2 * majorant f a (∫ x, v x ^ 2) t := by
  have h (β) := bound_delta S (pulse_test hv p β) hf q t _ (pulse_sq hv _ _)
  rw [two_mul,scattering]
  exact (norm_add_le _ _).trans (add_le_add (h _) (h _))

theorem scattering_zero (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall c δ)
    (hd : closedBall c (δ+Real.sqrt d*A) ⊆ D) (p : Euc d) (f : ℝ → ℝ) {t : ℝ}
    (ht : |2*π*t| < A) : scattering S v f p t = 0 := by
  have h (β) := echo_free S (pulse_test hv p β) (tsupport_mul_subset_right.trans hs) hd ht
  simp only [scattering,delta,h,sub_self,mul_zero,add_zero]

theorem scatter_limit (hv : v ∈ testFunctions univ) (hf : Profile f a)
    (hs : tsupport v ⊆ closedBall c δ) (hw : ‖w‖ = 1)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {t : ℝ} (ht : 2*δ < |2*π*t|)
    (he : Tendsto (fun j => together (T j) v (R j • w) t) atTop (𝓝 0)) :
    Tendsto (fun j => scattering (T j) v (edges f (Q j)) (R j • w) t) atTop (𝓝 0) := by
  have h (β : ℝ) := free_miss hv hs hw ht hR (fun _ => β)
  have hl := he.sub ((h 0).add (h (π/2)))
  rw [zero_add,sub_zero] at hl
  have hm := hl.abs.const_mul (2 * ∫ s, |f s|)
  rw [abs_zero,mul_zero] at hm
  apply squeeze_zero_norm _ hm
  intro j
  unfold scattering delta together
  rw [← mul_add,Real.norm_eq_abs,abs_mul]
  convert mul_le_mul_of_nonneg_right (hf.time_bound (Q j) t) (abs_nonneg _) using 2
  congr 2
  ring

/-- The propagation input is a weak autocorrelation limit for interior
tests, away from zero time. Almost everywhere convergence along a
further subsequence suffices, separately for each test and modulation. -/
def Escapes (T : ∀ j, Patch.Spectrum (U j) (Q j)) (c w : Euc d) (a : ℝ) :=
  ∀ A : ℝ, 0 < A → ∃ ρ : ℝ, 0 < ρ ∧ ∀ v ∈ testFunctions (univ : Set (Euc d)),
    tsupport v ⊆ closedBall c ρ → ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ t : ℝ, |t| ≤ a → A ≤ |2*π*t| →
      Tendsto (fun j => together (T (φ (ψ j))) v (R (φ (ψ j)) • w) t) atTop (𝓝 0)

end Stacks.Packets
