-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroInside

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.FreeWave Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {w : Euc d} {A : ℝ}

open Stacks.Short Stacks.Polytope Stacks.Billiard
variable {U : ℕ → Set (Euc d)} {q R : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (q j))


/-- The time-zero comparison with the complete space is uniform
on a small time interval inside a common interior region. -/
def full (v : Euc d → ℝ) (p : Euc d) (t : ℝ) :=
  pair (wave (FreeWave.start (pulse v p 0)) t) (wave (FreeWave.start (pulse v p (π/2))) t)

theorem full_lp (hd : 1 ≤ d) (hv : v ∈ testFunctions univ) (p : Euc d) (s : ℝ) :
    MemLp (full v p s) 2 :=
  pair_lp (lp_test (wave_test hd (pulse_test hv _ _) _)) (lp_test (wave_test hd (pulse_test hv _ _) _))

theorem full_off (hd : 1 ≤ d) (hv : v ∈ testFunctions univ) {x : Euc d} {s : ℝ}
    (h : ∀ y ∈ tsupport v, Real.sqrt d * |s| < dist y x) (p : Euc d) :
    full v p s x = 0 := by
  have he (b : ℝ) : wave (FreeWave.start (pulse v p b)) s x = 0 :=
    zero_here hd (pulse_test hv _ _) fun y hy =>
      image_eq_zero_of_notMem_tsupport (f := pulse v p b)
        (fun hm => (h y (tsupport_mul_subset_right hm)).not_ge hy)
  simp [full,pair,he]

theorem fraction (hv : v ∈ testFunctions univ) (hw : ‖w‖ = 1) {ρ s l : ℝ}
    (hl : 1 ≤ 2*π*l) (hρ : 0 < ρ) (hs : Real.sqrt d * |s| < ρ)
    (hi : ∀ x ∈ tsupport v, closedBall x ρ ⊆ D) (b : ℝ) :
    let u := pulse v (l • w) b
    mass (fun x => wave (FreeWave.start u) s x - part S (2*π*l) u s x) ≤
      4 * cost v w / (2*π*l)^2 := by
  let u := pulse v (l • w) b
  have hvD : v ∈ testFunctions D :=
    ⟨hv.1,hv.2.1,fun x hx => hi x hx (mem_closedBall_self hρ.le)⟩
  have hu : u ∈ testFunctions univ := pulse_test hv _ _
  have hc : ∀ x ∈ tsupport u, closedBall x ρ ⊆ D :=
    fun x hx => hi x (tsupport_mul_subset_right hx)
  have hp : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast S.dim)
  have hsol := local_speed S hu (le_of_eq (mul_div_cancel₀ ρ hp.ne')) hc
  have he := evolve_mode S hu (v := u) (fun _ _ => rfl) hsol
    ((lt_div_iff₀' hp).mpr hs)
  exact (part_gap S (supported S hu hs hc) (pulse_test hvD _ _) _ s he).trans
    (missed S hvD hw hl b)

theorem small_gap (hv : v ∈ testFunctions univ) (hw : ‖w‖ = 1) {ρ s l : ℝ}
    (hl : 1 ≤ 2*π*l) (hρ : 0 < ρ) (hs : Real.sqrt d * |s| < ρ)
    (hi : ∀ x ∈ tsupport v, closedBall x ρ ⊆ D) :
    (∫ x, ‖full v (l • w) s x - signal S (2*π*l) v (l • w) s x‖^2)
      ≤ 8 * cost v w / (2*π*l)^2 := by
  let u (b : ℝ) := pulse v (l • w) b
  let g (b : ℝ) := fun x => wave (FreeWave.start (u b)) s x - part S (2*π*l) (u b) s x
  have hg b : MemLp (g b) 2 :=
    (lp_test (wave_test S.dim (pulse_test hv _ _) _)).sub (field_lp S _ _)
  have he (x) : full v (l • w) s x - signal S (2*π*l) v (l • w) s x =
      pair (g 0) (g (π/2)) x := by
    simp only [full,signal,g,u,pair,Complex.ofReal_sub]
    ring
  simp_rw [he]
  rw [pair_mass (hg 0) (hg (π/2))]
  have hh b := fraction S hv hw hl hρ hs hi b
  exact (add_le_add (hh 0) (hh (π/2))).trans_eq (by ring)

end Stacks.Micro
