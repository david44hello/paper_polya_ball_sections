-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroOutside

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

def Quiet (a : ℝ) (f : ℕ → ℝ → ℝ) :=
  ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ t : ℝ, |t| < a → f j t ≤ b j

def NearZero (f : ℕ → ℝ → ℝ) := ∃ a : ℝ, 0 < a ∧ Quiet a f

theorem near_initial (H : LocalWalls U D) (hv : v ∈ testFunctions D) (hw : ‖w‖ = 1)
    (hr : Tendsto R atTop atTop) :
    NearZero (fun j t => ∫ x, ‖full v (R j • w) t x - shifted T R v w j t x‖^2) := by
  obtain ⟨ρ,hρ,hi⟩ := common_radius H hv.2.1.isCompact hv.2.2
  have hp : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (T 0).dim)
  have ht := hr.const_mul_atTop (by positivity : 0 < 2*π)
  refine ⟨ρ/Real.sqrt d,div_pos hρ hp,fun j => 8*cost v w/(2*π*R j)^2,
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht),?_⟩
  filter_upwards [hi,ht.eventually_ge_atTop 1] with j hj he t hu
  exact small_gap (T j) ⟨hv.1,hv.2.1,subset_univ _⟩ hw he hρ ((lt_div_iff₀' hp).mp hu) hj

theorem local_position (dim : 1 ≤ d) (hv : v ∈ testFunctions D) {g : ℕ → ℝ → Euc d → ℂ}
    (h0 : NearZero (fun j t => ∫ x, ‖full v (R j • w) t x - g j t x‖^2))
    (hg : ∀ᶠ j in atTop, ∀ t, Integrable (g j t) ∧ MemLp (g j t) 2) {x : Euc d} (hx : x ∉ tsupport v) :
    ∃ δ : ℝ, 0 < δ ∧ NearZero (fun j t =>
      ∫ z in ball x δ, ‖g j t z‖^2) := by
  obtain ⟨a,ha,b,hb,he⟩ := h0
  obtain ⟨r,hp,hs⟩ := Metric.mem_nhds_iff.mp ((isClosed_tsupport v).isOpen_compl.mem_nhds hx)
  have hd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast dim)
  refine ⟨r/2,half_pos hp,min a (r/2/Real.sqrt d),by positivity,b,hb,?_⟩
  filter_upwards [he,hg] with j hj hgj t ht
  let u := full v (R j • w) t
  let g' := g j t
  have hv' : v ∈ testFunctions univ := ⟨hv.1,hv.2.1,subset_univ _⟩
  have hi : Integrable (fun z => ‖u z-g' z‖^2) :=
    (memLp_two_iff_integrable_sq_norm
      ((full_lp dim hv' _ _).sub (hgj t).2).aestronglyMeasurable).mp
      ((full_lp dim hv' _ _).sub (hgj t).2)
  refine le_trans (le_of_eq ?_) ((setIntegral_le_integral (s := ball x (r/2)) hi
    (.of_forall fun _ => sq_nonneg _)).trans (hj t (lt_min_iff.mp ht).1))
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have hu : u z = 0 := by
    apply full_off dim hv'
    intro y hy
    have he' : r ≤ dist y x := le_of_not_gt fun h => hs (mem_ball.mpr h) hy
    linarith [dist_triangle y z x,mem_ball.mp hz,(lt_div_iff₀' hd).mp (lt_min_iff.mp ht).2]
  simp [hu,g']

theorem near_position (H : LocalWalls U D) (hv : v ∈ testFunctions D) (hw : ‖w‖ = 1)
    (hr : Tendsto R atTop atTop) {x : Euc d} (hx : x ∉ tsupport v) :
    ∃ δ : ℝ, 0 < δ ∧ NearZero (fun j t =>
      ∫ z in ball x δ, ‖shifted T R v w j t z‖^2) :=
  local_position (T 0).dim hv (near_initial T H hv hw hr)
    (.of_forall fun j _ => ⟨signal_int (T j) _ _ _ _,signal_lp (T j) _ _ _ _⟩) hx

end Stacks.Micro
