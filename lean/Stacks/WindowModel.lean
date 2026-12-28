-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ShortPatch

@[expose] public noncomputable section
open Drum Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Stacks.Short

open Stretch
variable {d : ℕ} {x : ℕ → Test d} {U : Stretch.Domain d} (A : Atlas x U)

theorem uniform (A : Atlas x U) (i : ∀ j, Fin (A.P j).n) :
    Problem.Uniform (fun j => patch A j (i j)) := by
  constructor
  · intro n
    obtain ⟨C,_,hc⟩ := A.derivatives n
    exact ⟨C,hc.mono fun j hj => hj (i j)⟩
  · intro n
    obtain ⟨C,hc⟩ := A.smooth n
    refine ⟨C,Eventually.of_forall fun j => ?_⟩
    rw [patch_cutoff]
    exact hc _ _

/-- Convergence in charts, including the interior side. The local radius
and the length unit remain comparable on these retained sequences. -/
structure Convergence {σ : ℝ} (P : ℕ → Problem d σ) where
  s : ℕ → ℝ
  pos : ∀ j, 0 < s j
  high : Tendsto (fun j => (P j).k * s j) atTop atTop
  bounds : ∃ δ G : ℝ, 0 < δ ∧ ∀ j, δ * s j ≤ (P j).r ∧ (P j).r ≤ G * s j
  z : ℕ → Euc d
  near : ∀ j, dist (z j) (P j).a ≤ σ * (P j).r
  V : Stretch.Domain d
  smooth : Smooth V
  f : Euc d → ℝ
  defines : Defines V f
  T : Bounded.Op d
  a : Euc d
  model : Model V f T a
  view : ℕ → Euc d → Euc d
  charts : ∀ j, ContDiff ℝ ∞ (view j)
  inside : ∀ j u, view j u ∈ V ↔ z j + s j • u ∈ (P j).D
  jets : ∀ (w : ℕ → Euc d) (b : Euc d), Tendsto w atTop (𝓝 b) →
    ∀ n : ℕ, Jets.Through n w b view (fun u => a + T u)

/-- The remaining long-time local assertion. The formulation uses only
the actual domains, spectra, chart convergence and cutoff bounds. -/
def Refined (d : ℕ) : Prop :=
  ∀ σ : ℝ, 0 < σ → 20 * σ ≤ 1 → ∀ P : ℕ → Problem d σ,
    Problem.Uniform P → Nonempty (Convergence P) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto
        (fun n => (P (ψ n)).error / ((P (ψ n)).k * (P (ψ n)).r)^(d-1)) atTop (𝓝 0)

theorem center_bound (j : ℕ) (i : Fin (A.P j).n) {z : Euc d} (hz : z ∈ A.core j i) :
    dist z (patch A j i).a ≤ A.σ * (patch A j i).r := by
  let Q := A.grid j
  have hx := (Q.inner_subset i hz).1
  have he : Q.frame.σ * Q.frame.radius i = A.σ * Q.frame.radius i :=
    congrArg (· * Q.frame.radius i) Q.factor
  exact (Metric.mem_ball.mp hx).le.trans_eq he

theorem refine_at (h : Refined d) {T : Bounded.Op d}
    (ht : Tendsto (fun j => (x j).reverseMap) atTop (𝓝 T))
    (hk : Tendsto (fun j => (x j).freq) atTop atTop) :
    A.AtModels T := by
  intro δ hd φ hφ i hi z hz a _ hm ha
  let B := A.comp hφ
  let P := fun j => patch B j (i j)
  have hl : 20 * A.σ ≤ 1 := by linarith [A.size.small,mul_nonneg A.size.pos.le A.size.smooth]
  apply h A.σ A.size.pos hl P (uniform B i)
  refine ⟨⟨fun j => (x (φ j)).short,fun _ => Test.short_pos _,?_,?_,z,
    fun j => center_bound B j (i j) (hz j),U,A.limit.smooth,A.f,A.defines,T,a,hm,
    fun j => B.view j (z j),?_,fun j => B.view_mem j (z j),?_⟩⟩
  · exact (hk.comp hφ.tendsto_atTop).congr'
      (Eventually.of_forall fun j => mul_comm (x (φ j)).short (x (φ j)).k)
  · refine ⟨δ,A.G,hd,fun j => ?_⟩
    change δ * (x (φ j)).short ≤ (x (φ j)).short * (A.P (φ j)).scale (i j) ∧
      (A.grid (φ j)).frame.radius (i j) ≤ A.G * (x (φ j)).short
    rw [mul_comm δ,mul_comm A.G]
    exact ⟨mul_le_mul_of_nonneg_left (hi j) (x _).short_pos.le,(A.grid _).radius_bound _⟩
  · intro j
    exact (B.motion j).backward.comp (contDiff_const.add (x (φ j)).reverseMap.contDiff)
  · intro w b hw n
    exact B.view_jets ha (ht.comp hφ.tendsto_atTop) hw n

theorem estimates (h : Estimate d) (hr : Refined d) : ModelEstimates d := by
  intro x U A T ht hk _
  exact ⟨A.rough (large A h), refine_at A hr ht hk⟩

end Stacks.Short
