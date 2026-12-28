-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothInputs

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {σ : ℝ} {P : ℕ → Problem d σ}

open Stretch

def Recovery (d : ℕ) : Prop :=
  ∀ {D : ℕ → Set (Euc d)} {q : ℕ → ℝ} {v : ℕ → Euc d → ℝ}
    (S : ∀ j, Patch.Spectrum (D j) (q j)),
    Tendsto q atTop atTop → TestFamily v → UnitEstimate S → FirstMean S v →
    (∃ C : ℝ, ∀ j, |leading (D j) (v j)| ≤ C ∧ |second (D j) (v j)| ≤ C) →
    RegularWindow S → Tendsto (fun j => scaledError (S j) (v j)) atTop (𝓝 0)

variable {x : ℕ → Stretch.Test d} {U : Stretch.Domain d} (A : Atlas x U)

theorem recover_patch (hd : 2 ≤ d) (h : Recovery d)
    (hs : ShortEstimates d) (hp : PacketPropagation d)
    (i : ∀ j, Fin (A.P j).n) (H : Convergence (fun j => patch A j (i j))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => A.relative (ψ n) (i (ψ n))) atTop (𝓝 0) := by
  let p j := patch A j (i j)
  have hl : 20 * A.σ ≤ 1 := by linarith [A.size.small,mul_nonneg A.size.pos.le A.size.smooth]
  have hu : Problem.Uniform p := uniform A i
  have hD : ∀ j, Smooth (p j).domainInUnits := fun j => smooth_at A j _
  choose T he using fun j => (p j).normalized A.size.pos
  obtain ⟨hc,hm⟩ := hs A.σ A.size.pos hl p hu hD T
  obtain ⟨φ,hφ,hg⟩ := hp A.σ A.size.pos hl p hu hD H (H.model.no_return hd) T
  obtain ⟨C,hC⟩ := coefficients A i
  have ht := h (fun j => T (φ j)) ((H.freq A.size.pos).comp hφ.tendsto_atTop)
    (tests_comp (hu.test A.size.pos) hφ) (units_comp T hc hφ) (hm.comp T hφ)
    ⟨C,fun j => hC (φ j)⟩ hg
  have ha := ht.const_mul (A.σ^(d-1))
  rw [mul_zero] at ha
  exact ⟨φ,hφ,ha.congr' (.of_forall fun j => ((p _).relative_formula A.size.pos
    (T (φ j)) (he (φ j))).symm)⟩

theorem packet_at (hD : 2 ≤ d) (h : Recovery d) (hs : ShortEstimates d)
    (hp : PacketPropagation d) {T : Bounded.Op d}
    (ht : Tendsto (fun j => (x j).reverseMap) atTop (𝓝 T))
    (hk : Tendsto (fun j => (x j).freq) atTop atTop) :
    A.AtModels T := by
  intro δ hd φ hφ i hi z hz a _ hm ha
  let B := A.comp hφ
  apply recover_patch B hD h hs hp i
  refine ⟨fun j => (x (φ j)).short,fun _ => Test.short_pos _,?_,?_,z,
    fun j => center_bound B j (i j) (hz j),U,A.limit.smooth,A.f,A.defines,T,a,hm,
    fun j => B.view j (z j),?_,fun j => B.view_mem j (z j),?_⟩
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


theorem model_recovery (hd : 2 ≤ d) (h : Recovery d) (hs : ShortEstimates d)
    (hp : PacketPropagation d) (iv : LocalDirichlet d) :
    ModelEstimates d := by
  intro x U A T ht hk _
  exact ⟨rough hd iv A,packet_at A hd h hs hp ht hk⟩

end Stacks.Short
