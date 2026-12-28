-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchLimit

@[expose] public noncomputable section

open Drum Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Stacks.Stretch
open Bounded
variable {d : ℕ} {x : ℕ → Test d} {U : Domain d} {T : Op d} {f : Euc d → ℝ} {a : Euc d}

theorem window_ne (hf : Defines U f) (ha : a ∈ closure U) (hr : RegularAt U f T a) :
    (window T a U).Nonempty := by
  by_cases hm : a ∈ U
  · exact ⟨0, by simpa [window]⟩
  have hw : a ∈ frontier U := ⟨ha,fun h => hm (interior_subset h)⟩
  obtain ⟨v,hv⟩ := hr 0 (by simpa)
  by_contra he
  let F := fun u => f (a + T u)
  have hmax : IsLocalMax F 0 := by
    refine Eventually.of_forall fun u => ?_
    change f (a + T u) ≤ f (a + T 0)
    rw [map_zero, add_zero, Slabs.zero_on_frontier hf hw]
    exact le_of_not_gt fun h => he ⟨u, by change a + T u ∈ U; rw [hf.2.1]; exact h⟩
  have hD := (hf.1.differentiable (by simp) (a + T 0)).hasFDerivAt.comp 0
    (T.hasFDerivAt.const_add a)
  exact hv (DFunLike.congr_fun (hmax.hasFDerivAt_eq_zero hD) v)

theorem window_defines (hf : Defines U f) (hr : RegularAt U f T a) :
    Defines (window T a U) (fun u => f (a + T u)) := by
  refine ⟨hf.1.comp (contDiff_const.add T.contDiff), ?_,?_⟩
  · ext u
    exact congrArg (fun S => a + T u ∈ S) hf.2.1 |> eq_iff_iff.mp
  intro u hu he
  have hw := (continuous_const.add T.continuous).frontier_preimage_subset U hu
  obtain ⟨v,hv⟩ := hr u hw
  have hD := (hf.1.differentiable (by simp) (a + T u)).hasFDerivAt.comp u
    (T.hasFDerivAt.const_add a)
  exact hv (DFunLike.congr_fun (hD.fderiv.symm.trans he) v)

structure Model (U : Domain d) (f : Euc d → ℝ) (T : Op d) (a : Euc d) : Prop where
  unit : ‖T‖ = 1
  regular : RegularAt U f T a
  defines : Defines (window T a U) (fun u => f (a + T u))
  nonempty : (window T a U).Nonempty
  kind : (∃ v ≠ (0 : Euc d), T v = 0) ∨ (Function.Injective T ∧ U = ball d)

theorem model (hf : Defines U f) (ha : a ∈ closure U) (hr : RegularAt U f T a)
    (ht : Tendsto (fun j => (x j).reverseMap) atTop (𝓝 T))
    (hl : Tendsto (fun j => (x j).ratio 1) atTop atTop ∨ U = ball d) :
    Model U f T a := by
  refine ⟨reverse_unit ht,hr,window_defines hf hr,window_ne hf ha hr,?_⟩
  by_cases hi : Function.Injective T
  · exact .inr ⟨hi,hl.resolve_left fun h => singular ht h hi⟩
  obtain ⟨v,w,he,hn⟩ := Function.not_injective_iff.mp hi
  exact .inl ⟨v-w,sub_ne_zero.mpr hn,by rw [map_sub,he,sub_self]⟩

namespace Atlas
variable (A : Atlas x U)

/-- The open refined estimate, now only at regular limiting cylinders or
bounded affine ellipsoids. The reference point may vary in the inner ball. -/
def AtModels (T : Op d) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ φ : ℕ → ℕ, StrictMono φ →
    ∀ i : (n : ℕ) → Fin (A.P (φ n)).n, (∀ n, δ ≤ (A.P (φ n)).scale (i n)) →
    ∀ z : ℕ → Euc d, (∀ n, z n ∈ A.core (φ n) (i n)) →
    ∀ a ∈ closure U, Model U A.f T a → Tendsto (fun n => A.back (φ n) (z n)) atTop (𝓝 a) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => A.relative (φ (ψ n)) (i (ψ n))) atTop (𝓝 0)

theorem models (ht : Tendsto (fun j => (x j).reverseMap) atTop (𝓝 T))
    (hl : Tendsto (fun j => (x j).ratio 1) atTop atTop ∨ U = ball d)
    (hw : A.AtModels T) :
    A.LocalLimit {a | ¬ RegularAt U A.f T a} := by
  intro δ hd φ hφ i hi z hz a ha hr h
  exact hw δ hd φ hφ i hi z hz a ha (model A.defines ha (not_not.mp hr) ht hl) h

end Atlas

/-- Two outstanding local estimates, after a common inverse-map limit.
No cover, geometric discard or summability premise occurs here. -/
def ModelEstimates (d : ℕ) : Prop :=
  ∀ (x : ℕ → Test d) (U : Domain d) (A : Atlas x U) (T : Op d),
    Tendsto (fun j => (x j).reverseMap) atTop (𝓝 T) →
    Tendsto (fun j => (x j).freq) atTop atTop →
    (Tendsto (fun j => (x j).ratio 1) atTop atTop ∨ U = ball d) →
      A.Rough ∧ A.AtModels T

theorem ModelEstimates.waves (h : ModelEstimates d) (sard : Sard d) : LocalWaves d := by
  intro x U A hk ha
  obtain ⟨φ,T,hφ,hT⟩ := reverse_limit x
  have ha' := ha.imp_left (fun t => t.comp hφ.tendsto_atTop)
  obtain ⟨hr,hw⟩ := h _ U (A.comp hφ) T hT (hk.comp hφ.tendsto_atTop) ha'
  exact ⟨φ,hφ,hr,_,regular_ae sard A.limit.smooth A.defines T,(A.comp hφ).models hT ha' hw⟩

theorem ModelEstimates.patches (h : ModelEstimates d) (sard : Sard d) : LocalPatches d :=
  (h.waves sard).patches

end Stacks.Stretch
