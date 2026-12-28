-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolySequence
public import Stacks.RegularPlanes

@[expose] public noncomputable section
open Drum Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Stacks.Polytope
variable {d M : ℕ} {P : ℕ → Body d M} {k : ℕ → ℝ}

theorem RegularRestrictions.shift {G : Planes d M} {D : Directions d M} {T : Bounded.Op d}
    {a : Euc d} (h : RegularRestrictions G D T a) (w : Euc d) :
    RegularRestrictions G D T (a + T w) := by
  obtain ⟨⟨u,hu⟩,h₁,h₂⟩ := h
  refine ⟨⟨u-w,?_⟩,fun i z hz => h₁ i (w+z) ?_,fun i j z hz hw =>
    h₂ i j (w+z) ?_ ?_⟩
  · rwa [map_sub,add_assoc,add_sub_cancel]
  · rwa [map_add,← add_assoc]
  · rwa [map_add,← add_assoc]
  · rwa [map_add,← add_assoc]

namespace Sequence
variable (S : Sequence P k)

def bad : Set (Euc d) :=
  {a | ¬ ((∃ v, a + S.T v ∈ closure (cell S.G)) → RegularRestrictions S.G S.L S.T a)}

theorem bad_null : volume S.bad = 0 := ae_iff.mp (restrictions S.G S.L S.T S.unit)

/-- The reference point need not lie inside the polytope. In the limit
its affine fiber contains the limiting center. Hence transversality at
the reference point implies transversality at the center. -/
theorem retained {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {i : (n : ℕ) → Fin (S.Q (φ n)).net.n} {a : Euc d} {O : Set (Euc d)}
    (ho : IsOpen O) (hs : S.bad ⊆ O)
    (hi : ∀ n, i n ∉ (S.Q (φ n)).discard O)
    (ha : Tendsto (fun n => S.center (φ n) (i n)) atTop (𝓝 a)) :
    RegularRestrictions S.G S.L S.T a := by
  choose z hz hv using fun n => (S.Q (φ n)).witness (hi n)
  choose w hw he using fun n => (S.Q (φ n)).offset (S.high _) (hz n)
  obtain ⟨u,_,ψ,hψ,h⟩ := (isCompact_closedBall (0 : Euc d) S.R).tendsto_subseq
    (x := w) (fun n => by rw [Metric.mem_closedBall,dist_zero_right]; exact hw n)
  have hc := S.center_limit hφ i ha
  have ht : Tendsto (fun n => (S.Q (φ (ψ n))).H.origin (z (ψ n))) atTop (𝓝 (a - S.T u)) := by
    refine ((ha.comp hψ.tendsto_atTop).sub
      (Boxes.evaluate (S.reverse.comp (hφ.comp hψ).tendsto_atTop) h)).congr' ?_
    exact Eventually.of_forall fun n => sub_eq_iff_eq_add.mpr (he (ψ n))
  have hm : a - S.T u ∉ O :=
    ho.isClosed_compl.mem_of_tendsto ht (Eventually.of_forall fun n => hv (ψ n))
  have hr : RegularRestrictions S.G S.L S.T (a - S.T u) := by
    have hn : a - S.T u ∉ S.bad := fun h => hm (hs h)
    exact not_not.mp hn ⟨u,by rwa [sub_add_cancel]⟩
  simpa only [sub_add_cancel] using hr.shift u

/-- Ratio on the local wavelength scale. -/
def relative (j) (i : Fin (S.Q j).net.n) :=
  (S.patches j).error i / (k j * (S.patches j).g i)^(d-1)

theorem relative_le (j) (i : Fin (S.Q j).net.n) (b : ℝ) :
    |S.relative j i| ≤ b ↔ |(S.patches j).error i| ≤ b * k j^(d-1) * (S.patches j).g i^(d-1) := by
  have hp := pow_pos (mul_pos (S.Q j).H.k_pos ((S.patches j).positive i)) (d-1)
  rw [relative,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_pow,mul_assoc]

def Rough : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ i, |S.relative j i| ≤ A

def Refined : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ φ : ℕ → ℕ, StrictMono φ →
    ∀ i : (n : ℕ) → Fin (S.Q (φ n)).net.n,
    (∀ n, δ * (P (φ n)).inradius < (S.patches (φ n)).g (i n)) →
    ∀ a ∈ closure (cell S.G), RegularRestrictions S.G S.L S.T a →
    Tendsto (fun n => S.center (φ n) (i n)) atTop (𝓝 a) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => S.relative (φ (ψ n)) (i (ψ n))) atTop (𝓝 0)

theorem uniform (h : S.Refined) {O : Set (Euc d)} (ho : IsOpen O) (hs : S.bad ⊆ O)
    {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) :
    ∀ᶠ j in atTop, ∀ i, δ * (P j).inradius < (S.patches j).g i →
      i ∉ (S.Q j).discard O → |S.relative j i| ≤ η := by
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hbad
  choose i hi hout hf using hbad
  obtain ⟨a,ψ,hψ,ha⟩ := S.center_subseq i
  let l := fun n => i (ψ n)
  have hr := S.retained (i := l) (hφ.comp hψ) ho hs (fun n => hout (ψ n)) ha
  obtain ⟨ξ,_,hl⟩ := h δ hd _ (hφ.comp hψ) l (fun n => hi (ψ n)) a
    (S.center_limit (hφ.comp hψ) l ha) hr ha
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hl η he).exists
  rw [Real.dist_eq,sub_zero] at hn
  exact (hf (ψ (ξ n))).not_ge hn.le

end Sequence
end Stacks.Polytope
