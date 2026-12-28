-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroVisible

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Billiard Metric
open scoped ContDiff RealInnerProductSpace FourierTransform
namespace Stacks.Micro
variable {d : ℕ} {E : Set (Euc d)} {r : ℝ}

variable {A : ℕ → ℝ} {μ : Measure (Phase d)} {ν : Measure (Impact d)}
    {P : ℕ → (ℝ → ℝ) → ℝ → ℝ}

variable {F : MovingFrame d} {C : ℝ} {R : ℕ → ℝ} {g q : ℕ → ℝ → Euc d → ℂ}
  {mix : (Phase d → ℝ) → ℝ} {Q : ℕ → (ℝ → ℝ) → ℝ → ℝ}

/-- Hermitian pairing with a time-space cutoff on the source input.
The functional acts on the localized source in fixed coordinates. -/
def MixedLimit (F : MovingFrame d) (q : ℕ → ℝ → Euc d → ℂ) (φ : ℕ → ℕ)
    (mix : (Phase d → ℝ) → ℝ) :=
  ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ χ : ℝ × Euc d → ℝ, Weight χ →
    (∀ z ∈ tsupport f, ∀ᶠ p in 𝓝 (z.1.1,z.1.2.1), χ p = 1) →
    ∃ L : ℕ → (ℝ → Euc d → ℂ) → ℝ, (∀ j, L j 0 = 0) ∧
      Tendsto (fun j => L j (fun t x => (χ (t,x):ℂ)*q (φ j) t (F.e (φ j) x))) atTop (𝓝 (mix f))

theorem MixedLimit.localize {φ : ℕ → ℕ} (h : MixedLimit F q φ mix) (hφ : StrictMono φ) :
    LocalMix F q mix := by
  intro a ha f hd hf he
  let K := (fun z : Phase d => (z.1.1,z.1.2.1)) '' tsupport f
  let U := {z : ℝ × Euc d | ‖z.2‖ < a}
  have hk : IsCompact K := hf.isCompact.image (by fun_prop)
  have hu : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  have hi : K ⊆ U := by rintro _ ⟨z,hz,rfl⟩;exact he z hz
  obtain ⟨V,hv,hv₀,hv₁,hc⟩ := exists_open_between_and_isCompact_closure hk hu hi
  obtain ⟨χ,hχ,h₁,h₂⟩ := make_weight hc hu hv₁
  obtain ⟨L,hL,hg⟩ := h f hd hf χ hχ (fun z hz => by
    filter_upwards [hv.mem_nhds (hv₀ (mem_image_of_mem _ hz))] with p hp
    exact h₁ p (subset_closure hp))
  refine tendsto_nhds_unique hg (tendsto_const_nhds.congr' ?_)
  filter_upwards [hφ.tendsto_atTop.eventually ha] with j hj
  have hzero : (fun t x => (χ (t,x):ℂ)*q (φ j) t (F.e (φ j) x)) = 0 := by
    funext t x
    by_cases hx : χ (t,x) = 0
    · simp [hx]
    have ht : (t,x) ∈ tsupport χ := subset_tsupport χ hx
    have hmem : (t,x) ∈ U := h₂ ht
    change ‖x‖ < a at hmem
    rw [hj x hmem t,mul_zero]
    rfl
  simp only [hzero,hL]

def Samples (P Q : ℕ → (ℝ → ℝ) → ℝ → ℝ) (d : ℕ) (r C : ℝ) :=
  (∀ ψ : ℝ → ℝ, Weight ψ → ∀ u b : ℝ, 0 < b → ∀ᶠ j in atTop,
    IntegrableOn (P j ψ) (ball u b)) ∧
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop, ∃ (D : Set (Euc d)) (A : ℝ) (_ : 1 ≤ A)
      (W : Expansion D r A C) (T : TracePair W M),
      P j = W.temporalMajorant ∧ Q j = T.power

theorem WeakData.fromSamples (h : WeakData E μ ν Q mix) (hs : Samples P Q d r C) :
    WeakData E μ ν P mix := by
  obtain ⟨hi,M,hm,he⟩ := hs
  exact ⟨h.finite,h.wallFinite,h.base,h.tests,
    fun _ hz => (h.timeInterior _ hz).compare hm he hi,
    fun _ hz => (h.timeWall _ hz).compare hm he hi,h.lift,h.transport⟩

end Stacks.Micro
