-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketGuard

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

variable {M : ℕ} {P : ℕ → Body d M} {Q : ℕ → ℝ} {c : Euc d} {δ A : ℝ}

variable {V : ℕ → Euc d → ℝ} {r : ℕ → ℝ}

structure Focus (r : ℕ → ℝ) (V : ℕ → Euc d → ℝ) : Prop where
  pos : ∀ n, 0 < r n
  small : Tendsto r atTop (𝓝 0)
  test : ∀ n, V n ∈ testFunctions univ
  support : ∀ n, tsupport (V n) ⊆ closedBall 0 (r n)
  norm : ∀ n, (∫ x, V n x ^ 2) = 1

theorem Focus.mass (H : Focus r V) (c : Euc d) (n : ℕ) :
    (∫ x, spot c (V n) x ^ 2) = 1 :=
  (integral_sub_right_eq_self (fun x => V n x ^ 2) c).trans (H.norm n)

theorem Landing.smaller {B : Body d M} {l : ℝ} {N : ℕ} {F : ℤ → Place d}
    (H : Landing B δ c w l N F) {ρ : ℝ} (hr : ρ ≤ δ) : Landing B ρ c w l N F where
  origin := H.origin
  fits k hk := (closedBall_subset_closedBall hr).trans (H.fits k hk)
  pass k hk := by
    obtain ⟨i,m,hp,hm,ht⟩ := H.pass k hk
    exact ⟨i,m,hp,hr.trans hm,ht⟩
  plus := by linarith [H.plus]
  minus := by linarith [H.minus]
  clear k hk := by linarith [H.clear k hk]

theorem Route.smaller (H : Route P c w δ a) {ρ : ℝ} (hp : 0 < ρ) (hr : ρ ≤ δ) :
    Route P c w ρ a := by
  obtain ⟨B,hB,hb,ht⟩ := H.travel
  refine ⟨hp,B,by linarith,hb.mono fun j hj =>
    (closedBall_subset_closedBall (add_le_add_left hr _)).trans hj,?_⟩
  filter_upwards [ht] with t h hh hl
  obtain ⟨N,l,he,hg⟩ := h hh hl
  exact ⟨N,l,he,hg.mono fun j hj => hj.imp fun F hf => hf.smaller hr⟩

structure Inside (P : ℕ → Body d M) (c : Euc d) (a : ℝ) : Prop where
  openBall : ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop,
    closedBall c (A+Real.sqrt d*A) ⊆ (P j).region
  paths : ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere, ∃ δ, Route P c ω.val δ a

def Shortenable (f : ℝ → ℝ) (a : ℝ) :=
  ∀ A : ℝ, 0 < A → ∃ (g : ℝ → ℝ) (b : ℝ), Guard f a g b ∧ 2*π*b < A

theorem short_guard (B : Band) {T : ℝ} (hT : 0 < T) :
    Shortenable (B.guardProfile T) (B.R*T) := by
  intro A hA
  let b := min T (A/(4*π*B.R))
  have hp := B.pos
  have hb : 0 < b := by unfold b;positivity
  have he : b ≤ T := min_le_left _ _
  have h := (le_div_iff₀ (by positivity : 0 < 4*π*B.R)).mp
    (show b ≤ A/(4*π*B.R) from min_le_right _ _)
  refine ⟨_,_,⟨B.guard_profile hT,B.guard_profile hb,fun s => ?_⟩,by linarith⟩
  unfold guardProfile
  rw [abs_of_nonneg (B.K.guard_nonneg _)]
  linarith [B.guard_smaller hb he s,B.K.guard_nonneg (b*s)]

theorem short_tail (B : Band) {t T : ℝ} (ht : 0 < t) (hT : t ≤ T) :
    Shortenable (B.tailProfile t T) (B.R*T) := by
  intro A hA
  let b := min t (A/(4*π*B.R))
  have hp := B.pos
  have hb : 0 < b := by unfold b;positivity
  have he : b ≤ t := min_le_left _ _
  have h := (le_div_iff₀ (by positivity : 0 < 4*π*B.R)).mp
    (show b ≤ A/(4*π*B.R) from min_le_right _ _)
  refine ⟨_,_,⟨B.tail_profile ht hT,B.guard_profile hb,fun s =>
    (B.tails_le ht hT s).trans (mul_le_mul_of_nonneg_left (B.guard_smaller hb he s) zero_le_two)⟩,
    by linarith⟩

end Stacks.Packets
