-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.LocalSmall

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace Stacks.Stretch.Atlas
variable {d : ℕ} {x : ℕ → Test d} {U : Domain d} (A : Atlas x U)

/-- Only sequences with diverging local frequency can violate the rough estimate. -/
def Large : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ i : (n : ℕ) → Fin (A.P (φ n)).n,
    Tendsto (fun n => (x (φ n)).k * (A.grid (φ n)).frame.radius (i n)) atTop atTop →
      ∃ C : ℝ, ∃ᶠ n in atTop, |A.relative (φ n) (i n)| ≤ C

theorem rough (h : A.Large) : A.Rough := by
  by_contra hn
  unfold Rough at hn
  push Not at hn
  have he : ∀ n : ℕ, ∃ᶠ j in atTop, ∃ i, (n:ℝ) + 1 < |A.relative j i| :=
    fun n => hn _ (by positivity)
  have hex (n t : ℕ) : ∃ j, t < j ∧ ∃ i, (n:ℝ) + 1 < |A.relative j i| :=
    ((he n).and_eventually (eventually_gt_atTop t)).exists.imp fun _ h => h.symm
  choose g hg i hi using hex
  let φ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (g 0 0) (fun n j => g (n+1) j)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => hg (n+1) _
  have hb (n : ℕ) : ∃ l, (n:ℝ) + 1 < |A.relative (φ n) l| := by
    cases n with
    | zero => exact ⟨_,hi 0 0⟩
    | succ n => exact ⟨_,hi (n+1) (φ n)⟩
  choose l hl using hb
  have htop : Tendsto (fun n => |A.relative (φ n) (l n)|) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
      (fun n => (lt_add_one _).le.trans (hl n).le) tendsto_natCast_atTop_atTop
  have hfreq : Tendsto (fun n => (x (φ n)).k * (A.grid (φ n)).frame.radius (l n)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [htop.eventually_gt_atTop
      (LocalCount.cost d b (unitBallVol (d-1) * LocalCount.unitWall (d-1)))] with n hn
    exact le_of_not_gt fun hv => hn.not_ge ((A.grid _).small_error _ hv.le)
  obtain ⟨C,hC⟩ := h φ hφ l hfreq
  exact hC (htop.eventually_gt_atTop C |>.mono fun _ h => h.not_ge)

end Stacks.Stretch.Atlas

namespace Stacks.Polytope.Sequence
variable {d M : ℕ} {P : ℕ → Body d M} {k : ℕ → ℝ} (S : Sequence P k)

/-- The wavelength-floor case is covered by the unrestricted local spectral
estimate. Only cutoffs with a free or planar margin remain. -/
def Flat : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ i,
    (∃ l : Fin M, ∀ z ∈ Metric.ball ((S.Q j).net.c i)
      (6 * (S.Q j).H.radii ((S.Q j).net.c i)),
        z ∈ (P j).region ↔ ⟪(S.Q j).H.walls l,(S.Q j).H.origin z⟫ < 1) →
    |S.relative j i| ≤ A

theorem rough (h : S.Flat) : S.Rough := by
  obtain ⟨A,hA,ha⟩ := h
  let B := LocalCount.cost d 1 (M * unitBallVol (d-1))
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ha] with j hj
  intro i
  rcases le_or_gt (k j * (S.patches j).g i) 1 with hle | hgt
  · exact ((S.Q j).small_error i hle).trans (le_max_right _ _)
  have hk := (S.Q j).H.k_pos
  have hs : (k j)⁻¹ < (S.patches j).g i := by
    rw [inv_lt_iff_one_lt_mul₀ hk,mul_comm]
    exact hgt
  exact (hj i ((S.Q j).flat hs)).trans (le_max_left _ _)

end Stacks.Polytope.Sequence
