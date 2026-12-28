-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Means
public import Drum.Proofs.Scale
public import Stacks.StretchSpectral

@[expose] public section

noncomputable section
namespace Stacks.Profile

open Drum MeasureTheory Filter Stretch

variable {d m p : ℕ} {U : Stretch.Domain m} {k : ℝ}

/-- The unit ball normalization, including the zero-dimensional convention. -/
theorem unitBallVol_gamma (d : ℕ) :
    unitBallVol d = (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · rw [unitBallVol, volume_euclideanSpace_eq_dirac]
    simp [Real.Gamma_one]
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [unitBallVol, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]

theorem c_eq_weylConst (d : ℕ) : c d = weylConst 0 d := by
  have hpow : (4 * Real.pi) ^ ((d : ℝ) / 2) * (Real.sqrt Real.pi) ^ d =
      (2 * Real.pi) ^ d := by
    rw [show (d : ℝ) / 2 = 1 / 2 * d by ring,
      Real.rpow_mul_natCast (by positivity : 0 ≤ 4 * Real.pi), ← Real.sqrt_eq_rpow,
      ← mul_pow, ← Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
      show 4 * Real.pi * Real.pi = (2 * Real.pi) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [c, unitBallVol_gamma, weylConst, add_zero, Real.Gamma_one,
    add_comm (1 : ℝ) _, ← hpow]
  have hg := Real.Gamma_pos_of_pos (show 0 < (d : ℝ) / 2 + 1 by positivity)
  field_simp

/-- Composing the longitudinal volume factor with the transverse
Riesz coefficient cancels the intermediate Gamma factor. -/
theorem weyl_compose (p m : ℕ) :
    weylConst 0 p * weylConst ((p : ℝ) / 2) m = weylConst 0 (p + m) := by
  have hg := Real.Gamma_pos_of_pos (show 0 < 1 + (p : ℝ) / 2 by positivity)
  have hb : (0 : ℝ) < 4 * Real.pi := by positivity
  unfold weylConst
  rw [Nat.cast_add, add_div, Real.rpow_add hb, add_zero, Real.Gamma_one, ← add_assoc]
  field_simp

theorem c_compose (m p : ℕ) :
    c p * weylConst ((p : ℝ) / 2) m = c (m + p) := by
  rw [c_eq_weylConst, weyl_compose, Nat.add_comm p m, c_eq_weylConst]

/-- The section deficit controls the loss at the total dimension's time
scale. This comparison works even for unbounded finite-volume sections. -/
theorem section_gap (A : Stacks.Domain) (hp : 2 ≤ p) (hk : 0 < k) :
    c (A.dim + p) * k ^ (A.dim + p) * A.loss (timeScale A.dim ((p : ℝ) / 2) k) ≤
      phase (A.dim + p) A.carrier k - sectionSum p A.carrier k := by
  have hγ : 1 ≤ (p : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
    exact_mod_cast hp
  have h := (A.means hk hγ zero_lt_one).1
  have he : (A.dim : ℝ) + 2 * ((p : ℝ) / 2) = ↑(A.dim + p) := by push_cast; ring
  rw [Stacks.Domain.meanDeficit, he, Real.rpow_natCast] at h
  have hc := weylConst_pos (zero_le_one.trans hγ) A.dim
  have hs := (div_le_iff₀ (mul_pos hc (pow_pos hk _))).mp (le_sub_comm.mp h)
  rw [phase, sectionSum, ← c_compose]
  unfold Stacks.Domain.size at hs
  linarith only [mul_le_mul_of_nonneg_left hs (c_pos p).le]

/-- Strict section comparison for an actual Dirichlet spectrum. -/
theorem strict_many (hm : 0 < m) (hp : 2 ≤ p) (hu : IsBoundedPosOpen U) (hk : 0 < k) :
    sectionSum p U k < phase (m + p) U k := by
  let A : Stacks.Domain := ⟨m, hm, U, hu.isFiniteVolOpen⟩
  have hl := A.loss_positive (timeScale_pos A.hd
    (by positivity : 0 ≤ (p : ℝ) / 2) hk)
  exact sub_pos.mp ((mul_pos (mul_pos (c_pos _) (pow_pos hk _)) hl).trans_le
    (section_gap A hp hk))

variable {V : Stretch.Domain d} {C : Family d}

/-- Integrate the strict section inequality over the nonempty fibers. -/
theorem many_profiles (hv : IsBoundedPosOpen V) : PositiveProfiles V 2 := by
  intro F hp k hk hi
  apply F.positive_of_sections hv hk hi
  exact Eventually.of_forall fun y hy => by
    simpa only [F.dim, Frame.density] using strict_many F.hm hp (F.fiber_domain hv hy) hk

/-- Only the case of exactly one long axis needs a separate argument. -/
theorem one_or_many (hv : IsBoundedPosOpen V)
    (one : ∀ F : Frame d, F.p = 1 → ∀ k : ℝ, 0 < k →
      Integrable (F.density V k) → 0 < F.profile V k) : PositiveProfiles V 1 := by
  intro F hp k hk hi
  rcases hp.eq_or_lt with he | he
  · exact one F he.symm k hk hi
  · exact many_profiles hv F he k hk hi

theorem count_profiles (hv : IsBoundedPosOpen V)
    (hc : ∀ F : Frame d, F.p = 1 → ∀ y, (F.fiber V y).Nonempty → Polya (F.fiber V y)) :
    PositiveProfiles V 1 := by
  apply one_or_many hv
  intro F hp k hk hi
  have he : F.m + 1 = d := hp ▸ F.dim
  apply F.positive_of_sections hv hk hi
  apply Eventually.of_forall
  intro y hy
  unfold Frame.density
  rw [hp]
  simpa only [he] using strict_half (F.fiber_domain hv hy)
    (discrete F.hm) (positive_spectrum F.hm) (slice_constant F.hm) (hc F hp y hy) hk

/-- Theorem A1.1 (1) under the slab, patch and box estimates. -/
theorem theorem_A1_1_two_long (hd : 3 ≤ d) (hc : CompactFamily C)
    (s : Slab d) (tr : LocalPatches d) (box : SplitBoxes d) : Main C 2 :=
  main_of_profiles s tr.traces box.limits hc (by decide) hd
    fun _ hv => many_profiles (hc.2.1 _ hv).1

/-- Theorem A1.1 (2). Only the single long axis uses the planar convex count. -/
theorem theorem_A1_1_convex {C : Family 3} (hc : CompactFamily C) (cv : ConvexFamily C)
    (s : Slab 3) (tr : LocalPatches 3) (box : SplitBoxes 3) (tw : PlanarCount) :
    Main C 1 := by
  apply main_of_profiles s tr.traces box.limits hc le_rfl (by decide)
  intro V hv
  have hu := (hc.2.1 _ hv).1
  refine count_profiles hu ?_
  intro F hp y hy
  have hm : F.m = 2 := by have := F.dim; omega
  have ha : ∀ W : Stretch.Domain F.m, IsBoundedPosOpen W → Convex ℝ W → Polya W := by
    rw [hm]; exact tw
  exact ha _ (F.fiber_domain hu hy) (F.fiber_convex (cv _ hv) y)

/-- The forward implication uses face limits only for one long axis. -/
theorem uniform_of_half (hd : 2 ≤ d) (s : Slab d) (tr : LocalPatches d)
    (box : SplitBoxes d) (hf : Faces d) (ho : HalfOrder d) : UniformConvex d := by
  intro C hc cv
  apply main_of_profiles s tr.traces box.limits hc le_rfl hd
  intro V hv
  have hu := hc.2.1 _ hv
  exact one_or_many hu.1 fun F hp _ hk hi =>
    ho.positive hf (discrete (by omega)) hu (cv _ hv) F hp hk hi

/-- Theorem A1.4. The converse uses the smooth product comparison. -/
theorem theorem_A1_4 (hd : 2 ≤ d) (s : Slab d) (tr : LocalPatches d) (box : SplitBoxes d)
    (hf : Faces d) (P : Products d) :
    (HalfOrder d ↔ FixedConvex d) ∧ (FixedConvex d ↔ UniformConvex d) := by
  have a := uniform_of_half hd s tr box hf
  have b : FixedConvex d → HalfOrder d := fun ht => ht.half hd P (discrete (by omega))
  exact ⟨⟨fun ho => (a ho).fixed, b⟩, ⟨fun ht => a (b ht), UniformConvex.fixed⟩⟩

end Stacks.Profile
end
