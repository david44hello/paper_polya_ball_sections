-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Direction
public import Stacks.Iso

@[expose] public noncomputable section
open MeasureTheory Real Drum Set
namespace Stacks.Moment

/-- The directional translation estimate still needed on an individual
factor. The factor scale in ceB is (q+2)/12. -/
def Translation : Prop :=
  ∀ (B : Domain), 2 ≤ B.dim → ∀ e : Euc B.dim, ‖e‖ = 1 → B.sectionPerimeter e ≠ ⊤ →
    ∀ r : ℝ, 0 < r → ceB B.carrier e r ≤
      (1/2:ℝ) * r * √(((B.dim:ℝ)+2)/12) * (B.sectionPerimeter e).toReal

theorem ceB_nonneg {q : ℕ} (S : Set (Euc q)) (e : Euc q) (r : ℝ) : 0 ≤ ceB S e r := by
  apply integral_nonneg
  intro ξ
  unfold ceK
  dsimp
  positivity

theorem unit_direction {U A B : Domain} (hs : U.Splits A B) (hq : 2 ≤ B.dim) {e : Euc B.dim}
    (he : ‖e‖ = 1) {C : ℝ} (hc : ∀ l : ℝ, 0 < l → ceB B.carrier e (convert A B.dim * l) ≤ C*l) :
    1 - U.relative 1 ≤ 1 - x A B.dim + C * (R A B.dim * a A B.dim) / B.size := by
  let Y := fun l => ceB B.carrier e (convert A B.dim * l)
  have h0 := separated_error A (Separation.separated (Regroup.splits_symm hs)) Y
    fun _ ht => fixed_bound A B hq he ht
  have h1 := mu_affine A hq Y 0 C 0 (fun _ _ => ceB_nonneg _ _ _)
    (fun l hl => by simpa only [zero_add,zero_mul,add_zero] using hc l hl)
  simp only [zero_mul,zero_add,add_zero] at h1
  exact h0.trans (add_le_add (M_zero A hq) (div_le_div_of_nonneg_right h1 B.size_pos.le))

theorem convert_identity (A : Domain) (q : ℕ) :
    convert A q * √(((q:ℝ)+2)/12) = √((q:ℝ)/(q-1)) * √(d A q/12) := by
  have := dim_pos A q
  rw [convert, Real.sqrt_div (by positivity : 0 ≤ d A q/12), mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

theorem axis_from_translation (ht : Translation) : Domain.AxisEstimate := by
  intro U A B hs hq e he hf k hk
  let A' := Half.dilated A hk
  let B' := Half.dilated B hk
  let U' := Half.dilated U hk
  let q := B.dim
  let d₀ := (U.dim:ℝ)
  let P := (B.sectionPerimeter e).toReal
  let C := k^q * (1/2:ℝ) * √((q:ℝ)/(q-1)) * (√(d A' q/12)/k) * P
  have hd : d A' q = d₀ := by
    change (A.dim:ℝ) + B.dim = U.dim
    rw [hs.1, Nat.cast_add]
  have hd0 := dim_pos A' q
  have hdim : 2 ≤ q := hq
  have hc (l : ℝ) (hl : 0 < l) : ceB B'.carrier e (convert A' q * l) ≤ C*l := by
    change ceB (dilateSet k B.carrier) e _ ≤ _
    rw [ceB_scale _ _ _ hk]
    have hpos := convert_pos A' hdim
    apply (mul_le_mul_of_nonneg_left (ht B hq e he hf _ (div_pos (mul_pos hpos hl) hk))
      (pow_pos hk q).le).trans_eq
    change k^q * (1/2 * (convert A' q * l / k) * √(((q:ℝ)+2)/12) * P) = _
    unfold C
    rw [show 1/2 * (convert A' q * l / k) * √(((q:ℝ)+2)/12) =
          (convert A' q * √(((q:ℝ)+2)/12)) * l / (2*k) by ring,
        convert_identity]
    ring
  have hu := unit_direction (A := A') (B := B') (U := U') (e := e)
    (Half.dilated_splits hs hk) hq he hc
  have hs' : d A' q/12/k^2 = U.time k := by rw [hd, div_div]; rfl
  have hx : x A' q = A.fraction (U.time k) := by
    unfold x
    rw [Half.dilated_fraction _ hk (by positivity), hs']
  have hsize : B'.size = k^q * B.size := vol_dilateSet hk _
  have hroot : √(d A' q / 12) / k = √(U.time k) := by
    rw [← hs', Real.sqrt_div (by positivity : 0 ≤ d A' q/12), Real.sqrt_sq hk.le]
  refine ⟨a A' q,?_,?_⟩
  · rcases hdim.eq_or_lt with heq | hbig
    · exact .inl ⟨heq.symm,by rw [← heq]; exact (moments_two A').1⟩
    exact .inr ⟨hbig,(moments_ge_three A' hbig).1⟩
  · dsimp only
    rw [← Half.dilated_relative U hk]
    apply hu.trans_eq
    · change 1 - x A' q + C * (R A' q * a A' q) / B'.size = _
      unfold C
      rw [hsize,R,hroot,hx,hd]
      have hb := B.size_pos
      dsimp only [P, q, d₀]
      field_simp

end Stacks.Moment
