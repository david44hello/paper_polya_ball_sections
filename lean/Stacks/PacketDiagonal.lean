-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketInteriorLimit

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

variable (T : ∀ j, Patch.Spectrum (P j).region (Q j))


def normalized (f : ℝ → ℝ) (q : ℝ) (x : Euc d) :=
  S.diagonalTest 1 (edges f q) x / q^(d-1)

def coefficient (d : ℕ) (f : ℝ → ℝ) :=
  (2*π)⁻¹ ^ d * ∫ _ω : Direction d, (∫ s, f s) ∂(volume : Measure (Euc d)).toSphere

theorem normalized_off (f : ℝ → ℝ) (q : ℝ) {x : Euc d} (hx : x ∉ D) :
    normalized S f q x = 0 := by
  simp [normalized,diagonalTest,fun j => S.basis.off j x hx]

theorem normalized_int (hf : Profile f a) (q : ℝ) : Integrable (normalized S f q) := by
  let G := fun j x => edges f q (root D j) * S.φ j x ^ 2
  have hi j : Integrable (G j) := (S.basis.rep j).lp.integrable_sq.const_mul _
  have hh j : (∫ x, ‖G j x‖) = |edges f q (root D j)| := by
    simp only [G,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (S.φ j _)),
      integral_const_mul,show (∫ x, S.φ j x ^ 2) = 1 from
        (S.basis.rep j).mass_eq.trans (S.basis.unit j),mul_one]
  have hs : Summable (fun j => ∫ x, ‖G j x‖) := by
    simp_rw [hh]
    exact (scalar_sum S (hf.test _) (hf.edge_rapid _)).abs
  have hu : Integrable (fun x => ∑' j, G j x) := by
    refine ⟨.tsum (fun j => (hi j).1),?_⟩
    have hm j : AEMeasurable (fun x => ‖G j x‖ₑ) volume := (hi j).1.eNorm
    refine lt_of_le_of_lt (lintegral_mono fun x => eNorm_tsum_le_tsum_eNorm) ?_
    rw [lintegral_tsum hm]
    simp_rw [← fun j => ofReal_integral_norm_eq_lintegral_eNorm (hi j)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg fun x => norm_nonneg _) hs]
    exact ENNReal.ofReal_lt_top
  unfold normalized diagonalTest
  simp only [one_mul]
  exact hu.div_const _

theorem localized (hv : v ∈ testFunctions univ) (hf : Profile f a) (hq : 0 < q) :
    (∫ x, v x ^ 2 * normalized S f q x) =
      (2*π)⁻¹ ^ d * ∫ ω, bundle S v f q ω ∂(volume : Measure (Euc d)).toSphere := by
  obtain ⟨C,hC⟩ := hv.2.1.exists_bound_of_continuous hv.1.continuous
  have hb (x) : v x^2 ≤ C^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  let G := fun j x => edges f q (root D j) * (v x ^ 2 * S.φ j x ^ 2)
  have hi j : Integrable (G j) := by
    apply Integrable.const_mul
    exact (S.basis.rep j).lp.integrable_sq.bdd_mul (c := C^2)
      (hv.1.continuous.pow 2).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)];exact hb x)
  have hs : Summable (fun j => ∫ x, ‖G j x‖) := by
    have he j x : ‖G j x‖ = |edges f q (root D j)| * (v x ^ 2 * S.φ j x ^ 2) := by
      unfold G
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg (v x)) (sq_nonneg (S.φ j x)))]
    simp_rw [he,integral_const_mul]
    exact Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (S.atom_pos v j))
      (fun j => mul_le_mul_of_nonneg_left
        (intensity_plancherel_of_bounded S hv.1.continuous hC j).2.2 (abs_nonneg _))
      ((scalar_sum S (hf.test q) (hf.edge_rapid q)).abs.mul_right (C^2))
  rw [← (bundle_trace S hv hf hq).2]
  unfold normalized diagonalTest
  simp only [one_mul,← mul_div_assoc,integral_div]
  congr 1
  refine Eq.trans ?_ ((integral_tsum_of_summable_integral_norm hi hs).symm.trans ?_)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [← tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm _ _ _
  exact tsum_congr fun j => integral_const_mul _ _

end Stacks.Packets
