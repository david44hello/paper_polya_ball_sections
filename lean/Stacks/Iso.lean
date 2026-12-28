-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.Thin
public import Stacks.IsoCoarea
public import Stacks.IsoLine

@[expose] public section

noncomputable section

open Drum MeasureTheory Set Real
open scoped ENNReal ContDiff

namespace Stacks.Iso

/-- Sharp Euclidean isoperimetry for measurable sets of finite perimeter
and finite positive volume. No regularity of the boundary is required.
Section B8 needs this input only for dimensions at least two. -/
def EuclideanIsoperimetry (d : ℕ) : Prop :=
  ∀ S : Set (Euc d), MeasurableSet S →
    0 < volume S → volume S < ⊤ → Domain.perimeter S < ⊤ →
    ENNReal.ofReal ((d : ℝ) * unitBallVol d ^ (1 / (d : ℝ)) *
      vol S ^ (1 - 1 / (d : ℝ))) ≤ Domain.perimeter S

/-- The set inequality for positive layers in every dimension. The
one-dimensional exponent is zero, so only use it for nonempty sets. -/
theorem open_perimeter {d : ℕ} (hiso : 2 ≤ d → EuclideanIsoperimetry d) (hd : 1 ≤ d)
    {S : Set (Euc d)} (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hp : 0 < volume S) (hf : volume S < ⊤) :
    ENNReal.ofReal ((d : ℝ) * unitBallVol d ^ (1 / (d : ℝ)) *
      vol S ^ (1 - 1 / (d : ℝ))) ≤ Domain.perimeter S := by
  rcases eq_or_lt_of_le hd with h | h
  · subst d
    have hne := nonempty_of_measure_ne_zero hp.ne'
    simpa [unitBallVol_line] using line_perimeter ho hb hne
  rcases eq_or_lt_of_le (le_top : Domain.perimeter S ≤ ⊤) with he | he
  · rw [he]
    exact le_top
  exact hiso h S ho.measurableSet hp hf he

variable {A : Domain} {f : Euc A.dim → ℝ}

/-- The family defining the Cheeger infimum contains a bump supported
in a closed ball inside the open set. -/
theorem exists_test (A : Domain) : ∃ f ∈ testFunctions A.carrier, f ≠ 0 := by
  obtain ⟨x, hx⟩ := A.inhabited_set
  obtain ⟨r, hr, hrA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (A.good.1.mem_nhds hx)
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport, ?_⟩, ?_⟩
  · rw [b.tsupport_eq]
    exact hrA
  · intro h
    have hb : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    exact one_ne_zero (hb.symm.trans (congrFun h x))

/-- Comparing each nonzero layer volume with the volume of the domain
costs just the inverse volume radius. -/
theorem compare_powers {v : ℝ} (hv : 0 < v) (hle : v ≤ A.size) :
    A.iso * v ≤ (A.dim : ℝ) * unitBallVol A.dim ^ (1 / (A.dim : ℝ)) *
      v ^ (1 - 1 / (A.dim : ℝ)) := by
  have hw : 0 ≤ unitBallVol A.dim := ENNReal.toReal_nonneg
  have hm := Real.rpow_le_rpow hv.le hle (show 0 ≤ 1 / (A.dim : ℝ) by positivity)
  rw [Domain.iso, Real.div_rpow hw A.size_pos.le, Real.rpow_sub hv, Real.rpow_one,
    ← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm

/-- The bound includes null sets without asking isoperimetry to control
their perimeter. A subset of the domain has finite volume. -/
theorem subset_perimeter (hiso : 2 ≤ A.dim → EuclideanIsoperimetry A.dim)
    {S : Set (Euc A.dim)} (ho : IsOpen S) (hb : Bornology.IsBounded S) (hsub : S ⊆ A.carrier) :
    ENNReal.ofReal A.iso * volume S ≤ Domain.perimeter S := by
  rcases eq_zero_or_pos (volume S) with hz | hp
  · simp [hz]
  have hm := measure_mono (μ := volume) hsub
  have hfin := hm.trans_lt A.good.2.2
  have hv : 0 < vol S := ENNReal.toReal_pos hp.ne' hfin.ne
  have hle : vol S ≤ A.size := ENNReal.toReal_mono A.good.2.2.ne hm
  refine le_trans ?_ (open_perimeter hiso A.hd ho hb hp hfin)
  have h := ENNReal.ofReal_le_ofReal (compare_powers (A := A) hv hle)
  rwa [ENNReal.ofReal_mul' hv.le, vol, ENNReal.ofReal_toReal hfin.ne] at h

/-- Cavalieri's principle turns the pointwise perimeter bounds into the
desired constant times the mass. No perimeter is converted to a real. -/
theorem layer_bound (hiso : 2 ≤ A.dim → EuclideanIsoperimetry A.dim)
    (hf : f ∈ testFunctions A.carrier) :
    ENNReal.ofReal A.iso * (∫⁻ x, ENNReal.ofReal |f x|) ≤
      ∫⁻ t in Ioi (0 : ℝ), Domain.perimeter {x | t < |f x|} := by
  rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ fun x => abs_nonneg (f x))
    hf.1.continuous.abs.aemeasurable]
  refine (lintegral_const_mul_le _ _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hs : {x | t < |f x|} ⊆ tsupport f :=
    fun _ hx => subset_tsupport f (abs_pos.mp (lt_trans ht hx))
  exact subset_perimeter hiso (isOpen_lt continuous_const hf.1.continuous.abs)
    ((show IsCompact (tsupport f) from hf.2.1).isBounded.subset hs) (hs.trans hf.2.2)

theorem gradient_integrable {d : ℕ} {v : Euc d → ℝ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : Integrable (fun x => √(gradSq v x)) := by
  apply (gradSq_continuous (hv.of_le (by simp))).sqrt.integrable_of_hasCompactSupport
  apply hc.mono'
  intro x hx
  by_contra hn
  exact hx (by simp [gradSq, pd, fderiv_of_notMem_tsupport ℝ hn])

theorem mass_eq (hf : f ∈ testFunctions A.carrier) :
    (∫ x in A.carrier, |f x|) = ∫ x, |f x| := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact abs_eq_zero.mpr (by_contra fun hn => hx (hf.2.2 (subset_tsupport f hn)))

theorem gradient_eq (hf : f ∈ testFunctions A.carrier) :
    (∫ x in A.carrier, √(gradSq f x)) = ∫ x, √(gradSq f x) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hn : x ∉ tsupport f := fun h => hx (hf.2.2 h)
  simp [gradSq, pd, fderiv_of_notMem_tsupport ℝ hn]

theorem mass_pos (hf : f ∈ testFunctions A.carrier) (hne : f ≠ 0) :
    0 < ∫ x in A.carrier, |f x| := by
  rw [mass_eq hf]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  exact hf.1.continuous.abs.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hf.2.1.comp_left (g := fun t : ℝ => |t|) abs_zero) (fun _ => abs_nonneg _)
    (abs_ne_zero.mpr hx)

/-- The sharp L¹ comparison for every test, including the zero function. -/
theorem test_bound (hiso : 2 ≤ A.dim → EuclideanIsoperimetry A.dim)
    (hf : f ∈ testFunctions A.carrier) :
    A.iso * (∫ x in A.carrier, |f x|) ≤ ∫ x in A.carrier, √(gradSq f x) := by
  have hi : Integrable (fun x => |f x|) :=
    (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1).abs
  rw [mass_eq hf, gradient_eq hf]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sqrt_nonneg _)).mp
  rw [ENNReal.ofReal_mul' (integral_nonneg fun _ => abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (gradient_integrable hf.1 hf.2.1)
      (ae_of_all _ fun _ => sqrt_nonneg _)]
  exact (layer_bound hiso hf).trans (coarea_bound (hf.1.of_le (by simp)))

/-- Take the infimum over the nonempty family of smooth tests after
proving the bound for each nonzero test. -/
theorem iso_le_cheeger (A : Domain) (hiso : 2 ≤ A.dim → EuclideanIsoperimetry A.dim) :
    A.iso ≤ A.cheeger := by
  obtain ⟨b, hb, hb0⟩ := exists_test A
  refine le_csInf ⟨_, b, hb, hb0, rfl⟩ ?_
  rintro _ ⟨f, hf, hne, rfl⟩
  exact (le_div_iff₀ (mass_pos hf hne)).mpr (test_bound hiso hf)

/-- In dimension one the comparison is unconditional. -/
theorem iso_le_cheeger_line (A : Domain) (hd : A.dim = 1) : A.iso ≤ A.cheeger :=
  iso_le_cheeger A fun h => by omega

/-- Section B8. The only classical input is the Euclidean set inequality
in dimensions at least two. The coarea bound is proved in this development. -/
theorem isoperimetric (hiso : ∀ d, 2 ≤ d → EuclideanIsoperimetry d) :
    Domain.Isoperimetric :=
  fun A => iso_le_cheeger A (hiso A.dim)

end Stacks.Iso
