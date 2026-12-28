-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Ball
public import Drum.Proofs.ProjectionCompact
public import Drum.Proofs.AxialReal

@[expose] public noncomputable section

open Drum Drum.Projection MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace Stacks.Pair
open Stationary
variable {n : ℕ} {S : Set (Euc n)} {u v : H n} {a : ℝ}


/-- The independent variable is the Fourier transform with weight
sqrt(1 + |2πξ|²). Its squared norm is the sum of mass and energy.
No angular or reality restriction is imposed. -/
def decode (n : ℕ) : H n →L[ℝ] H n :=
  ((fourierL2 n).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp (lowL n)

theorem decoded (v : H n) : fourierL2 n (decode n v) = low v :=
  (fourierL2 n).apply_symm_apply _

theorem norm_decode (v : H n) : ‖decode n v‖ = ‖low v‖ :=
  (fourierL2 n).symm.norm_map _

theorem weighted_energy (v : H n) :
    Integrable (fun ξ => kinetic ξ * ‖low v ξ‖ ^ 2) ∧
    (∫ ξ, kinetic ξ * ‖low v ξ‖ ^ 2) = ‖v‖ ^ 2 - ‖low v‖ ^ 2 := by
  have he : (fun ξ => kinetic ξ * ‖low v ξ‖ ^ 2) =ᵐ[volume]
      (fun ξ => ‖v ξ‖ ^ 2 - ‖low v ξ‖ ^ 2) := by
    filter_upwards [lowEq v] with ξ hξ
    have h : W ξ • low v ξ = v ξ := by rw [hξ,smul_inv_smul₀ (Wpos ξ).ne']
    have hw := Wnorm ξ (low v ξ)
    rw [h] at hw
    rw [hw]
    ring
  refine ⟨((squareInt v).sub (squareInt (low v))).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub (squareInt _) (squareInt _), squareEq, squareEq]

theorem density_eq (v : H n) :
    Ball.density v = fun ξ => kinetic ξ * ‖fourierL2 n v ξ‖^2 := by
  funext ξ
  simp only [Ball.density,kinetic,norm_smul,Real.norm_eq_abs,abs_of_pos
    (by positivity : 0 < 2 * Real.pi)]

theorem decoded_energy (v : H n) :
    Ball.kinetic (decode n v) = ‖v‖^2 - ‖low v‖^2 := by
  rw [Ball.kinetic,density_eq,decoded]
  exact (weighted_energy v).2

theorem lift (hv : Integrable (Ball.density v)) : ∃ w : H n, decode n w = v := by
  let f := fourierL2 n v
  have h : MemLp (fun ξ => W ξ • f ξ) 2 := by
    apply (memLp_two_iff_integrable_sq_norm
      ((show Continuous (W (d := n)) by unfold W kinetic; fun_prop).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable f))).mpr
    rw [density_eq] at hv
    change Integrable (fun ξ => ‖W ξ • f ξ‖^2)
    simp only [Wnorm,add_mul,one_mul]
    exact (squareInt f).add hv
  refine ⟨h.toLp _,(fourierL2 n).injective ?_⟩
  rw [decoded]
  exact Lp.ext (lowOf (m := h.toLp _) (f := f) h.coeFn_toLp)

/-- The ball is imposed in the physical variables. -/
def Supported (S : Set (Euc n)) (v : H n) : Prop :=
  ∀ᵐ x ∂volume.restrict Sᶜ, decode n v x = 0

theorem supp_iff : Supported S v ↔ Ball.SupportedH1 S (decode n v) := by
  refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
  rw [density_eq,decoded]
  exact (weighted_energy v).1

theorem mask_iff (hs : MeasurableSet S) :
    Supported S v ↔ indicatorL2 S hs (decode n v) = decode n v := by
  rw [Supported,ae_restrict_iff' hs.compl]
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [coeFn_indicatorL2 S hs (decode n v),h] with x hx hz
    by_cases he : x ∈ S
    · simp [hx,he]
    · simp [hx,hz he]
  · intro h
    have he := coeFn_indicatorL2 S hs (decode n v)
    rw [h] at he
    filter_upwards [he] with x hx hn
    exact hx.trans (by rw [indicator_of_notMem hn,zero_mul])

theorem supp_weak (hs : MeasurableSet S) {f : ℕ → H n}
    (hf : ∀ j, Supported S (f j)) (hl : WeakLimit f v) : Supported S v := by
  let T := ((indicatorL2 S hs).restrictScalars ℝ).comp (decode n) - decode n
  have hz (j) : T (f j) = 0 := sub_eq_zero.mpr ((mask_iff hs).mp (hf j))
  have hw : WeakLimit (fun j => T (f j)) (T v) := fun L => hl (L.comp T)
  have hle : ‖T v‖^2 ≤ 0 := hw.lower (fun j => by simp [hz]) tendsto_const_nhds
  apply (mask_iff hs).mpr
  exact sub_eq_zero.mp (show T v = 0 from norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))

end Stacks.Pair
