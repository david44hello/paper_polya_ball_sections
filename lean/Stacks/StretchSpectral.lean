-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Stretch
public import Stacks.Counting
public import Drum.Proofs.IntervalGrid

@[expose] public noncomputable section
open Drum MeasureTheory
namespace Stacks.Stretch

variable {d : ℕ}

theorem discrete (hd : 1 ≤ d) : Discrete d :=
  fun _ h => finite_spectrum hd h.isFiniteVolOpen

theorem positive_spectrum (hd : 1 ≤ d) : PositiveSpectrum d :=
  fun _ h => Stacks.eigenvalue_pos hd h.isFiniteVolOpen

theorem scaling (d : ℕ) : EigenScaling d := by
  intro U _ r hr i
  rw [dirichletEig0_dilateSet hr, show (-2:ℤ) = -((2:ℕ):ℤ) by decide, zpow_neg,
    zpow_natCast, div_eq_mul_inv, mul_comm]

theorem interval : IntervalCount := by
  intro W hW k hk
  have h := Drum.IntervalGrid.count_le hW.isFiniteVolOpen (sq_pos_of_pos hk)
  rw [Real.sqrt_sq hk.le] at h
  have he : c 1 = 1/Real.pi := by
    rw [c, volume_one, pow_one]
    field_simp
  unfold count phase
  rw [he, pow_one]
  exact h

theorem dilation (hd : 1 ≤ d) : DilationComparison d := by
  intro a W hW r hr hsub
  have hD := a.domain.isFiniteVolOpen
  have hne := nonempty_of_measure_ne_zero hD.2.1.ne'
  have hw' := dilate_open hW.isFiniteVolOpen hr
  have hw := nonempty_of_measure_ne_zero hw'.2.1.ne'
  unfold count
  rw [mul_pow, ← dirichletCount_dilateSet hr]
  apply Nat.cast_le.mpr
  rw [dirichletCount, dirichletCount, ite_eq_right hne.ne_empty, ite_eq_right hw.ne_empty]
  exact Set.ncard_le_ncard
    (fun i hi => (dirichletEig0_anti_domain hd hD.1 hne hsub i).trans hi)
    (finite_spectrum hd hw' _)

/-- Only the Fourier input remains in the transverse spectral package. -/
theorem transverse (d : ℕ) (fourier : ∀ m : ℕ, 0 < m → m+2 ≤ d → FourierInput m) :
    ManyInputs d := fun m _ hm hp he => ⟨discrete hm, fourier m hm (by omega)⟩

/-- Theorem A1.1 (2), with the spectral discreteness and positivity proved. -/
theorem theorem_A1_1_convex {C : Family 3} (hc : CompactFamily C) (cv : ConvexFamily C)
    (s : Slab 3) (tr : LocalPatches 3) (box : SplitBoxes 3)
    (fw : FourierInput 1) (tw : PlanarCount) : Main C 1 :=
  convex_three hc cv s tr box
    (transverse 3 fun m hm hm' => by rw [show m = 1 by omega]; exact fw)
    (discrete (by decide)) (positive_spectrum (by decide)) tw

/-- Theorem A1.1 (3), with the one-dimensional estimate proved. -/
theorem theorem_A1_1_planar {C : Family 2} (hc : CompactFamily C)
    (s : Slab 2) (tr : LocalPatches 2) (box : SplitBoxes 2) : Main C 1 :=
  planar hc s tr box (discrete le_rfl) (positive_spectrum le_rfl) interval

/-- Theorem A1.1 (4) for arbitrary intermediate semiaxes. -/
theorem theorem_A1_1_ellipsoids (hd : 2 ≤ d) (s : Slab d)
    (tr : LocalPatches d) (box : SplitBoxes d)
    (fw : ∀ m : ℕ, 0 < m → m < d → FourierInput m) : Main {ball d} 1 :=
  ellipsoids hd s tr box (transverse d fun m hm hm' => fw m hm (by omega))
    (fw _ (by omega) (by omega)) (discrete (by omega)) (scaling _)
    (positive_spectrum (by omega))

/-- Theorems A1.2 and A1.3, reduced to the patch estimates. -/
theorem theorem_A1_2_A1_3 (tr : LocalPatches d) :
    (∀ C : Family d, CompactFamily C → Joint C) ∧ EllipsoidWeyl d :=
  ⟨fun _ hc => joint tr.traces hc, ellipsoid_weyl tr.traces⟩

/-- Theorem A1.4, reduced to geometric inputs, local spectral estimates,
Fourier data, and convergence of the convex approximations. -/
theorem theorem_A1_4 (hd : 2 ≤ d) (s : Slab d)
    (tr : LocalPatches d) (box : SplitBoxes d)
    (fw : ∀ m : ℕ, 0 < m → m+2 ≤ d → FourierInput m)
    (hf : Faces d) (P : Products d) :
    (HalfOrder d ↔ FixedConvex d) ∧ (FixedConvex d ↔ UniformConvex d) :=
  half_order_equivalence hd s tr box (transverse _ fw) hf (discrete (by omega)) P

end Stacks.Stretch
