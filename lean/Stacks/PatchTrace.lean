-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PatchCover
public import Drum.Proofs.UpperTrialReal
public import Drum.Proofs.Layer

@[expose] public noncomputable section

open Drum Drum.UpperTrial MeasureTheory Set
open scoped ENNReal

namespace Stacks.Patch

variable {d : ℕ} {U : Set (Euc d)} {k : ℝ}

/-- The diagonal is formed from the real Dirichlet basis with all ties included. -/
structure Spectrum (U : Set (Euc d)) (k : ℝ) where
  dim : 1 ≤ d
  domain : IsFiniteVolOpen U
  b : ℕ → Projection.H d
  φ : ℕ → Euc d → ℝ
  basis : RealModes U b φ

theorem spectrum (hd : 1 ≤ d) (hu : IsFiniteVolOpen U) (k : ℝ) : Nonempty (Spectrum U k) := by
  obtain ⟨b,φ,hb⟩ := makeRealModes hd hu
  exact ⟨hd,hu,b,φ,hb⟩

namespace Spectrum
variable (S : Spectrum U k)

def active : Finset ℕ := (finite_spectrum S.dim S.domain (k^2)).toFinset

theorem mem_active (j : ℕ) : j ∈ S.active ↔ dirichletEig0 U j ≤ k^2 :=
  Set.Finite.mem_toFinset _

def ρ (x : Euc d) : ℝ := ∑ j ∈ S.active, (S.φ j x)^2

theorem nonneg (x : Euc d) : 0 ≤ S.ρ x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integrable : Integrable S.ρ :=
  integrable_finsetSum _ fun j _ => (S.basis.rep j).lp.integrable_sq

theorem off (x : Euc d) (hx : x ∉ U) : S.ρ x = 0 := by
  simp [ρ, fun j => S.basis.off j x hx]

theorem integral : (∫ x, S.ρ x) = (dirichletCount U (k^2) : ℝ) := by
  have hne := (nonempty_of_measure_ne_zero S.domain.2.1.ne').ne_empty
  have he (j : ℕ) : (∫ x, S.φ j x ^ 2) = 1 :=
    (S.basis.rep j).mass_eq.trans (S.basis.unit j)
  rw [dirichletCount, ite_eq_right hne,
    Set.ncard_eq_toFinset_card _ (finite_spectrum S.dim S.domain (k^2))]
  unfold ρ
  rw [integral_finsetSum _ (fun j _ => (S.basis.rep j).lp.integrable_sq)]
  simp [he, active]

theorem mass : (∫ x in U, S.ρ x) = (dirichletCount U (k^2) : ℝ) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero S.off, S.integral]

def diagonal : Measure (Euc d) := volume.withDensity fun x => ENNReal.ofReal (S.ρ x)

theorem diagonal_mass : S.diagonal univ = ENNReal.ofReal (dirichletCount U (k^2) : ℝ) := by
  rw [diagonal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← S.integral, ofReal_integral_eq_lintegral_ofReal S.integrable (.of_forall S.nonneg)]

instance : IsFiniteMeasure S.diagonal := ⟨by rw [S.diagonal_mass]; exact ENNReal.ofReal_lt_top⟩

theorem supported : ∀ᵐ x ∂S.diagonal, x ∈ U := by
  rw [ae_iff, show {x | ¬ x ∈ U} = Uᶜ from rfl, diagonal,
    withDensity_apply _ S.domain.1.measurableSet.compl]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [ae_restrict_mem S.domain.1.measurableSet.compl] with x hx
  simp [S.off x hx]

end Spectrum

namespace Net
variable {K : Set (Euc d)} {r : Euc d → ℝ} (N : Net K r)

theorem norm_sq (i : Fin N.n) (x : Euc d) : ‖N.ψ i x ^ 2‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact N.bound i x

theorem integrable (i : Fin N.n) (μ : Measure (Euc d)) [IsFiniteMeasure μ] :
    Integrable (fun x => (N.ψ i x)^2) μ :=
  Integrable.of_bound ((N.smooth i).continuous.pow 2).aestronglyMeasurable 1
    (.of_forall (N.norm_sq i))

theorem integrableOn (i : Fin N.n) (μ : Measure (Euc d)) (V : Set (Euc d)) (h : μ V < ⊤) :
    IntegrableOn (fun x => (N.ψ i x)^2) V μ := by
  have : IsFiniteMeasure (μ.restrict V) := ⟨by simpa⟩
  exact N.integrable i _

theorem modes (S : Spectrum U k) (i : Fin N.n) :
    Integrable (fun x => (N.ψ i x)^2 * S.ρ x) :=
  S.integrable.bdd_mul ((N.smooth i).continuous.pow 2).aestronglyMeasurable
    (.of_forall (N.norm_sq i))

end Net

end Stacks.Patch
