-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic
@[expose] public noncomputable section
open Set MeasureTheory Filter Topology Classical
open scoped ContDiff FourierTransform ENNReal RealInnerProductSpace ComplexConjugate
namespace Polya.Spectral
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)
def unitBallVol (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Euc d) 1)).toReal
def vol {d : ℕ} (U : Set (Euc d)) : ℝ :=
  (volume U).toReal
def IsFiniteVolOpen {d : ℕ} (U : Set (Euc d)) : Prop :=
  IsOpen U ∧ 0 < volume U ∧ volume U < ⊤
def IsBoundedPosOpen {d : ℕ} (U : Set (Euc d)) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ 0 < volume U
def weylConst (γ : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (1 + γ) / ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma (1 + γ + (m : ℝ) / 2))
def translateSet {d : ℕ} (U : Set (Euc d)) (y : Euc d) : Set (Euc d) :=
  {x : Euc d | x - y ∈ U}
def dilateSet {d : ℕ} (r : ℝ) (U : Set (Euc d)) : Set (Euc d) :=
  {x : Euc d | r⁻¹ • x ∈ U}
def pd {d : ℕ} (i : Fin d) (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)
def gradSq {d : ℕ} (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∑ i : Fin d, (pd i u x) ^ 2
def mass {d : ℕ} (u : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, (u x) ^ 2
def energy {d : ℕ} (u : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, gradSq u x
def testFunctions {d : ℕ} (U : Set (Euc d)) : Submodule ℝ (Euc d → ℝ) where
  carrier := {u | ContDiff ℝ (∞ : WithTop ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero,
    Eq.substr (p := fun s => s ⊆ U) (tsupport_zero (X := Euc d) (α := ℝ)) (Set.empty_subset U)⟩
  add_mem' := fun ⟨hu1, hu2, hu3⟩ ⟨hv1, hv2, hv3⟩ =>
    ⟨hu1.add hv1, hu2.add hv2, (tsupport_add _ _).trans (Set.union_subset hu3 hv3)⟩
  smul_mem' := fun c _ ⟨hu1, hu2, hu3⟩ =>
    ⟨contDiff_const.smul hu1, hu2.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) _).trans hu3⟩
def dirichletEig0 {d : ℕ} (U : Set (Euc d)) (k : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ V : Submodule ℝ (Euc d → ℝ),
    V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u}
def dirichletEig {d : ℕ} (U : Set (Euc d)) (n : ℕ) : ℝ :=
  dirichletEig0 U (n - 1)
def dirichletCount {d : ℕ} (U : Set (Euc d)) (E : ℝ) : ℕ :=
  if U = ∅ then 0 else Set.ncard {k : ℕ | dirichletEig0 U k ≤ E}
def rieszMean {d : ℕ} (γ : ℝ) (U : Set (Euc d)) (z : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k : ℕ, (max (z - dirichletEig0 U k) 0) ^ γ
namespace Axial
abbrev CSpace (n : ℕ) := Lp ℂ 2 (volume : Measure (Euc n))
end Axial
variable {d : ℕ} {U : Set (Euc d)}
/-- The closed spectral sublevel set at any real energy is finite for nonempty finite-volume open sets in positive dimension. -/
theorem finite_spectrum (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (E : ℝ) : {i | dirichletEig0 U i ≤ E}.Finite := by sorry
/-- Positive dilation preserves openness and finite positive volume. -/
theorem dilate_open {k : ℝ} (hU : IsFiniteVolOpen U) (hk : 0 < k) : IsFiniteVolOpen (dilateSet k U) := by sorry
namespace Projection
def kinetic (p : Euc d) := (2 * Real.pi * ‖p‖) ^ 2
abbrev H (d : ℕ) := Lp ℂ 2 (volume : Measure (Euc d))
def W (ξ : Euc d) := Real.sqrt (1 + kinetic ξ)
/-- Removing the Sobolev weight from complex L² data gives L² data. -/
theorem unweightMem (m : H d) : MemLp (fun ξ => (W ξ)⁻¹ • m ξ) 2 := by sorry
def low (m : H d) : H d := (unweightMem m).toLp _
def testHat (v : Euc d → ℝ) : Euc d → ℂ := 𝓕 (fun x => (v x : ℂ))
/-- The weighted Fourier transform of a smooth real function compactly supported in U belongs to L². -/
theorem testMem {v : Euc d → ℝ} (hv : v ∈ testFunctions U) :
    MemLp (fun ξ => W ξ • testHat v ξ) 2 := by sorry
def lift (v : testFunctions U) : H d := (testMem v.property).toLp _
/-- The weighted transform is additive on smooth real functions compactly supported in U. -/
theorem lift_add (v w : testFunctions U) : lift (v+w) = lift v + lift w := by sorry
/-- The weighted transform respects real scaling of smooth real functions compactly supported in U. -/
theorem lift_smul (c : ℝ) (v : testFunctions U) : lift (c • v) = c • lift v := by sorry
def liftCore (U : Set (Euc d)) : testFunctions U →ₗ[ℝ] H d where
  toFun := lift
  map_add' := lift_add
  map_smul' := lift_smul
def form (U : Set (Euc d)) := (LinearMap.range (liftCore U)).topologicalClosure
end Projection
namespace UpperTrial
open Projection
structure Modes (U : Set (Euc d)) (b : ℕ → H d) : Prop where
  mem : ∀ j, b j ∈ form U
  unit : ∀ j, ‖low (b j)‖ ^ 2 = 1
  bound : ∀ j, ‖b j‖ ^ 2 ≤ 1 + dirichletEig0 U j
  orth : ∀ i j, i ≠ j → ⟪low (b i), low (b j)⟫ = 0
abbrev RealSpace (d : ℕ) := Lp ℝ 2 (volume : Measure (Euc d))
def physical (v : testFunctions U) : RealSpace d :=
  (v.property.1.continuous.memLp_of_hasCompactSupport v.property.2.1 (p := 2)).toLp v.val
def Represents (U : Set (Euc d)) (z : H d) (f : Euc d → ℝ) : Prop :=
  ∃ (v : ℕ → testFunctions U) (F : RealSpace d), (F : Euc d → ℝ) =ᵐ[volume] f ∧
    Tendsto (fun n => liftCore U (v n)) atTop (𝓝 z) ∧
    Tendsto (fun n => physical (v n)) atTop (𝓝 F)
structure RealModes (U : Set (Euc d)) (b : ℕ → H d) (φ : ℕ → Euc d → ℝ)
    : Prop extends Modes U b where
  rep : ∀ i, Represents U (b i) (φ i)
  off : ∀ i, ∀ x ∉ U, φ i x = 0
end UpperTrial
end Polya.Spectral
open Polya.Spectral
namespace Polya
variable {d : ℕ} {n : ℕ}
namespace Stationary
def hemisphereSymbol {n : ℕ} (a : ℝ) (ξ : Euc n) : ℝ :=
  Real.sqrt (max (a ^ 2 - ‖ξ‖ ^ 2) 0)
abbrev L2Euc (n : ℕ) : Type := Lp ℂ 2 (volume : Measure (Euc n))
abbrev fourierL2 (n : ℕ) : L2Euc n ≃ₗᵢ[ℂ] L2Euc n :=
  Lp.fourierTransformₗᵢ (Euc n) ℂ
/-- An almost everywhere strongly measurable complex multiplier bounded in modulus by C maps complex L² to itself. -/
theorem memLp_bdd_mul_L2Euc {n : ℕ} {g : Euc n → ℂ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hbound : ∀ x : Euc n, ‖g x‖ ≤ C) (u : L2Euc n) :
    MemLp (fun x : Euc n => g x * (u : Euc n → ℂ) x) 2 volume := by sorry
section
variable (g : Euc n → ℂ) (hg : AEStronglyMeasurable g volume)
  (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x : Euc n, ‖g x‖ ≤ C)
def times (u : L2Euc n) := (memLp_bdd_mul_L2Euc hg hb u).toLp _
include hC in
/-- Multiplication by an almost everywhere strongly measurable complex function bounded in modulus by C ≥ 0 is additive on L². -/
theorem times_add (u v : L2Euc n) :
    times g hg C hb (u+v) = times g hg C hb u + times g hg C hb v := by sorry
include hC in
/-- Multiplication by an almost everywhere strongly measurable complex function bounded in modulus by C ≥ 0 respects complex scaling on L². -/
theorem times_smul (c : ℂ) (u : L2Euc n) :
    times g hg C hb (c • u) = c • times g hg C hb u := by sorry
include hC in
/-- An almost everywhere strongly measurable complex multiplier bounded in modulus by C ≥ 0 has L² operator norm at most C. -/
theorem times_bound (u : L2Euc n) : ‖times g hg C hb u‖ ≤ C * ‖u‖ := by sorry
def mulBoundedL2 (g : Euc n → ℂ) (hg : AEStronglyMeasurable g volume)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x : Euc n, ‖g x‖ ≤ C) : L2Euc n →L[ℂ] L2Euc n :=
  LinearMap.mkContinuous
    { toFun := times g hg C hb
      map_add' := times_add g hg C hC hb
      map_smul' := times_smul g hg C hC hb }
    C (times_bound g hg C hC hb)
end
def rescaledHemisphere {n : ℕ} (a : ℝ) (η : Euc n) : ℂ :=
  (hemisphereSymbol a ((2 * Real.pi) • η) : ℂ)
/-- The rescaled hemisphere multiplier is continuous at every real cutoff. -/
theorem continuous_rescaledHemisphere (a : ℝ) : Continuous (rescaledHemisphere a : Euc n → ℂ) := by sorry
/-- The modulus of the rescaled symbol at any real cutoff a is bounded by the absolute value of a. -/
theorem norm_rescaledHemisphere_le {n : ℕ} (a : ℝ) (η : Euc n) :
    ‖rescaledHemisphere a η‖ ≤ |a| := by sorry
def ballFourierMultiplier (n : ℕ) (a : ℝ) : L2Euc n →L[ℂ] L2Euc n :=
  (fourierL2 n).symm.toLinearIsometry.toContinuousLinearMap ∘L
    mulBoundedL2 (rescaledHemisphere a) (continuous_rescaledHemisphere a).aestronglyMeasurable
      |a| (abs_nonneg a) (norm_rescaledHemisphere_le a) ∘L
    (fourierL2 n).toLinearIsometry.toContinuousLinearMap
end Stationary
namespace Ball
open Stationary
def density (v : L2Euc n) (η : Euc n) :=
  ‖(2 * Real.pi) • η‖ ^ 2 * ‖(fourierL2 n v : Euc n → ℂ) η‖ ^ 2
def kinetic (v : L2Euc n) := ∫ η, density v η
def SupportedH1 (S : Set (Euc n)) (v : L2Euc n) : Prop :=
  Integrable (density v) ∧ ∀ᵐ x ∂volume.restrict Sᶜ, (v : Euc n → ℂ) x = 0
def output (S : Set (Euc n)) (a : ℝ) (v : L2Euc n) :=
  ∫ y in S, ‖(ballFourierMultiplier n a v : Euc n → ℂ) y‖ ^ 2
def form (S : Set (Euc n)) (a : ℝ) (v : L2Euc n) :=
  kinetic v - a^2 * ‖v‖^2 + output S a v
def Estimate (n : ℕ) : Prop :=
  ∀ (c : Euc n) (r a : ℝ), 0 < r → 0 ≤ a → ∀ v : L2Euc n,
    SupportedH1 (Metric.ball c r) v → v ≠ 0 → 0 < form (Metric.ball c r) a v
end Ball
namespace Ellipsoid
variable {A : Module.End ℝ (Euc d)}
def weylTerm (U : Set (Euc d)) (E : ℝ) : ℝ :=
  unitBallVol d / (2 * Real.pi) ^ d * vol U * E ^ ((d : ℝ) / 2)
def StrictCount (U : Set (Euc d)) : Prop :=
  ∀ E : ℝ, 0 < E → (dirichletCount U E : ℝ) < weylTerm U E
def weylEnergy (U : Set (Euc d)) (k : ℕ) : ℝ :=
  4 * Real.pi ^ 2 * ((k : ℝ) / (unitBallVol d * vol U)) ^ (2 / (d : ℝ))
def StrictEigenvalues (U : Set (Euc d)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → weylEnergy U k < dirichletEig U k
def formOperator (Q : QuadraticForm ℝ (Euc d)) : Module.End ℝ (Euc d) :=
  let dual : Euc d ≃ₗ[ℝ] Euc d →ₗ[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (Euc d)).toLinearEquiv ≪≫ₗ LinearMap.toContinuousLinearMap.symm
  dual.symm.toLinearMap.comp (QuadraticMap.associated Q)
/-- The operator associated to a real quadratic form on Euclidean space is symmetric. -/
theorem formOperator_symmetric (Q : QuadraticForm ℝ (Euc d)) :
    (formOperator Q).IsSymmetric := by sorry
def formEllipsoid (Q : QuadraticForm ℝ (Euc d)) (z : Euc d) : Set (Euc d) :=
  {x | Q (x - z) < 1}
def MiddleEqual (hd : 3 ≤ d) (α : Fin d → ℝ) : Prop :=
  ∀ k : Fin d, 0 < k.val → k.val + 1 < d → α k = α ⟨1, Nat.lt_of_succ_lt hd⟩
abbrev Plane (e : Euc d) := (ℝ ∙ e)ᗮ
def slice (U : Set (Euc d)) (e : Euc d) (t : ℝ) : Set (Plane e) :=
  {y | t • e + (y : Euc d) ∈ U}
def EmptyOrBall {V : Type*} [MetricSpace V] (S : Set V) : Prop :=
  S = ∅ ∨ ∃ c : V, ∃ r : ℝ, 0 < r ∧ S = Metric.ball c r
def BallSections (U : Set (Euc d)) : Prop :=
  ∃ e : Euc d, ‖e‖ = 1 ∧ ∀ᵐ t : ℝ, EmptyOrBall (slice U e t)
def eigenvalues (hA : A.IsSymmetric) (i : Fin d) : ℝ :=
  hA.eigenvalues finrank_euclideanSpace_fin i.rev
end Ellipsoid
structure Domain where
  dim : ℕ
  hd : 1 ≤ dim
  carrier : Set (Euc dim)
  good : IsFiniteVolOpen carrier
namespace Domain
variable (A : Domain)
def size : ℝ := vol A.carrier
def loss (s : ℝ) : ℝ :=
  sInf ((fun v : Euc A.dim → ℝ =>
    (∫ x in A.carrier, (1 - v x)^2) + s * energy v) ''
    (testFunctions A.carrier : Set (Euc A.dim → ℝ)))
def deficit (k : ℝ) : ℝ :=
  A.size - (dirichletCount A.carrier (k^2) : ℝ) / (weylConst 0 A.dim * k ^ A.dim)
def meanDeficit (γ k : ℝ) : ℝ :=
  A.size - rieszMean γ A.carrier (k^2) /
    (weylConst γ A.dim * k ^ ((A.dim : ℝ) + 2 * γ))
def cheeger : ℝ :=
  sInf {r : ℝ | ∃ f ∈ testFunctions A.carrier, f ≠ 0 ∧
    r = (∫ x in A.carrier, Real.sqrt (gradSq f x)) / (∫ x in A.carrier, |f x|)}
def time (k : ℝ) : ℝ := (A.dim : ℝ) / (12 * k^2)
def Splits (U A B : Domain) : Prop :=
  U.dim = A.dim + B.dim ∧
  ∃ e : Fin U.dim ≃ Fin A.dim ⊕ Fin B.dim,
    ∀ z : Euc U.dim, z ∈ U.carrier ↔
      (WithLp.toLp 2 fun i => z (e.symm (.inl i))) ∈ A.carrier ∧
      (WithLp.toLp 2 fun j => z (e.symm (.inr j))) ∈ B.carrier
def Product {ι : Type} [Fintype ι] (V : ι → Domain) : Prop :=
  A.dim = ∑ i, (V i).dim ∧
  ∃ e : Fin A.dim ≃ (Σ i, Fin (V i).dim),
    ∀ z : Euc A.dim, z ∈ A.carrier ↔
      ∀ i, (WithLp.toLp 2 fun j => z (e.symm ⟨i, j⟩)) ∈ (V i).carrier
def perimeter {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (S : Set F) : ℝ≥0∞ :=
  ⨆ g : F → F, ⨆ (_ : ContDiff ℝ (1 : WithTop ℕ∞) g), ⨆ (_ : HasCompactSupport g),
    ⨆ (_ : ∀ z, ‖g z‖ ≤ 1), ENNReal.ofReal
      (∫ z in S, LinearMap.trace ℝ F (fderiv ℝ g z).toLinearMap)
def sectionPerimeter (B : Domain) (e : Euc B.dim) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, perimeter {z : (ℝ ∙ e)ᗮ | (z : Euc B.dim) + t • e ∈ B.carrier}
def iso (A : Domain) : ℝ :=
  A.dim * (unitBallVol A.dim / A.size) ^ (1 / (A.dim : ℝ))
end Domain
namespace Half
variable {k : ℝ}
def dilated (A : Domain) (hk : 0 < k) : Domain :=
  ⟨A.dim, A.hd, dilateSet k A.carrier, dilate_open A.good hk⟩
end Half
namespace Stretch
variable {m p : ℕ}
abbrev Domain (d : ℕ) := Set (Euc d)
abbrev Family (d : ℕ) := Set (Domain d)
abbrev Map (d : ℕ) := Euc d ≃L[ℝ] Euc d
def ball (d : ℕ) : Domain d := Metric.ball 0 1
def Defines (U : Domain d) (f : Euc d → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ U = {x | 0 < f x} ∧
    ∀ x ∈ frontier U, fderiv ℝ f x ≠ 0
def Smooth (U : Domain d) : Prop :=
  IsBoundedPosOpen U ∧ IsCompact (frontier U) ∧ ∃ f, Defines U f
def Near (U V : Domain d) (n : ℕ) : Prop :=
  ∃ (f : Euc d → ℝ) (e : Euc d ≃ Euc d), Defines U f ∧
    ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ e '' U = V ∧
    (∀ x ∈ frontier U, ∃ a : ℝ, e x - x = a • gradient f x) ∧
    ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (fun z => e z - z) x‖ < 1 / ((n : ℝ) + 1)
def Converges (U : ℕ → Domain d) (V : Domain d) : Prop :=
  ∀ n, ∀ᶠ j in atTop, Near V (U j) n
def CompactFamily (C : Family d) : Prop :=
  C.Nonempty ∧ (∀ U ∈ C, Smooth U) ∧
  ∀ U : ℕ → Domain d, (∀ j, U j ∈ C) →
    ∃ V ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Converges (U ∘ φ) V
def ConvexFamily (C : Family d) : Prop := ∀ U ∈ C, Convex ℝ U
def c (d : ℕ) : ℝ := unitBallVol d / (2 * Real.pi) ^ d
def area (U : Domain d) : ℝ :=
  unitBallVol (d - 1) / 2 ^ (d - 1) *
    (μH[((d - 1 : ℕ) : ℝ)] (frontier U)).toReal
def axis (A : Map d) (q : ℕ) : ℝ := A.toLinearEquiv.toLinearMap.singularValues (q - 1)
structure Test (d : ℕ) where
  hd : 2 ≤ d
  U : Domain d
  hU : IsBoundedPosOpen U
  A : Map d
  k : ℝ
  hk : 0 < k
def count (U : Domain d) (k : ℝ) : ℝ := dirichletCount U (k ^ 2)
namespace Test
variable (x : Test d)
def D : Domain d := x.A '' x.U
def short : ℝ := axis x.A d
def ratio (q : ℕ) : ℝ := axis x.A q / x.short
def middle : ℝ := axis x.A 2 / axis x.A (d - 1)
def freq : ℝ := x.short * x.k
def weight : ℝ := vol x.D * x.k ^ d
def deficit : ℝ := (1 + x.freq) * (c d - count x.D x.k / x.weight)
def remainder : ℝ :=
  count x.D x.k - c d * vol x.D * x.k ^ d + c (d - 1) / 4 * area x.D * x.k ^ (d - 1)
def Gap (ε : ℝ) : Prop :=
  count x.D x.k ≤ c d * vol x.D * x.k ^ d - ε * (vol x.D * x.k ^ d) / (1 + x.short * x.k)
def Strict : Prop := count x.D x.k < c d * vol x.D * x.k ^ d
end Test
def Main (C : Family d) (q : ℕ) : Prop :=
  ∃ L ε : ℝ, 0 < ε ∧ ∀ x : Test d, x.U ∈ C → L ≤ x.ratio q → x.Gap ε
def StrictFixed (U : Domain d) : Prop :=
  ∃ L : ℝ, ∀ x : Test d, x.U = U → L ≤ x.ratio 1 → x.Strict
def HalfOrder (d : ℕ) : Prop :=
  ∀ U : Domain (d - 1), IsBoundedPosOpen U → Convex ℝ U → ∀ k : ℝ, 0 < k →
    c 1 * rieszMean (1 / 2) U (k ^ 2) ≤ c d * vol U * k ^ d
def Joint (C : Family d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : Test d, x.U ∈ C → x.short = 1 →
    K ≤ x.k → K ≤ axis x.A 1 → |x.remainder| ≤ ε * (vol x.D * x.k ^ (d - 1))
def Stable (d : ℕ) : Prop :=
  ∃ (n : ℕ) (L η ε : ℝ), 0 < η ∧ 0 < ε ∧ ∀ x : Test d, Smooth x.U →
    Near (ball d) x.U n → (L ≤ x.ratio 1 ∨ x.middle ≤ 1 + η) → x.Gap ε
structure Frame (d : ℕ) where
  m : ℕ
  p : ℕ
  hm : 0 < m
  hp : 0 < p
  dim : m + p = d
  B : Fin m → ℝ
  sorted : Monotone B
  first : B ⟨0, hm⟩ = 1
  chart : (Euc m × Euc p) ≃L[ℝ] Euc d
  metric : ∀ x y, ‖chart (x, y)‖ ^ 2 = (∑ i, (x i / B i) ^ 2) + ‖y‖ ^ 2
def sectionSum {m : ℕ} (p : ℕ) (S : Domain m) (k : ℝ) : ℝ :=
  c p * rieszMean ((p : ℝ) / 2) S (k ^ 2)
def phase {m : ℕ} (d : ℕ) (S : Domain m) (k : ℝ) : ℝ := c d * vol S * k ^ d
namespace Frame
variable (F : Frame d)
def body (U : Domain d) := F.chart ⁻¹' U
def size (U : Domain d) := (volume (F.body U)).toReal
def fiber (U : Domain d) (y : Euc F.p) : Domain F.m := {x | F.chart (x, y) ∈ U}
def density (U : Domain d) (k : ℝ) (y : Euc F.p) := sectionSum F.p (F.fiber U y) k
def model (U : Domain d) (k : ℝ) := ∫ y, F.density U k y
def profile (U : Domain d) (k : ℝ) :=
  (1 + k) * (c d - F.model U k / (F.size U * k ^ d))
end Frame
def FixedConvex (d : ℕ) : Prop :=
  ∀ V : Domain d, Smooth V → Convex ℝ V → StrictFixed V
def UniformConvex (d : ℕ) : Prop :=
  ∀ C : Family d, CompactFamily C → ConvexFamily C → Main C 1
end Stretch
namespace Infimum
open Stretch
def profiles (C : Family d) (q : ℕ) : Set ℝ :=
  {a | ∃ U ∈ C, ∃ F : Frame d, q ≤ F.p ∧ ∃ k : ℝ, 0 < k ∧ F.profile U k = a}
def deficits (C : Family d) (q : ℕ) (L : ℝ) : Set ℝ :=
  {a | ∃ x : Test d, x.U ∈ C ∧ x.short = 1 ∧ L ≤ x.ratio q ∧ x.deficit = a}
end Infimum
namespace Polytope
variable {M : ℕ}
structure Body (d M : ℕ) where
  n : ℕ
  npos : 0 < n
  bound : n ≤ M
  normal : Fin n → Euc d
  offset : Fin n → ℝ
  unit : ∀ i, ‖normal i‖ = 1
  inside : ∃ x, ∀ i, ⟪normal i, x⟫ < offset i
  bounded : Bornology.IsBounded {x | ∀ i, ⟪normal i, x⟫ < offset i}
def c (d : ℕ) : ℝ := unitBallVol d / (2 * Real.pi)^d
namespace Body
variable (P : Body d M)
def region : Set (Euc d) := {x | ∀ i, ⟪P.normal i, x⟫ < P.offset i}
def gap (i : Fin P.n) (x : Euc d) := P.offset i - ⟪P.normal i, x⟫
def radii : Set ℝ := {r | 0 < r ∧ ∃ x, Metric.ball x r ⊆ P.region}
def inradius : ℝ := sSup P.radii
def diameter : ℝ := Metric.diam P.region
def layer (t : ℝ) : Set (Euc d) :=
  {x ∈ P.region | ∃ i, P.gap i x ≤ t}
def surface : ℝ := sSup ((fun t => vol (P.layer t) / t) '' Ioi 0)
def N (k : ℝ) : ℝ := dirichletCount P.region (k^2)
def phase (k : ℝ) := vol P.region * k^d
def wall (k : ℝ) := P.surface * k^(d-1)
def remainder (k : ℝ) := P.N k - c d * P.phase k + (c (d-1) / 4) * P.wall k
def aspect := P.diameter / P.inradius
end Body
def UniformWeyl (d M : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (P : Body d M) (k : ℝ),
    0 < k → K ≤ k * P.inradius → |P.remainder k| ≤ ε * P.wall k
def UniformGap (M : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (P : Body 3 M) (k : ℝ), 0 < k →
    C ≤ P.phase k ∨ C ≤ P.aspect →
    P.N k ≤ c 3 * P.phase k - ε * P.phase k / (1 + k * P.inradius)
def HighIndex (M : ℕ) : Prop :=
  ∃ J : ℕ, 0 < J ∧ ∀ (P : Body 3 M) (j : ℕ), J ≤ j →
    ((j : ℝ) / (c 3 * vol P.region)) ^ ((2 : ℝ) / 3) < dirichletEig P.region j
end Polytope
namespace Patch
open Polya.Spectral.UpperTrial
structure Spectrum (U : Set (Euc d)) (k : ℝ) where
  dim : 1 ≤ d
  domain : IsFiniteVolOpen U
  b : ℕ → Projection.H d
  φ : ℕ → Euc d → ℝ
  basis : RealModes U b φ
namespace Spectrum
variable {D : Set (Euc d)} {k : ℝ} (S : Spectrum D k) (ψ : Euc d → ℝ)
def atom (j : ℕ) : ℝ := ∫ z, ψ z ^ 2 * S.φ j z ^ 2
end Spectrum
end Patch
namespace Slabs
abbrev Chart (d : ℕ) := WithLp 2 (Euc d × ℝ) ≃ₗᵢ[ℝ] Euc (d+1)
def height (F : Chart d) (x : Euc (d+1)) := (F.symm x).snd
end Slabs
namespace WallCos
open Slabs Metric Real
def transform (W : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), W t * Real.cos (2 * t * u)
def weight (F : Chart d) (V : ℝ) (W : ℝ → ℝ) (ξ : Euc (d+1)) :=
  (V - transform W (height F ξ)) / (2*π)^(d+1)
def image (F : Chart d) (W : ℝ → ℝ) (s : ℝ) :=
  2*s * ∫ ξ in closedBall (0 : Euc (d+1)) s, weight F 0 W ξ
def frozen (F : Chart d) (W : ℝ → ℝ) (q : ℝ) :=
  (∫ s in Ioc 0 q, image F W s) / q^(d+2)
end WallCos
namespace Short
open Metric
variable {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k) (v : Euc d → ℝ)
def dropAxis (e x : Euc d) := x - ⟪e,x⟫ • e
def Graph (D : Set (Euc d)) (a : Euc d) (s : ℝ) (n : ℕ) (C : ℝ) :=
  Disjoint (ball a s) (frontier D) ∨
  ∃ (e : Euc d) (φ : Euc d → ℝ), ‖e‖ = 1 ∧
    (∀ y ∈ ball (dropAxis e a) s, ContDiffAt ℝ ∞ φ y ∧
      ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i φ y‖ ≤ C) ∧
    ∀ x ∈ ball a s, x ∈ D ↔ φ (dropAxis e x) < ⟪e,x⟫
def openBand (t : ℝ) :=
  ((finite_spectrum S.dim S.domain (t^2)).toFinset).filter fun i => dirichletEig0 D i < t^2
def sumTrace (η : Euc d → ℝ) (F : Finset ℕ) :=
  ∫ x in D, η x^2 * ∑ i ∈ F, S.φ i x^2
def principal (D : Set (Euc d)) (η : Euc d → ℝ) :=
  (∫ x in D, ∫ _ in closedBall (0 : Euc d) 1, η x ^ 2) / (2*Real.pi)^d
def Controlled (η : ℕ → Euc d → ℝ) (s : Set (Euc d)) :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ y ∈ s, ‖iteratedFDeriv ℝ n (η j) y‖ ≤ C
def LocalDirichlet (d : ℕ) : Prop :=
  2 ≤ d → ∀ (a : Euc d) (r : ℝ), 0 < r →
    ∀ (D : ℕ → Set (Euc d)) (q : ℕ → ℝ)
      (S : ∀ j, Patch.Spectrum (D j) (q j)) (η : ℕ → Euc d → ℝ),
    (∀ j, Stretch.Smooth (D j)) →
    (∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, Graph (D j) a r n C) →
    (∀ j, ContDiff ℝ ∞ (η j)) → (∀ j x, η j x ^ 2 ≤ 1) →
    (∀ j, tsupport (η j) ⊆ ball a (r/2)) → Controlled η univ →
    ∃ K C : ℝ, ∀ᶠ j in atTop, ∀ t : ℝ, K ≤ t →
      |sumTrace (S j) (η j) (openBand (S j) t) - t^d * principal (D j) (η j)| ≤
        C * t^(d-1)
def SliceBound (x : Euc d) (n C : ℝ) :=
  ∀ i : ℕ, i < 9 → ∀ I : Finset ℕ, (∀ m ∈ I,
    n⁻¹^2 * dirichletEig0 D m ∈ Ico (1 + i*n⁻¹) (1 + i*n⁻¹ + n⁻¹)) →
    ∑ m ∈ I, S.φ m x ^ 2 ≤ C * n^(d-1)
def LocalSlices (d : ℕ) :=
  2 ≤ d → ∀ (a : Euc d) (r : ℝ), 0 < r →
    ∀ (D : ℕ → Set (Euc d)) (q : ℕ → ℝ)
      (S : ∀ j, Patch.Spectrum (D j) (q j)),
    (∀ j, Stretch.Smooth (D j)) →
    (∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, Graph (D j) a r n C) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ j in atTop, ∀ n : ℕ, C ≤ n → ∀ᵐ x,
      x ∈ ball a (r/2) → SliceBound (S j) x n C
def scaledTrace (h : ℝ) :=
  ∑' m : ℕ, max (1-h^2*dirichletEig0 D m) 0 * S.atom v m
def surfaceWeight (D : Set (Euc d)) (v : Euc d → ℝ) :=
  unitBallVol (d-1) / 2^(d-1) * ∫ z in frontier D, v z ^ 2 ∂μH[((d-1 : ℕ) : ℝ)]
def phaseMean (d : ℕ) := ∫ s in Ioc (0:ℝ) 1, 2*s*(Stretch.c d*s^d)
def FrozenCoefficient (d : ℕ) (β : ℝ) :=
  ∃ (F : Slabs.Chart (d-1)) (W : ℝ → ℝ), ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ W 0 = 1 ∧
    Tendsto (WallCos.frozen F W) atTop (𝓝 β)
def traceDefect (β h : ℝ) :=
  h^d * scaledTrace S v h -
    (phaseMean d * (∫ x in D, v x ^ 2) + h * β * surfaceWeight D v)
def FrozenLaw (d : ℕ) :=
  2 ≤ d → ∀ (a : Euc d) (r : ℝ), 0 < r →
    ∀ (D : ℕ → Set (Euc d)) (q : ℕ → ℝ)
      (S : ∀ j, Patch.Spectrum (D j) (q j)) (η : ℕ → Euc d → ℝ),
    (∀ j, Stretch.Smooth (D j)) →
    (∀ n : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, Graph (D j) a r n C) →
    (∀ j, ContDiff ℝ ∞ (η j)) → (∀ j x, η j x ^ 2 ≤ 1) →
    (∀ j, tsupport (η j) ⊆ ball a (r/2)) → Controlled η univ →
    ∃ β C : ℝ, FrozenCoefficient d β ∧ 0 < C ∧ ∀ᶠ j in atTop,
      ∀ h : ℝ, 0 < h → h ≤ C⁻¹ → |traceDefect (S j) (η j) β h| ≤ C*h^2
end Short
namespace FreeWave
def lap {d : ℕ} (f : Euc d → ℝ) (x : Euc d) : ℝ := ∑ i : Fin d, pd i (pd i f) x
end FreeWave
namespace Billiard
def Conormal (D : Set (Euc d)) (x n : Euc d) :=
  ∃ f : Euc d → ℝ, f x = 0 ∧ HasFDerivAt f (innerSL ℝ n) x ∧
    n ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ D ↔ f y < 0
def reflected (n v : Euc d) := v - (2*⟪n,v⟫ / ‖n‖^2) • n
end Billiard
namespace Micro
open Billiard FreeWave Polya.Spectral.Axial Real Metric
def Close (F : ℕ → Euc d → Euc d) :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Euc d,
    ‖iteratedFDeriv ℝ n (fun z => F j z - z) x‖ ≤ ε
structure MovingFrame (d : ℕ) where
  e : ℕ → Euc d ≃ₜ Euc d
  smooth : ∀ j, ContDiff ℝ ∞ (e j) ∧ ContDiff ℝ ∞ (e j).symm
  forward : Close (fun j => e j)
  backward : Close (fun j => (e j).symm)
def pull (F : MovingFrame d) (g : ℕ → ℝ → Euc d → ℂ) (j : ℕ) (s : ℝ) :=
  g j s ∘ F.e j
def metric {d : ℕ} (e : Euc d → Euc d) (v w x : Euc d) : ℝ :=
  ⟪fderiv ℝ e x v, fderiv ℝ e x w⟫
structure ApproachesFlat (F : MovingFrame d) : Prop where
  smooth : ∀ j v w, ContDiff ℝ ∞ (metric (F.e j) v w)
  positive : ∀ j x v, v ≠ 0 → 0 < metric (F.e j) v v x
  limit : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x v w : Euc d,
      |metric (F.e j) v w x - ⟪v,w⟫| ≤ ε * ‖v‖ * ‖w‖ ∧
      ‖fderiv ℝ (metric (F.e j) v w) x‖ ≤ ε * ‖v‖ * ‖w‖
def LimitL2 (f : ℕ → Euc d → ℝ) (u : Euc d → ℝ) :=
  (∀ n, MemLp (f n) 2) ∧ MemLp u 2 ∧
    Tendsto (fun n => mass (f n - u)) atTop (𝓝 0)
def ZeroBoundary (E : Set (Euc d)) (u : Euc d → ℝ) :=
  ∃ z : ℕ → testFunctions E, LimitL2 (fun n => (z n).val) u ∧
    ∀ i, ∃ p, LimitL2 (fun n => pd i (z n).val) p
structure Component (E : Set (Euc d)) (r A C : ℝ)
    (I : Finset ℕ) (l : ℕ → ℝ) (u f : ℕ → Euc d → ℝ) : Prop where
  condition : ∀ i ∈ I, ZeroBoundary E (u i)
  source : ∀ i ∈ I, MemLp (f i) 2
  homogeneous : ∀ i ∈ I, ∀ x : Euc d, ‖x‖ < r → f i x = 0
  equation : ∀ i ∈ I, ∀ v ∈ testFunctions E,
    (∫ x, u i x * lap v x) + (l i)^2 * (∫ x, u i x * v x) = ∫ x, f i x * v x
  size : ∀ a : ℕ → ℝ, (∀ i ∈ I, |a i| ≤ 1) →
    mass (fun x => ∑ i ∈ I, a i * u i x) ≤ C ∧
    mass (fun x => ∑ i ∈ I, a i * f i x) ≤ C*A^2
def oscillate (I : Finset ℕ) (l : ℕ → ℝ) (u : ℕ → Euc d → ℝ) (t : ℝ) (x : Euc d) :=
  ∑ i ∈ I, Real.cos (l i*t) * u i x
def pair (u z : Euc d → ℝ) (x : Euc d) : ℂ :=
  (u x : ℂ) - Complex.I * (z x : ℂ)
def linear (I : Finset ℕ) (c : ℕ → ℝ) (u : ℕ → Euc d → ℝ) (x : Euc d) :=
  ∑ i ∈ I, c i * u i x
def imageMode (L : ℕ → ℝ) (u f : ℕ → Euc d → ℝ) (i : ℕ) (x : Euc d) :=
  f i x - L i^2 * u i x
def kinetic (I : Finset ℕ) (L : ℕ → ℝ) (u f : ℕ → Euc d → ℝ) (c : ℕ → ℝ) :=
  -(∫ x, linear I c u x * linear I c (imageMode L u f) x)
def speedField (I : Finset ℕ) (L : ℕ → ℝ) (u : ℕ → Euc d → ℝ) (t : ℝ) :=
  linear I (fun i => -Real.sin (L i*t)*L i) u
def acceleration (I : Finset ℕ) (L : ℕ → ℝ) (u : ℕ → Euc d → ℝ) (t : ℝ) :=
  linear I (fun i => -Real.cos (L i*t)*L i^2) u
structure Solution (E : Set (Euc d)) (I : Finset ℕ) (L : ℕ → ℝ)
    (u f : ℕ → Euc d → ℝ) : Prop where
  boundary : ∀ t, ZeroBoundary E (oscillate I L u t)
  velocity : ∀ t x, HasDerivAt (fun s => oscillate I L u s x) (speedField I L u t x) t
  second : ∀ t x, HasDerivAt (fun s => speedField I L u s x) (acceleration I L u t x) t
  equation : ∀ t, ∀ v ∈ testFunctions E,
    (∫ x, acceleration I L u t x * v x) - (∫ x, oscillate I L u t x * FreeWave.lap v x) =
      -(∫ x, oscillate I L f t x * v x)
structure EnergyControl (I : Finset ℕ) (L : ℕ → ℝ) (u f : ℕ → Euc d → ℝ)
    (A C : ℝ) : Prop where
  mass_bound : ∀ t, mass (oscillate I L u t) ≤ C
  source : ∀ t, mass (oscillate I L f t) ≤ C*A^2
  velocity : ∀ t, mass (speedField I L u t) ≤ 4*C*A^2
  gradient : ∀ t, kinetic I L u f (fun i => Real.cos (L i*t)) ≤ 35*C*A^2
def sumPower (I : Finset ℕ) (c : ℕ → ℝ) (u : ℕ → Euc d → ℝ) :=
  mass (fun x => ∑ i ∈ I, c i * u i x)
structure Expansion (E : Set (Euc d)) (r A C : ℝ) where
  I : Finset ℕ
  L : ℕ → ℝ
  u : ℕ → Euc d → ℝ
  z : ℕ → Euc d → ℝ
  f : ℕ → Euc d → ℝ
  h : ℕ → Euc d → ℝ
  band : ∀ i ∈ I, L i ∈ Icc (A/2) (2*A)
  realPart : Component E r A C I L u f
  imagPart : Component E r A C I L z h
namespace Expansion
variable {A C : ℝ} {E : Set (Euc d)} {r : ℝ} (W : Expansion E r A C)
def fieldAt (t : ℝ) :=
  pair (oscillate W.I W.L W.u t) (oscillate W.I W.L W.z t)
end Expansion
variable {E : Set (Euc d)} {r C a M : ℝ}
def Expansion.bounded {C A : ℝ} (W : Expansion E r A C) :=
  EnergyControl W.I W.L W.u W.f A C ∧ EnergyControl W.I W.L W.z W.h A C
def Expansion.source {A C : ℝ} (W : Expansion E r A C) (t : ℝ) :=
  pair (oscillate W.I W.L W.f t) (oscillate W.I W.L W.h t)
def TraceControl (I : Finset ℕ) (L : ℕ → ℝ) (u f : ℕ → Euc d → ℝ)
    (M : ℝ) (Q : (ℕ → ℝ) → ℝ) :=
  ∀ c : ℕ → ℝ, 0 ≤ Q c ∧ Q c ≤ M * (sumPower I c u + sumPower I c (imageMode L u f))
def localizedFT (ψ : ℝ → ℝ) (a : ℝ) (U : ℝ → Euc d → ℂ) (τ : ℝ) (x : Euc d) :=
  ∫ t : ℝ, Complex.exp ((-(a*τ*t):ℝ) * Complex.I) * (ψ t : ℂ) * U t x
def pulseSum (I : Finset ℕ) (L : ℕ → ℝ) (u z : ℕ → Euc d → ℝ) (t : ℝ) :=
  pair (oscillate I L u t) (oscillate I L z t)
def realPower (σ : Measure (Euc d)) (I : Finset ℕ) (u : ℕ → Euc d → ℝ) (c : ℕ → ℝ) :=
  ∫ x, linear I c u x ^ 2 ∂σ
def timePower (σ : Measure (Euc d)) (ψ : ℝ → ℝ) (a : ℝ) (U : ℝ → Euc d → ℂ) (τ : ℝ) :=
  ∫ x, ‖localizedFT ψ a U τ x‖ ^ 2 ∂σ
def boundaryArea (E : Set (Euc d)) : Measure (Euc d) :=
  (μH[((d-1:ℕ):ℝ)]).restrict (frontier E)
def InwardDerivative (E : Set (Euc d)) (u laplace v : Euc d → ℝ) :=
  MemLp v 2 (boundaryArea E) ∧
  ∀ f ∈ testFunctions univ,
    (∫ x in E, u x * FreeWave.lap f x - laplace x * f x) =
      unitBallVol (d-1) / 2^(d-1) * ∫ x, v x * f x ∂boundaryArea E
structure NormalData (W : Expansion E r a C) (M : ℝ) where
  p : ℕ → Euc d → ℝ
  s : ℕ → Euc d → ℝ
  first : ∀ i ∈ W.I, InwardDerivative E (W.u i) (imageMode W.L W.u W.f i) (p i)
  second : ∀ i ∈ W.I, InwardDerivative E (W.z i) (imageMode W.L W.z W.h i) (s i)
  graph₁ : TraceControl W.I W.L W.u W.f M (realPower (boundaryArea E) W.I p)
  graph₂ : TraceControl W.I W.L W.z W.h M (realPower (boundaryArea E) W.I s)
namespace NormalData
variable {W : Expansion E r a C} (T : NormalData W M)
def observation (ψ : ℝ → ℝ) (τ : ℝ) :=
  a * timePower volume ψ a W.fieldAt τ +
    timePower (boundaryArea E) ψ a (pulseSum W.I W.L T.p T.s) τ / a
end NormalData
def GraphTrace (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E → ∀ F : MovingFrame d, ApproachesFlat F →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop, let D := F.e j '' E
      ∀ (I : Finset ℕ) (u v : ℕ → Euc d → ℝ),
        (∀ i ∈ I, ZeroBoundary D (u i)) → (∀ i ∈ I, MemLp (v i) 2) →
        (∀ i ∈ I, ∀ ψ ∈ testFunctions D, (∫ x, u i x * FreeWave.lap ψ x) =
            ∫ x, v i x * ψ x) →
        ∃ p : ℕ → Euc d → ℝ, (∀ i ∈ I, InwardDerivative D (u i) (v i) (p i)) ∧
          ∀ c : ℕ → ℝ, realPower (boundaryArea D) I p c ≤ M * (sumPower I c u + sumPower I c v)
def Weight {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℝ) :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ∀ x, f x ∈ Icc (0:ℝ) 1
def HasTrace (F : MovingFrame d) (E : Set (Euc d)) (r C : ℝ) (R : ℕ → ℝ)
    (g q w : ℕ → ℝ → Euc d → ℂ) (Q : ℕ → (ℝ → ℝ) → ℝ → ℝ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop,
    ∃ (W : Expansion (F.e j '' E) (r+2) (2*π*R j) C) (T : NormalData W M),
      g j = W.fieldAt ∧ q j = W.source ∧ w j = pulseSum W.I W.L T.p T.s ∧
        (∀ ψ : ℝ → ℝ, Weight ψ → Q j ψ = T.observation ψ) ∧ W.bounded ∧
        Solution (F.e j '' E) W.I W.L W.u W.f ∧ Solution (F.e j '' E) W.I W.L W.z W.h
abbrev Point (d : ℕ) := ℝ × Euc d × Euc d
def Accounts (μ : Measure (Point d)) (F : Point d → ℝ) (f : ℕ → ℝ → ℝ) :=
  Integrable F μ ∧ (∀ᶠ j in atTop, Integrable (f j)) ∧
    Tendsto (fun j => ∫ t, f j t) atTop (𝓝 (∫ z, F z ∂μ))
def readPosition (u : Euc d → ℂ) (χ : Euc d → ℝ) := ∫ x, χ x * ‖u x‖^2
abbrev Phase (d : ℕ) := Point d × ℝ
abbrev Impact (d : ℕ) := Phase d × Euc d
def hamilton (f : Phase d → ℝ) (z : Phase d) :=
  fderiv ℝ f z ((-2*z.2, (2:ℝ) • z.1.2.2, 0),0)
def inward (E : Set (Euc d)) (b : Impact d) :=
  b.1.1.2.1 ∈ frontier E ∧ ‖b.2‖ = 1 ∧ Conormal E b.1.1.2.1 (-b.2) ∧
    0 ≤ ⟪b.2,b.1.1.2.2⟫ ∧ ‖b.1.1.2.2‖ = |b.1.2| ∧ b.1.2 ≠ 0
def jump (f : Phase d → ℝ) (b : Impact d) :=
  let z := b.1
  let n := b.2
  let p := z.1.2.2
  let s := ⟪n,p⟫
  if s = 0 then fderiv ℝ f z ((0,0,n),0) else
    (f z - f ((z.1.1,z.1.2.1,p-(2*s) • n),z.2))/(2*s)
structure Flux (E : Set (Euc d)) (r : ℝ) (μ : Measure (Phase d)) (ν : Measure (Impact d)) : Prop where
  finite : IsLocallyFiniteMeasure μ
  wallFinite : IsLocallyFiniteMeasure ν
  characteristic : ∀ z ∈ μ.support, z.1.2.1 ∈ closure E ∧
    ‖z.1.2.2‖ = |z.2| ∧ |z.2| ∈ Icc (1/2 : ℝ) 2
  wall : ∀ b ∈ ν.support, inward E b
  equation : ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ z ∈ tsupport f, ‖z.1.2.1‖ < r) →
    Integrable (hamilton f) μ ∧ Integrable (jump f) ν ∧
      -(∫ z, hamilton f z ∂μ) = ∫ b, jump f b ∂ν
def Multiplier (h : ℝ) (β : Euc d → ℝ) (u : Euc d → ℂ) (a : ℝ) :=
  ∃ v w : CSpace d, Integrable u ∧ (v : Euc d → ℂ) =ᵐ[volume] u ∧
    (∀ᵐ p, (𝓕 w : CSpace d) p = (β (h • ((2*π) • p)):ℂ) * (𝓕 v : CSpace d) p) ∧
    a = (inner ℂ v w).re
def BandForm (g : ℕ → ℝ → Euc d → ℂ) (R : ℕ → ℝ) (σ : Measure (Point d))
    (ψ : ℝ → ℝ) (β : Euc d → ℝ) (f : Point d → ℝ) :=
  ∃ b : ℕ → ℝ → ℝ,
    (∀ᶠ j in atTop, ∀ t, Multiplier (2*π*R j)⁻¹ β (g j t) (b j t)) ∧
    Accounts σ f (fun j t => ψ t * b j t)
structure ProductTests (g : ℕ → ℝ → Euc d → ℂ) (R : ℕ → ℝ)
    (σ : Measure (Point d)) : Prop where
  space : ∀ᶠ j in atTop, ∀ t, Integrable (g j t) ∧ MemLp (g j t) 2
  position : ∀ ψ : ℝ → ℝ, Weight ψ → ∀ χ : Euc d → ℝ, Weight χ →
    Accounts σ (fun z => ψ z.1 * χ z.2.1) (fun j t => ψ t * readPosition (g j t) χ)
  frequency : ∀ ψ : ℝ → ℝ, Weight ψ → ∀ β : Euc d → ℝ, Weight β →
    ∀ v : Euc d → ℝ, v = 1 ∨ v ∈ testFunctions univ →
      BandForm (fun j t x => (v x:ℂ) * g j t x) R σ ψ β
        (fun z => ψ z.1 * β z.2.2 * v z.2.1 ^ 2)
abbrev Base (d : ℕ) := ℝ × Euc d
def opKernel (l : ℝ) (f : Phase d → ℝ) (x y : Base d) :=
  (l:ℂ)^(d+1) * ∫ p : Base d,
    Complex.exp (↑(2*π*l*((x.1-y.1)*p.1 + ⟪x.2-y.2,p.2⟫)) * Complex.I) *
      (f ((x.1,x.2,p.2),p.1) : ℂ)
def pairing (l : ℝ) (f : Phase d → ℝ) (u v : ℝ → Euc d → ℂ) :=
  ∫ x : Base d, (∫ y : Base d, opKernel l f x y * u y.1 y.2) * conj (v x.1 x.2)
def localizeField (χ : Base d → ℝ) (u : ℝ → Euc d → ℂ) (t : ℝ) (x : Euc d) :=
  (χ (t,x) : ℂ) * u t x
def physical (E : Set (Euc d)) (l : ℝ) (q : ℝ → Euc d → ℂ) (t : ℝ) (x : Euc d) :=
  -((2*π*l:ℝ):ℂ)⁻¹ * E.indicator (q t) x
def Cutoff (f : Phase d → ℝ) (χ : Base d → ℝ) :=
  Weight χ ∧ (∀ z ∈ tsupport f, ∀ᶠ p in 𝓝 (z.1.1,z.1.2.1), χ p = 1)
def Hermitian (E : Set (Euc d)) (R : ℕ → ℝ) (g q : ℕ → ℝ → Euc d → ℂ)
    (μ : Measure (Phase d)) (mix : (Phase d → ℝ) → ℝ) :=
  ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ χ : Base d → ℝ, Cutoff f χ →
      Tendsto (fun j => pairing (R j) f (localizeField χ (g j)) (g j)) atTop
        (𝓝 ((∫ z, f z ∂μ) : ℂ)) ∧
      Tendsto (fun j => -(pairing (R j) f (localizeField χ
        (physical E (R j) (q j))) (g j)).im) atTop (𝓝 (mix f))
def SourceBound (q : ℝ → Euc d → ℂ) (B : ℝ) :=
  ∀ t, (∫ x, ‖q t x‖^2) ≤ B^2
def symbol (z : Phase d) := ‖z.1.2.2‖^2 - z.2^2
def principalTest (f : Phase d → ℝ) (z : Phase d) := f z * symbol z
def volumePair (E : Set (Euc d)) (l : ℝ) (f : Phase d → ℝ) (χ : Base d → ℝ)
    (u q : ℝ → Euc d → ℂ) :=
  (pairing l f (localizeField χ (fun t => E.indicator (q t))) u).re
def wallPair (E : Set (Euc d)) (l : ℝ) (f : Phase d → ℝ) (χ : Base d → ℝ)
    (u w : ℝ → Euc d → ℂ) :=
  unitBallVol (d-1) / 2^(d-1) *
    (∫ x : Base d, (∫ t : ℝ, ∫ y, opKernel l f x (t,y) * (χ (t,y):ℂ) *
        (w t y / ((2*π*l:ℝ):ℂ)) ∂boundaryArea E) * conj (u x.1 x.2)).re
def jumpTerm (E : Set (Euc d)) (l : ℝ) (f : Phase d → ℝ) (χ : Base d → ℝ)
    (u q w : ℝ → Euc d → ℂ) :=
  -volumePair E l f χ u q / (2*π*l)^2 - wallPair E l f χ u w / (2*π*l)
def JumpFormula (E : Set (Euc d)) (F : MovingFrame d) (R : ℕ → ℝ)
    (g q w : ℕ → ℝ → Euc d → ℂ) (φ : ℕ → ℕ) :=
  ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ (χ : Base d → ℝ) (M : ℝ), Cutoff f χ ∧ 0 ≤ M ∧
      (∀ᶠ j in atTop, let i := φ j
        (∀ B : ℝ, 0 ≤ B → SourceBound (q i) B →
          ‖volumePair E (R i) f χ (pull F g i) (pull F q i)‖ ≤ M*B) ∧
        ‖wallPair E (R i) f χ (pull F g i) (pull F w i)‖ ≤ M * (2*π*R i) ^ (3/4:ℝ)) ∧
      Tendsto (fun j => let i := φ j
        (pairing (R i) (principalTest f) (localizeField χ (pull F g i)) (pull F g i)).re -
          jumpTerm E (R i) f χ (pull F g i) (pull F q i) (pull F w i)) atTop (𝓝 0)
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
def TemporalTests (σ : Measure X) (time freq : X → ℝ)
    (Q : ℕ → (ℝ → ℝ) → ℝ → ℝ) :=
  ∀ ψ : ℝ → ℝ, Weight ψ → ∀ α : ℝ → ℝ, Weight α →
    Integrable (fun z => ψ (time z)^2 * α (freq z)) σ ∧
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      Integrable (Q j ψ) ∧ (∀ s, 0 ≤ Q j ψ s) ∧
      (∫ z, ψ (time z)^2 * α (freq z) ∂σ) ≤ K * (∫ s, α s * Q j ψ s) + ε
structure Defect (E : Set (Euc d)) (μ ρ : Measure (Phase d)) (ν : Measure (Impact d))
    (Q : ℕ → (ℝ → ℝ) → ℝ → ℝ) (mix : (Phase d → ℝ) → ℝ) : Prop where
  finite : IsLocallyFiniteMeasure μ
  wallFinite : IsLocallyFiniteMeasure ν
  base : ∀ z ∈ μ.support, z.1.2.1 ∈ closure E
  interior : TemporalTests μ (fun z => z.1.1) Prod.snd Q
  boundary : TemporalTests ρ (fun z => z.1.1) Prod.snd Q
  lift : ∀ b ∈ ν.support, (∃ z ∈ ρ.support, b.1.1.1 = z.1.1 ∧ b.1.2 = z.2) ∧
    (b.1.2 ≠ 0 → inward E b)
  transport :
    (∀ z ∈ μ.support, ‖z.1.2.2‖ = |z.2| ∧ z.2 ≠ 0) →
    (∀ z ∈ ρ.support, z.2 ≠ 0) →
    ∀ f : Phase d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Integrable (hamilton f) μ ∧ Integrable (jump f) ν ∧
      -(∫ z, hamilton f z ∂μ) = 2*mix f + ∫ b, jump f b ∂ν
def DirichletMeasures (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E →
    ∀ (r : ℝ), 0 < r → ∀ F : MovingFrame d, ApproachesFlat F →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
    ∀ C : ℝ, 0 ≤ C → ∀ (g q w : ℕ → ℝ → Euc d → ℂ) (Q : ℕ → (ℝ → ℝ) → ℝ → ℝ),
      HasTrace F E r C R g q w Q →
    ∃ (φ : ℕ → ℕ) (μ ρ : Measure (Phase d)) (ν : Measure (Impact d))
        (mix : (Phase d → ℝ) → ℝ),
      StrictMono φ ∧ Hermitian E (R ∘ φ) (pull F g ∘ φ) (pull F q ∘ φ) μ mix ∧
        ProductTests (pull F g ∘ φ) (R ∘ φ) (μ.map Prod.fst) ∧
        JumpFormula E F R g q w φ ∧ Defect E μ ρ ν (Q ∘ φ) mix
abbrev Travel (d : ℕ) := Set (Euc d × Euc d × Euc d × Euc d × ℝ)
structure Orbit (E : Set (Euc d)) (B : Set ℝ) (X V : ℝ → Euc d) : Prop where
  continuous : Continuous X
  speed : ∀ s, ‖V s‖ = 1
  regular : ∀ s ∉ B, HasDerivWithinAt X (V s) Bᶜ s ∧
    (∃ a, HasDerivWithinAt V a Bᶜ s ∧
      (a = 0 ∨ (X s ∈ frontier E ∧ ∃ n : Euc d, Conormal E (X s) n ∧ ∃ c : ℝ, a = c • n))) ∧
    ∀ n, Conormal E (X s) n → ⟪n,V s⟫ = 0
  broken : ∀ s ∈ B, X s ∈ frontier E ∧
    (∀ᶠ t in 𝓝[≠] s, X t ∈ E) ∧
    (∃ n, Conormal E (X s) n) ∧
    Tendsto V (𝓝[>] s) (𝓝 (V s)) ∧
    ∃ u, Tendsto V (𝓝[<] s) (𝓝 u) ∧
      ∀ n, Conormal E (X s) n → V s = reflected n u
def WithRays (E : Set (Euc d)) (Γ : Travel d) :=
  IsClosed Γ ∧ ∀ x ∈ E, ∀ y ∈ E, ∀ v w : Euc d, ∀ t : ℝ, 0 < t →
    (x,y,v,w,t) ∈ Γ → ∃ (B : Set ℝ) (X V : ℝ → Euc d), Orbit E B X V ∧
      X 0 = x ∧ V 0 = v ∧ X t = y ∧ V t = w
def Transit (Γ : Travel d) (y p x u : Euc d) (s : ℝ) :=
  (0 ≤ s ∧ (y,x,p,u,s) ∈ Γ) ∨ (s ≤ 0 ∧ (x,y,u,p,-s) ∈ Γ)
def Propagates (d : ℕ) :=
  ∀ E : Set (Euc d), Stretch.Smooth E → ∃ Γ : Travel d, WithRays E Γ ∧
    ∀ R : ℝ, 0 < R → ∀ (μ : Measure (Phase d)) (ν : Measure (Impact d)),
      Flux E R μ ν → ∀ (t : ℝ) (y p : Euc d) (τ : ℝ),
        ((t,y,p),τ) ∈ μ.support → ‖p‖ = 1 → ‖y‖ < R →
        ∃ (B : Set ℝ) (X V : ℝ → Euc d), Orbit E B X V ∧ X 0 = y ∧
          ∀ s : ℝ, (∀ σ ∈ uIcc (0:ℝ) s, ‖X σ‖ < R) →
            ((t-τ*s,X s,V s),τ) ∈ μ.support ∧ Transit Γ y p (X s) (V s) s
end Micro
end Polya
open Polya.Spectral
namespace Polya
variable {d n : ℕ}
namespace Paper
/-- Theorem 1.3. Strict form inequality at every nonnegative cutoff for nonzero complex L² data of finite Fourier kinetic energy vanishing almost everywhere outside a positive-radius open ball in positive dimension. -/
theorem ball_estimate (hn : 1 ≤ n) : Ball.Estimate n := by sorry
/-- Theorem 1.1. In dimension at least two, the closed count is strictly below the volume bound at positive energies and the eigenvalue bound is strict at every positive index for nonempty finite-volume open sets with almost every section in one fixed direction empty or an open ball. -/
theorem ball_sections (hd : 2 ≤ d) {U : Set (Euc d)} (hu : IsFiniteVolOpen U)
    (hb : Ellipsoid.BallSections U) :
    Ellipsoid.StrictCount U ∧ Ellipsoid.StrictEigenvalues U := by sorry
/-- Corollary 1.2. Strict count at positive energies and strict eigenvalue bounds at positive indices on translated open ellipsoids in dimension at least three with equal middle eigenvalues of the positive definite defining form. -/
theorem ellipsoids (hd : 3 ≤ d) {Q : QuadraticForm ℝ (Euc d)} (hp : Q.PosDef)
    (hm : Ellipsoid.MiddleEqual hd (Ellipsoid.eigenvalues (Ellipsoid.formOperator_symmetric Q)))
    (z : Euc d) :
    Ellipsoid.StrictCount (Ellipsoid.formEllipsoid Q z) ∧
    Ellipsoid.StrictEigenvalues (Ellipsoid.formEllipsoid Q z) := by sorry
/-- Corollary 1.2. Strict count at positive energies and strict eigenvalue bounds at positive indices for every translated open ellipsoid defined by a positive definite quadratic form in dimension three. -/
theorem ellipsoids_three {Q : QuadraticForm ℝ (Euc 3)} (hp : Q.PosDef) (z : Euc 3) :
    Ellipsoid.StrictCount (Ellipsoid.formEllipsoid Q z) ∧
    Ellipsoid.StrictEigenvalues (Ellipsoid.formEllipsoid Q z) := by sorry
/-- Corollary 1.2. Strict count at positive energies for all translated invertible linear images of the open unit ball in dimension three. -/
theorem affine_three (T : Euc 3 ≃ₗ[ℝ] Euc 3) (z : Euc 3) :
    Ellipsoid.StrictCount ((fun x => T x + z) '' Metric.ball (0 : Euc 3) 1) := by sorry
end Paper
namespace Paper
/-- Theorem B1.1. For a product of at least sixteen nonempty finite-volume open factors of positive dimension and k > 0, write d for the total dimension and V for the volume. The volume deficit V − N(k)/(c_d k^d) is at least the positive integrated resolvent loss at d/(12k²) divided by 1000. -/
theorem products {ι : Type} [Fintype ι] (A : ι → Domain) {U : Domain}
    (h : U.Product A) (hn : 16 ≤ Fintype.card ι) {k : ℝ} (hk : 0 < k) :
    U.loss (U.time k)/1000 ≤ U.deficit k ∧ 0 < U.loss (U.time k)/1000 := by sorry
/-- Theorem B1.2. For nonempty finite-volume open factors A and B of dimensions p ≥ 2 and q ≥ 1, evaluate both integrated losses at (p+q)/(12k²), k > 0. Multiply each by the other volume to give X and Y. The product volume deficit is at least (X+Y)/17 if A has nonnegative deficit throughout (0,k], or at least (X+Y)/24 if its deficit is at least minus its first mean deficit divided by 2000 throughout (0,k]. For q ≥ 2 the bound max(X−15Y,Y−15X) is unconditional. -/
theorem stability {U A B : Domain} (hp : 2 ≤ A.dim) (hs : U.Splits A B)
    {k : ℝ} (hk : 0 < k) :
    let X := B.size * A.loss (U.time k)
    let Y := A.size * B.loss (U.time k)
    ((∀ u : ℝ, 0 < u → u ≤ k → 0 ≤ A.deficit u) → (X+Y)/17 ≤ U.deficit k) ∧
    ((∀ u : ℝ, 0 < u → u ≤ k → -A.meanDeficit 1 u / 2000 ≤ A.deficit u) →
      (X+Y)/24 ≤ U.deficit k) ∧
    (2 ≤ B.dim → max (X-15*Y) (Y-15*X) ≤ U.deficit k) := by sorry
/-- Theorem B1.3. At positive frequency for nonempty finite-volume open factors of dimensions p ≥ 1 and q ≥ 2, let P be the finite integrated section perimeter of the second factor in a unit direction. If the Cheeger constant of the first factor is at least 32P divided by the volume of the second, the product deficit has the stated positive lower bound. -/
theorem thin_products {U A B : Domain} (hU : U.Splits A B)
    (hq : 2 ≤ B.dim) (e : Polya.Spectral.Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤)
    (hh : 32 * (B.sectionPerimeter e).toReal / B.size ≤ A.cheeger)
    {k : ℝ} (hk : 0 < k) :
    B.size/8 * A.loss (U.time k) ≤ U.deficit k ∧ 0 < B.size/8 * A.loss (U.time k) := by sorry
/-- Theorem B1.3. For nonempty finite-volume open factors of dimensions p ≥ 1 and q ≥ 2 with finite integrated section perimeter in a unit direction of the second factor, the explicit positive dilation range includes its upper endpoint at every positive frequency. -/
theorem dilation (A B : Domain) (hq : 2 ≤ B.dim) (e : Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤) (a : ℝ) (ha : 0 < a)
    (h : a ≤ A.iso * B.size / (32 * (B.sectionPerimeter e).toReal))
    {U : Domain} (hu : U.Splits (Half.dilated A ha) B) {k : ℝ} (hk : 0 < k) :
    B.size/8 * (Half.dilated A ha).loss (U.time k) ≤ U.deficit k ∧
      0 < B.size/8 * (Half.dilated A ha).loss (U.time k) := by sorry
/-- Theorem B1.3. The dilation endpoint is positive for nonempty finite-volume open factors of dimensions p ≥ 1 and q ≥ 2 with finite integrated section perimeter in a unit direction of the second factor. -/
theorem scale_positive (A B : Domain) (hq : 2 ≤ B.dim) (e : Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤) :
    0 < A.iso * B.size / (32 * (B.sectionPerimeter e).toReal) := by sorry
end Paper
namespace Polytope
variable {M : ℕ}
/-- Theorem A1.5. In dimension at least two and for each fixed facet bound, every positive error tolerance has a positive threshold for frequency times inradius on bounded full-dimensional open convex polytopes. The remainder uses Euclidean surface area. -/
theorem uniform_expansion (hd : 2 ≤ d) (M : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (P : Body d M) (k : ℝ),
      0 < k → K ≤ k * P.inradius →
      |(dirichletCount P.region (k^2) : ℝ) - Stretch.c d * vol P.region * k^d +
        Stretch.c (d-1) / 4 * Stretch.area P.region * k^(d-1)| ≤
        ε * Stretch.area P.region * k^(d-1) := by sorry
/-- Theorem A1.5. For M ≥ 4 and at most M facets in three dimensions, the uniform expansion, the positive-frequency gap under either large scaled volume or large aspect ratio, and the common high-index strict inequality hold on bounded full-dimensional open convex polytopes. -/
theorem polytope_three (hm : 4 ≤ M) :
    UniformWeyl 3 M ∧ UniformGap M ∧ HighIndex M := by sorry
end Polytope
namespace Paper
open Stretch Short Micro
variable {C : Family d}
/-- Theorem A1.1(i). Uniform positive lower bound on the rescaled deficit (1+sk)(c_d − N(k)/(V k^d)), where s is the smallest singular value and V the image volume, at positive frequency when the second largest singular value is sufficiently large relative to the smallest in dimension at least three over nonempty compact families of nonempty bounded smooth open sets. Given the smooth inputs. -/
theorem A1_1_two_long (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    (hd : 3 ≤ d) (hc : CompactFamily C) : Main C 2 := by sorry
/-- Theorem A1.1(ii). Uniform positive lower bound on the rescaled deficit (1+sk)(c_d − N(k)/(V k^d)), where s is the smallest singular value and V the image volume, at positive frequency when the largest singular value is sufficiently large relative to the smallest in dimension three over nonempty compact families of nonempty bounded smooth convex open sets. Given the smooth inputs. -/
theorem A1_1_convex (oneTerm : LocalDirichlet 3) (clusters : LocalSlices 3)
    (riesz : FrozenLaw 3) (trace : GraphTrace 3) (measures : DirichletMeasures 3)
    (paths : Propagates 3)
    {C : Family 3} (hc : CompactFamily C) (cv : ConvexFamily C) : Main C 1 := by sorry
/-- Theorem A1.1(iii). Uniform positive lower bound on the rescaled deficit (1+sk)(c_d − N(k)/(V k^d)), where s is the smallest singular value and V the image volume, at positive frequency when the largest singular value is sufficiently large relative to the smallest over nonempty compact families of nonempty bounded smooth planar open sets. Given the smooth inputs. -/
theorem A1_1_planar (oneTerm : LocalDirichlet 2) (clusters : LocalSlices 2)
    (riesz : FrozenLaw 2) (trace : GraphTrace 2) (measures : DirichletMeasures 2)
    (paths : Propagates 2)
    {C : Family 2} (hc : CompactFamily C) : Main C 1 := by sorry
/-- Theorem A1.1(iv). Uniform positive lower bound on the rescaled deficit (1+sk)(c_d − N(k)/(V k^d)), where s is the smallest singular value and V the image volume, at positive frequency for invertible linear images of the unit ball centered at zero in dimension at least two with sufficiently large longest-to-shortest axis ratio. Given the smooth inputs. -/
theorem A1_1_ball (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    (hd : 2 ≤ d) : Main {ball d} 1 := by sorry
/-- Theorem A1.2. Uniform two-term expansion in dimension at least two for nonempty compact families of nonempty bounded smooth open sets as both frequency and largest singular value of the stretching map diverge, with smallest singular value one. Given the smooth inputs. -/
theorem A1_2 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    (hd : 2 ≤ d) (hc : CompactFamily C) : Joint C := by sorry
/-- Theorem A1.3. Uniform two-term expansion in dimension at least two for ellipsoids with shortest semiaxis one, including translations, as frequency diverges. Given the smooth inputs. -/
theorem A1_3 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d) (hd : 2 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : Test d, x.U = ball d → x.short = 1 →
      K ≤ x.k → ∀ z : Euc d,
      let S := translateSet x.D z
      |count S x.k - c d * vol S * x.k ^ d +
        c (d-1)/4 * area S * x.k ^ (d-1)| ≤ ε * (vol S * x.k ^ (d-1)) := by sorry
/-- Theorem A1.4. For d ≥ 2, equivalence at positive frequencies of the half-order inequality on nonempty bounded convex open sets in dimension d−1, the fixed smooth convex stretching result in dimension d, and its uniform form on nonempty compact smooth convex families. Given the smooth inputs. -/
theorem A1_4 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    (hd : 2 ≤ d) : (HalfOrder d ↔ FixedConvex d) ∧ (FixedConvex d ↔ UniformConvex d) := by sorry
/-- Corollary A8.1. For d ≥ 3, the uniform bound for the rescaled deficit at positive frequencies holds for bounded smooth open sets sufficiently near the unit ball under the stated alternative for the singular values. Given the smooth inputs. -/
theorem A8_1 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d) (hd : 3 ≤ d) : Stable d := by sorry
open Infimum
/-- Proposition A5.1. For 1 ≤ q < d and nonempty compact families of nonempty bounded smooth open sets, normalize the shortest axis to one. The section densities are integrable. As L tends to infinity the infimum of the rescaled deficits at positive frequencies with q-th largest singular value at least L tends to the infimum of the profiles with at least q long directions. Positivity of every such profile at every positive frequency implies positivity of the limit. Given the smooth inputs. -/
theorem A5_1 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    {q : ℕ} (hc : CompactFamily C) (hq : 1 ≤ q) (hd : q < d) :
    (∀ U ∈ C, ∀ F : Frame d, ∀ k : ℝ, Integrable (F.density U k)) ∧
    (profiles C q).Nonempty ∧ BddBelow (profiles C q) ∧
    (∀ᶠ L in atTop, (deficits C q L).Nonempty ∧ BddBelow (deficits C q L)) ∧
    Tendsto (fun L : ℝ => sInf (deficits C q L)) atTop (𝓝 (sInf (profiles C q))) ∧
    ((∀ U ∈ C, ∀ F : Frame d, q ≤ F.p → ∀ k : ℝ, 0 < k → 0 < F.profile U k) →
      0 < sInf (profiles C q)) := by sorry
end Paper
end Polya
