-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PaperInputs
public import Stacks.PlanarSections

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open scoped ENNReal
open Polya.Spectral
namespace Polya
variable {d n : ℕ}
namespace Paper
/-- Theorem 1.3. Strict form inequality at every nonnegative cutoff for nonzero complex L² data of finite Fourier kinetic energy vanishing almost everywhere outside a positive-radius open ball in positive dimension. -/
theorem ball_estimate (hn : 1 ≤ n) : Ball.Estimate n := by
  exact Stacks.Paper.ball_estimate hn
/-- Theorem 1.1. In dimension at least two, the closed count is strictly below the volume bound at positive energies and the eigenvalue bound is strict at every positive index for nonempty finite-volume open sets with almost every section in one fixed direction empty or an open ball. -/
theorem ball_sections (hd : 2 ≤ d) {U : Set (Euc d)} (hu : IsFiniteVolOpen U)
    (hb : Ellipsoid.BallSections U) :
    Ellipsoid.StrictCount U ∧ Ellipsoid.StrictEigenvalues U := by
  exact Stacks.Paper.ball_sections hd hu hb
/-- Corollary 1.2. Strict count at positive energies and strict eigenvalue bounds at positive indices on translated open ellipsoids in dimension at least three with equal middle eigenvalues of the positive definite defining form. -/
theorem ellipsoids (hd : 3 ≤ d) {Q : QuadraticForm ℝ (Euc d)} (hp : Q.PosDef)
    (hm : Ellipsoid.MiddleEqual hd (Ellipsoid.eigenvalues (Ellipsoid.formOperator_symmetric Q)))
    (z : Euc d) :
    Ellipsoid.StrictCount (Ellipsoid.formEllipsoid Q z) ∧
    Ellipsoid.StrictEigenvalues (Ellipsoid.formEllipsoid Q z) := by
  exact Stacks.Paper.ellipsoids hd hp hm z
/-- Corollary 1.2. Strict count at positive energies and strict eigenvalue bounds at positive indices for every translated open ellipsoid defined by a positive definite quadratic form in dimension three. -/
theorem ellipsoids_three {Q : QuadraticForm ℝ (Euc 3)} (hp : Q.PosDef) (z : Euc 3) :
    Ellipsoid.StrictCount (Ellipsoid.formEllipsoid Q z) ∧
    Ellipsoid.StrictEigenvalues (Ellipsoid.formEllipsoid Q z) := by
  exact Stacks.Paper.ellipsoids_three hp z
/-- Corollary 1.2. Strict count at positive energies for all translated invertible linear images of the open unit ball in dimension three. -/
theorem affine_three (T : Euc 3 ≃ₗ[ℝ] Euc 3) (z : Euc 3) :
    Ellipsoid.StrictCount ((fun x => T x + z) '' Metric.ball (0 : Euc 3) 1) := by
  exact Stacks.Paper.affine_three T z
end Paper
namespace Paper
/-- Theorem B1.1. For a product of at least sixteen nonempty finite-volume open factors of positive dimension and k > 0, write d for the total dimension and V for the volume. The volume deficit V − N(k)/(c_d k^d) is at least the positive integrated resolvent loss at d/(12k²) divided by 1000. -/
theorem products {ι : Type} [Fintype ι] (A : ι → Domain) {U : Domain}
    (h : U.Product A) (hn : 16 ≤ Fintype.card ι) {k : ℝ} (hk : 0 < k) :
    U.loss (U.time k)/1000 ≤ U.deficit k ∧ 0 < U.loss (U.time k)/1000 := by
  exact Stacks.Paper.products (U := U.original) (fun i => (A i).original) h hn hk
/-- Theorem B1.2. For nonempty finite-volume open factors A and B of dimensions p ≥ 2 and q ≥ 1, evaluate both integrated losses at (p+q)/(12k²), k > 0. Multiply each by the other volume to give X and Y. The product volume deficit is at least (X+Y)/17 if A has nonnegative deficit throughout (0,k], or at least (X+Y)/24 if its deficit is at least minus its first mean deficit divided by 2000 throughout (0,k]. For q ≥ 2 the bound max(X−15Y,Y−15X) is unconditional. -/
theorem stability {U A B : Domain} (hp : 2 ≤ A.dim) (hs : U.Splits A B)
    {k : ℝ} (hk : 0 < k) :
    let X := B.size * A.loss (U.time k)
    let Y := A.size * B.loss (U.time k)
    ((∀ u : ℝ, 0 < u → u ≤ k → 0 ≤ A.deficit u) → (X+Y)/17 ≤ U.deficit k) ∧
    ((∀ u : ℝ, 0 < u → u ≤ k → -A.meanDeficit 1 u / 2000 ≤ A.deficit u) →
      (X+Y)/24 ≤ U.deficit k) ∧
    (2 ≤ B.dim → max (X-15*Y) (Y-15*X) ≤ U.deficit k) := by
  exact Stacks.Paper.stability (U := U.original) (A := A.original) (B := B.original) hp hs hk
/-- Theorem B1.3. At positive frequency for nonempty finite-volume open factors of dimensions p ≥ 1 and q ≥ 2, let P be the finite integrated section perimeter of the second factor in a unit direction. If the Cheeger constant of the first factor is at least 32P divided by the volume of the second, the product deficit has the stated positive lower bound. -/
theorem thin_products {U A B : Domain} (hU : U.Splits A B)
    (hq : 2 ≤ B.dim) (e : Polya.Spectral.Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤)
    (hh : 32 * (B.sectionPerimeter e).toReal / B.size ≤ A.cheeger)
    {k : ℝ} (hk : 0 < k) :
    B.size/8 * A.loss (U.time k) ≤ U.deficit k ∧ 0 < B.size/8 * A.loss (U.time k) := by
  exact Stacks.Paper.thin_products (U := U.original) (A := A.original) (B := B.original)
    hU hq e he hf hh hk
/-- Theorem B1.3. For nonempty finite-volume open factors of dimensions p ≥ 1 and q ≥ 2 with finite integrated section perimeter in a unit direction of the second factor, the explicit positive dilation range includes its upper endpoint at every positive frequency. -/
theorem dilation (A B : Domain) (hq : 2 ≤ B.dim) (e : Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤) (a : ℝ) (ha : 0 < a)
    (h : a ≤ A.iso * B.size / (32 * (B.sectionPerimeter e).toReal))
    {U : Domain} (hu : U.Splits (Half.dilated A ha) B) {k : ℝ} (hk : 0 < k) :
    B.size/8 * (Half.dilated A ha).loss (U.time k) ≤ U.deficit k ∧
      0 < B.size/8 * (Half.dilated A ha).loss (U.time k) := by
  exact Stacks.Paper.dilation A.original B.original hq e he hf a ha h (U := U.original) hu hk
/-- Theorem B1.3. The dilation endpoint is positive for nonempty finite-volume open factors of dimensions p ≥ 1 and q ≥ 2 with finite integrated section perimeter in a unit direction of the second factor. -/
theorem scale_positive (A B : Domain) (hq : 2 ≤ B.dim) (e : Euc B.dim) (he : ‖e‖ = 1)
    (hf : B.sectionPerimeter e ≠ ⊤) :
    0 < A.iso * B.size / (32 * (B.sectionPerimeter e).toReal) := by
  exact Stacks.Paper.scale_positive A.original B.original hq e he hf
end Paper
namespace Polytope
variable {M : ℕ}
/-- Theorem A1.5. In dimension at least two and for each fixed facet bound, every positive error tolerance has a positive threshold for frequency times inradius on bounded full-dimensional open convex polytopes. The remainder uses Euclidean surface area. -/
theorem uniform_expansion (hd : 2 ≤ d) (M : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (P : Body d M) (k : ℝ),
      0 < k → K ≤ k * P.inradius →
      |(dirichletCount P.region (k^2) : ℝ) - Stretch.c d * vol P.region * k^d +
        Stretch.c (d-1) / 4 * Stretch.area P.region * k^(d-1)| ≤
        ε * Stretch.area P.region * k^(d-1) := by
  intro ε hε
  obtain ⟨K,hK,ht⟩ := Stacks.Polytope.uniform_expansion hd M ε hε
  exact ⟨K,hK,fun P => ht P.original⟩
/-- Theorem A1.5. For M ≥ 4 and at most M facets in three dimensions, the uniform expansion, the positive-frequency gap under either large scaled volume or large aspect ratio, and the common high-index strict inequality hold on bounded full-dimensional open convex polytopes. -/
theorem polytope_three (hm : 4 ≤ M) :
    UniformWeyl 3 M ∧ UniformGap M ∧ HighIndex M := by
  obtain ⟨hw,⟨K,ε,hK,hε,hg⟩,⟨J,hJ,hj⟩⟩ := Stacks.Polytope.polytope_three hm Stacks.Paper.planar_count
  refine ⟨?_,⟨K,ε,hK,hε,fun P => hg P.original⟩,J,hJ,fun P => hj P.original⟩
  intro δ hδ
  obtain ⟨R,hR,ht⟩ := hw δ hδ
  exact ⟨R,hR,fun P => ht P.original⟩
end Polytope
namespace Paper
open Stretch Short Micro
variable {C : Family d}
/-- Theorem A1.1(i). Uniform positive lower bound on the rescaled deficit (1+sk)(c_d − N(k)/(V k^d)), where s is the smallest singular value and V the image volume, at positive frequency when the second largest singular value is sufficiently large relative to the smallest in dimension at least three over nonempty compact families of nonempty bounded smooth open sets. Given the smooth inputs. -/
theorem A1_1_two_long (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    (hd : 3 ≤ d) (hc : CompactFamily C) : Main C 2 := by
  exact main_iff.mpr (Stacks.Paper.A1_1_two_long oneTerm.original clusters.original riesz.original trace.original measures.original paths.original hd hc)
/-- Theorem A1.1(ii). Uniform positive lower bound on the rescaled deficit (1+sk)(c_d − N(k)/(V k^d)), where s is the smallest singular value and V the image volume, at positive frequency when the largest singular value is sufficiently large relative to the smallest in dimension three over nonempty compact families of nonempty bounded smooth convex open sets. Given the smooth inputs. -/
theorem A1_1_convex (oneTerm : LocalDirichlet 3) (clusters : LocalSlices 3)
    (riesz : FrozenLaw 3) (trace : GraphTrace 3) (measures : DirichletMeasures 3)
    (paths : Propagates 3)
    {C : Family 3} (hc : CompactFamily C) (cv : ConvexFamily C) : Main C 1 := by
  exact main_iff.mpr (Stacks.Paper.A1_1_convex oneTerm.original clusters.original riesz.original trace.original measures.original paths.original Stacks.Paper.planar_count hc cv)
/-- Theorem A1.1(iii). Uniform positive lower bound on the rescaled deficit (1+sk)(c_d − N(k)/(V k^d)), where s is the smallest singular value and V the image volume, at positive frequency when the largest singular value is sufficiently large relative to the smallest over nonempty compact families of nonempty bounded smooth planar open sets. Given the smooth inputs. -/
theorem A1_1_planar (oneTerm : LocalDirichlet 2) (clusters : LocalSlices 2)
    (riesz : FrozenLaw 2) (trace : GraphTrace 2) (measures : DirichletMeasures 2)
    (paths : Propagates 2)
    {C : Family 2} (hc : CompactFamily C) : Main C 1 := by
  exact main_iff.mpr (Stacks.Paper.A1_1_planar oneTerm.original clusters.original riesz.original trace.original measures.original paths.original hc)
/-- Theorem A1.1(iv). Uniform positive lower bound on the rescaled deficit (1+sk)(c_d − N(k)/(V k^d)), where s is the smallest singular value and V the image volume, at positive frequency for invertible linear images of the unit ball centered at zero in dimension at least two with sufficiently large longest-to-shortest axis ratio. Given the smooth inputs. -/
theorem A1_1_ball (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    (hd : 2 ≤ d) : Main {ball d} 1 := by
  exact main_iff.mpr (Stacks.Paper.A1_1_ball oneTerm.original clusters.original riesz.original trace.original measures.original paths.original hd)
/-- Theorem A1.2. Uniform two-term expansion in dimension at least two for nonempty compact families of nonempty bounded smooth open sets as both frequency and largest singular value of the stretching map diverge, with smallest singular value one. Given the smooth inputs. -/
theorem A1_2 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    (hd : 2 ≤ d) (hc : CompactFamily C) : Joint C := by
  intro ε hε
  obtain ⟨K,hK⟩ := Stacks.Paper.A1_2 oneTerm.original clusters.original riesz.original trace.original measures.original paths.original hd hc ε hε
  exact ⟨K,fun x => hK x.original⟩
/-- Theorem A1.3. Uniform two-term expansion in dimension at least two for ellipsoids with shortest semiaxis one, including translations, as frequency diverges. Given the smooth inputs. -/
theorem A1_3 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d) (hd : 2 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : Test d, x.U = ball d → x.short = 1 →
      K ≤ x.k → ∀ z : Euc d,
      let S := translateSet x.D z
      |count S x.k - c d * vol S * x.k ^ d +
        c (d-1)/4 * area S * x.k ^ (d-1)| ≤ ε * (vol S * x.k ^ (d-1)) := by
  intro ε hε
  obtain ⟨K,hK⟩ := Stacks.Paper.A1_3 oneTerm.original clusters.original riesz.original trace.original measures.original paths.original hd ε hε
  exact ⟨K,fun x => hK x.original⟩
/-- Theorem A1.4. For d ≥ 2, equivalence at positive frequencies of the half-order inequality on nonempty bounded convex open sets in dimension d−1, the fixed smooth convex stretching result in dimension d, and its uniform form on nonempty compact smooth convex families. Given the smooth inputs. -/
theorem A1_4 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d)
    (hd : 2 ≤ d) : (HalfOrder d ↔ FixedConvex d) ∧ (FixedConvex d ↔ UniformConvex d) := by
  obtain ⟨h₁,h₂⟩ := Stacks.Paper.A1_4 oneTerm.original clusters.original riesz.original trace.original measures.original paths.original hd
  exact ⟨h₁.trans fixed_iff.symm,fixed_iff.trans (h₂.trans uniform_iff.symm)⟩
/-- Corollary A8.1. For d ≥ 3, the uniform bound for the rescaled deficit at positive frequencies holds for bounded smooth open sets sufficiently near the unit ball under the stated alternative for the singular values. Given the smooth inputs. -/
theorem A8_1 (oneTerm : LocalDirichlet d) (clusters : LocalSlices d)
    (riesz : FrozenLaw d) (trace : GraphTrace d) (measures : DirichletMeasures d)
    (paths : Propagates d) (hd : 3 ≤ d) : Stable d := by
  obtain ⟨n,L,η,ε,hη,hε,ht⟩ := Stacks.Paper.A8_1 oneTerm.original clusters.original riesz.original trace.original measures.original paths.original hd
  exact ⟨n,L,η,ε,hη,hε,fun x => ht x.original⟩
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
      0 < sInf (profiles C q)) := by
  obtain ⟨hn,hb,he,ht,hp⟩ := Stacks.Paper.A5_1 oneTerm.original clusters.original riesz.original trace.original measures.original paths.original hc hq hd
  refine ⟨fun U hU F k => (Stacks.Infimum.approximate F.original (hc.2.1 U hU).1 k).1, ?_⟩
  simp_rw [profiles_eq,deficits_eq]
  exact ⟨hn,hb,he,ht,fun h => hp (fun U hU F => h U hU (frameOf F))⟩
end Paper
end Polya
