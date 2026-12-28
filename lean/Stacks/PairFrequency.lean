-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.Ball
public import Drum.Proofs.ProjectionCompact
public import Drum.Proofs.AxialReal
public import Stacks.PairStationary
@[expose] public noncomputable section

open Drum Drum.Projection MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace Stacks.Pair
open Stationary
variable {n : ℕ} {S : Set (Euc n)} {u v : H n} {a : ℝ}


/-- Real bilinear variation at angular frequency p. The second pair is
the variation, with no reality or symmetry condition. -/
def value (a : ℝ) (p : Euc n) (V Z X Y : ℂ) : ℝ :=
  (‖p‖^2-a^2)*⟪V,X⟫ + hemisphereSymbol a p * (⟪V,Y⟫ + ⟪X,Z⟫) - ⟪Z,Y⟫

theorem real_inner (u v : H n) : ⟪u,v⟫ = (inner ℂ u v).re := by
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ (integral_re (L2.integrable_inner (𝕜 := ℂ) u v))
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_eq_re_inner ℂ _ _)

theorem inner_hat (u v : H n) : ⟪fourierL2 n u,fourierL2 n v⟫ = ⟪u,v⟫ := by
  rw [real_inner,real_inner u,(fourierL2 n).inner_map_map]

theorem mask_inner (hs : MeasurableSet S) (u v : H n) :
    ⟪indicatorL2 S hs u,v⟫ = ⟪u,indicatorL2 S hs v⟫ := by
  rw [real_inner,real_inner u,inner_indicatorL2]

theorem transform_output (hs : MeasurableSet S) (u v : H n) (a : ℝ) :
    ⟪output hs a u,output hs a v⟫ =
      ⟪fourierL2 n (ballFourierMultiplier n a (decode n v)),fourierL2 n (output hs a u)⟫ := by
  rw [inner_hat,real_inner_comm (output hs a u),output_apply,output_apply,
    mask_inner, indicatorL2_idem,mask_inner]

theorem weight_eq (u : H n) : ∀ᵐ ξ, u ξ = W ξ • low u ξ := by
  filter_upwards [lowEq u] with ξ hx
  rw [hx,smul_inv_smul₀ (Wpos ξ).ne']

theorem multiplier_freq (a : ℝ) (v : H n) :
    ∀ᵐ ξ, fourierL2 n (ballFourierMultiplier n a (decode n v)) ξ =
      hemisphereSymbol a ((2*Real.pi) • ξ) • low v ξ := by
  filter_upwards [fourier_ballFourierMultiplier a (decode n v)] with ξ hx
  rw [hx,decoded,rescaledHemisphere,Complex.real_smul]

theorem Wsq (ξ : Euc n) : W ξ ^ 2 = 1 + ‖(2*Real.pi) • ξ‖^2 := by
  rw [W,Real.sq_sqrt (by unfold kinetic; positivity),kinetic,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

/-- The spectral variation on an actual stationary pair vanishes against
arbitrary weighted-transform variations supported on the same set. -/
theorem frequency {hs : MeasurableSet S} (h : Stationary hs a u)
    {w y : H n} (hw : Supported S w) (hy : Supported S y) :
    let Z := fourierL2 n (output hs a u)
    let f := fun ξ => value a ((2*Real.pi) • ξ) (low u ξ) (Z ξ) (low w ξ) (low y ξ)
    Integrable f ∧ (∫ ξ, f ξ) = 0 := by
  let Z := fourierL2 n (output hs a u)
  let B := fun v => fourierL2 n (ballFourierMultiplier n a (decode n v))
  let F := fun ξ => value a ((2*Real.pi) • ξ) (low u ξ) (Z ξ) (low w ξ) (low y ξ)
  have hA := L2.integrable_inner (𝕜 := ℝ) u w
  have hB := L2.integrable_inner (𝕜 := ℝ) (low u) (low w)
  have hC := L2.integrable_inner (𝕜 := ℝ) (B u) (low y)
  have hD := L2.integrable_inner (𝕜 := ℝ) (B w) Z
  have hE := L2.integrable_inner (𝕜 := ℝ) Z (low y)
  let g := fun ξ => ⟪u ξ,w ξ⟫ - (1+a^2)*⟪low u ξ,low w ξ⟫ +
    (⟪B u ξ,low y ξ⟫ + ⟪B w ξ,Z ξ⟫) - ⟪Z ξ,low y ξ⟫
  have hg : Integrable g := ((hA.sub (hB.const_mul _)).add (hC.add hD)).sub hE
  have he : g =ᵐ[volume] F := by
    filter_upwards [weight_eq u,weight_eq w,multiplier_freq a u,multiplier_freq a w]
      with ξ hu' hw' hbu hbw
    dsimp only [g,B,F,value]
    rw [hu',hw',hbu,hbw,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_left,real_inner_smul_left,← mul_assoc,← sq,Wsq]
    ring
  refine ⟨hg.congr he,?_⟩
  change (∫ ξ, F ξ) = 0
  rw [← integral_congr_ae he]
  have hzero : ⟪B u,low y⟫ = ⟪Z,low y⟫ := by
    rw [← decoded]
    unfold Z B
    rw [inner_hat,inner_hat,output_apply,mask_inner,(mask_iff hs).mp hy]
  have hw' := h.2.2.2.2 w hw
  rw [bilinear, transform_output] at hw'
  have hAB : Integrable (fun ξ => ⟪u ξ,w ξ⟫ - (1+a^2)*⟪low u ξ,low w ξ⟫) :=
    hA.sub (hB.const_mul _)
  have hCD : Integrable (fun ξ => ⟪B u ξ,low y ξ⟫ + ⟪B w ξ,Z ξ⟫) := hC.add hD
  have hABCD : Integrable (fun ξ => ⟪u ξ,w ξ⟫ - (1+a^2)*⟪low u ξ,low w ξ⟫ +
      (⟪B u ξ,low y ξ⟫ + ⟪B w ξ,Z ξ⟫)) := hAB.add hCD
  unfold g
  rw [integral_sub hABCD hE,integral_add hAB hCD,
    integral_sub hA (hB.const_mul _),integral_const_mul,integral_add hC hD]
  change ⟪u,w⟫ - (1+a^2)*⟪low u,low w⟫ + (⟪B u,low y⟫ + ⟪B w,Z⟫) - ⟪Z,low y⟫ = 0
  rw [hzero]
  change ⟪u,w⟫ - (1+a^2)*⟪low u,low w⟫ + ⟪B w,Z⟫ = 0 at hw'
  linarith only [hw']

end Stacks.Pair
