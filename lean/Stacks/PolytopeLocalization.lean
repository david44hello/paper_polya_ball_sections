-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.PolytopePatches

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped Pointwise RealInnerProductSpace

namespace Stacks.Polytope

/-! ### Edge tubes and the subsequence form of localization -/

open scoped ContDiff

variable {d M n : ℕ} {P : Body d M} {k : ℝ}

/-- Pull back the distance to the edge set by a contraction, cap at the
inradius, and impose the wavelength floor. -/
def scale (k r : ℝ) (F : Euc d → Euc d) (S : Set (Euc d)) (x : Euc d) :=
  max k⁻¹ (min r (Metric.infDist (F x) S))

theorem scale_lipschitz (k r : ℝ) {F : Euc d → Euc d} (hF : LipschitzWith 1 F)
    (S : Set (Euc d)) : LipschitzWith 1 (scale k r F S) := by
  have h : LipschitzWith 1 (fun x => Metric.infDist (F x) S) := by
    simpa only [one_mul,Function.comp_def] using (Metric.lipschitz_infDist_pt S).comp hF
  exact (h.const_min r).const_max k⁻¹

/-- The disjoint balls are smaller than the supports' enclosing balls.
The map F represents the return to the unstretched coordinates. -/
structure Charts (L : Patches P k n) where
  center : Fin n → Euc d
  σ : ℝ
  positive : 0 < σ
  small : σ ≤ 1
  F : Euc d → Euc d
  contraction : LipschitzWith 1 F
  edges : Set (Euc d)
  scales : ∀ i, L.g i = scale k P.inradius F edges (center i)
  smooth : ∀ i, ContDiff ℝ ∞ (L.ψ i)
  local_support : ∀ i, tsupport (L.ψ i) ⊆ Metric.ball (center i) (5 * σ * L.g i)
  disjoint : Pairwise fun i j =>
    Disjoint (Metric.ball (center i) (σ * L.g i)) (Metric.ball (center j) (σ * L.g j))
  box : Set (Euc d)
  bounded : Bornology.IsBounded box
  contains : ∀ i, Metric.ball (center i) (σ * L.g i) ⊆ box

namespace Charts

variable {L : Patches P k n} (D : Charts L)

def balls (s : Finset (Fin n)) :=
  ⋃ i ∈ s, Metric.ball (D.center i) (D.σ * L.g i)

def tube (t : ℝ) := {x ∈ D.box | Metric.infDist (D.F x) D.edges ≤ 2*t}

def factor := unitBallVol d * D.σ^d

theorem factor_pos : 0 < D.factor := by
  have hu : 0 < unitBallVol d :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc d) zero_lt_one).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  exact mul_pos hu (pow_pos D.positive d)

theorem balls_volume (hd : 0 < d) (s : Finset (Fin n)) :
    vol (D.balls s) = D.factor * ∑ i ∈ s, L.g i^d :=
  full_balls_volume hd s D.center L.g L.positive D.positive
    (fun _ _ _ _ hij => D.disjoint hij)

theorem balls_subset (s : Finset (Fin n)) : D.balls s ⊆ D.box :=
  iUnion₂_subset fun i _ => D.contains i

/-- Estimate the full balls, including the portion outside the body. -/
theorem balls_in_tube (s : Finset (Fin n)) {t : ℝ} (ht : t < P.inradius)
    (hs : ∀ i ∈ s, L.g i ≤ t) : D.balls s ⊆ D.tube t := by
  intro x hx
  refine ⟨D.balls_subset s hx,?_⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
  have hg := hs i hi
  have he : Metric.infDist (D.F (D.center i)) D.edges ≤ t := by
    rw [D.scales, scale] at hg
    exact (min_le_iff.mp (le_max_right _ _ |>.trans hg)).resolve_left ht.not_ge
  have hdist : dist (D.F x) (D.F (D.center i)) ≤ t := by
    have hle := D.contraction.dist_le_mul x (D.center i)
    simp only [NNReal.coe_one,one_mul] at hle
    exact hle.trans ((Metric.mem_ball.mp hx).le.trans
      ((mul_le_of_le_one_left (L.positive i).le D.small).trans hg))
  exact Metric.infDist_le_infDist_add_dist.trans
    ((add_le_add he hdist).trans_eq (by ring))

/-- Geometric and analytic inputs before packing. For a fixed edge cutoff δ,
the exceptional projected neighborhood may be shrunk until its full balls
meet the critical cost ηδ. The refined bound is per retained patch. -/
structure Bounds (A δ η : ℝ) (bad : Finset (Fin n)) : Prop where
  bulk : vol D.box ≤ D.factor * (A * P.surface * P.inradius)
  edges : ∀ t : ℝ, 0 < t → t ≤ δ * P.inradius →
    vol (D.tube t) ≤ D.factor * (A * P.surface / P.inradius * t^2)
  critical : vol (D.balls bad) ≤ D.factor * (η * (δ * P.inradius) * P.surface)
  rough : ∀ i, |L.error i| ≤ A * k^(d-1) * L.g i^(d-1)
  retained : ∀ i, δ * P.inradius < L.g i → i ∉ bad →
    |L.error i| ≤ η * k^(d-1) / P.inradius * L.g i^d

theorem estimates (hd : 0 < d) {A δ η : ℝ} {bad : Finset (Fin n)} (hδ : δ < 1/4)
    (h : D.Bounds A δ η bad) : L.Estimates A δ η bad := by
  refine ⟨h.rough,?_,?_,?_,h.retained⟩
  · intro s t ht hr hs
    apply le_of_mul_le_mul_left _ D.factor_pos
    rw [← D.balls_volume hd]
    have hlt := hr.trans_lt (mul_lt_of_lt_one_left P.radius_pos (show δ < 1 by linarith))
    refine le_trans ?_ (h.edges t ht hr)
    exact measureReal_mono (D.balls_in_tube s hlt hs)
      (D.bounded.subset (show D.tube t ⊆ D.box from fun _ hx => hx.1)).measure_lt_top.ne
  · apply le_of_mul_le_mul_left _ D.factor_pos
    rw [← D.balls_volume hd]
    exact h.critical
  · apply le_of_mul_le_mul_left _ D.factor_pos
    rw [← D.balls_volume hd]
    exact (measureReal_mono (D.balls_subset _) D.bounded.measure_lt_top.ne).trans h.bulk

end Charts


/-- High-frequency input in subsequence form. Both the packing constant and
the frequency beyond which the charts work may depend on the subsequence.
Later files prove the required compactness and wave estimates. See `localization` in `PolyReduction.lean` and `two_term` in `FlightWeyl.lean`. -/
def Localization (d M : ℕ) : Prop :=
  ∀ (P : ℕ → Body d M) (k : ℕ → ℝ), (∀ j, 0 < k j) →
    Tendsto (fun j => k j * (P j).inradius) atTop atTop →
    ∃ (φ : ℕ → ℕ) (A : ℝ), StrictMono φ ∧ 0 < A ∧
      ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
        ∃ (n : ℕ) (L : Patches (P (φ j)) (k (φ j)) n) (D : Charts L)
          (bad : Finset (Fin n)), D.Bounds A δ η bad

/-- Theorem A1.5, first conclusion, conditional on the localized inputs.
A violation of uniformity supplies a sequence on which no subsequence
can meet the estimates. First choose the edge cutoff, then the critical
cost and retained-patch error, and finally take a sufficiently late term. -/
theorem uniformWeyl_of_localization (hd : 2 ≤ d) (hl : Localization d M) :
    UniformWeyl d M := by
  intro ε hε
  by_contra! h
  have bad (j : ℕ) := h (j+1) (by positivity)
  choose P k hk hq hbad using bad
  have hlim : Tendsto (fun j => k j * (P j).inradius) atTop atTop :=
    tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ))
      (fun j => (le_add_of_nonneg_right zero_le_one).trans (hq j)) tendsto_natCast_atTop_atTop
  obtain ⟨φ,A,_,hA,H⟩ := hl P k hk hlim
  let δ := min (1/8 : ℝ) (ε / (8 * A^2))
  let η := ε / (4 * A)
  have hδ : 0 < δ := by unfold δ; positivity
  have hη : 0 < η := by unfold η; positivity
  have hδ' : δ < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨j,n,L,D,s,he⟩ := (H δ hδ hδ' η hη).exists
  have est := D.estimates (by omega) hδ' he
  refine (hbad (φ j)).not_ge ((L.global_error (by omega) (hk _) hA hδ hη est).trans ?_)
  apply mul_le_mul_of_nonneg_right _ ((P _).wall_pos (hk _)).le
  have hle : δ * (8 * A^2) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have heq : η * (4 * A) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end Stacks.Polytope
end
