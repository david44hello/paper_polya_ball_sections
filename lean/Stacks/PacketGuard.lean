-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketBundle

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

/-- The cost of removing bad directions is governed by the positive guard. -/
structure Guard (f : ℝ → ℝ) (a : ℝ) (g : ℝ → ℝ) (b : ℝ) : Prop where
  test : Profile f a
  bound : Profile g b
  le : ∀ s, |f s| ≤ 2 * g s

theorem Guard.self (H : Guard f a g b) : Guard g b g b := by
  refine ⟨H.bound,H.bound,fun s => ?_⟩
  have h : 0 ≤ g s := by linarith [H.le s,abs_nonneg (f s)]
  rw [abs_of_nonneg h]
  linarith

theorem Guard.dominates (H : Guard f a g b) (hv : v ∈ testFunctions univ)
    (hs : tsupport v ⊆ closedBall c δ)
    (hd : closedBall c (δ+Real.sqrt d*A) ⊆ D) (ha : 2*π*b < A) (q : ℝ) (p : Euc d) :
    |response S v (edges f q) p| ≤ 2 * freeResponse v (edges g q) p := by
  rw [← response_free S hv hs hd H.bound ha]
  exact response_le S hv (H.test.test q) (H.test.edge_rapid q) (H.bound.test q)
    (H.bound.edge_rapid q) (edge_domination H.le q) p

theorem Guard.bundle_le (H : Guard f a g b) (hv : v ∈ testFunctions univ)
    (hs : tsupport v ⊆ closedBall c δ)
    (hd : closedBall c (δ+Real.sqrt d*A) ⊆ D) (ha : 2*π*b < A) (hq : 1 ≤ q) (ω : Direction d) :
    |bundle S v f q ω| ≤ 2 * bundle S v g q ω := by
  obtain ⟨C,hC,hb⟩ := angle_cost hv H.bound
  have h := response_free S hv hs hd H.bound ha q
  have he : response S v (edges g q) = freeResponse v (edges g q) := funext h
  have hi : Integrable (byAngle (response S v (edges g q)) q ω) := by
    apply (integrable_inv_one_add_sq.const_mul C).mono'
      (angle_meas (response_meas S hv _) q ω).aestronglyMeasurable
    rw [he]
    exact .of_forall fun s => by rw [Real.norm_eq_abs];exact hb q hq ω s
  rw [bundle,bundle,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul 2) (.of_forall fun s => ?_)
  rw [Real.norm_eq_abs]
  exact angle_compare S hv H.test H.bound H.le (zero_lt_one.trans_le hq) ω s

variable (T : ∀ j, Patch.Spectrum (P j).region (Q j))

theorem Guard.bound_limit {U : ℕ → Set (Euc d)}
    (T : ∀ j, Patch.Spectrum (U j) (Q j)) (H : Guard f a g b) (hv : v ∈ testFunctions univ)
    (hs : tsupport v ⊆ closedBall c δ) (ha : 2*π*b < A)
    (hd : ∀ᶠ j in atTop, closedBall c (δ+Real.sqrt d*A) ⊆ U j)
    (hQ : Tendsto Q atTop atTop) (ω : Direction d) :
    Tendsto (fun j => bundle (T j) v g (Q j) ω) atTop (𝓝 ((∫ x, v x ^ 2) * ∫ s, g s)) := by
  refine radial_dct hv H.bound H.bound hQ ω (fun j => response (T j) v (edges g (Q j)))
    (fun j => response_meas _ hv _) (hd.mono fun j hj => H.self.dominates (T j) hv hs hj ha _) ?_
  intro s
  apply tendsto_const_nhds.congr'
  filter_upwards [hd] with j hj
  exact (sub_eq_zero.mpr (response_free (T j) hv hs hj H.bound ha _ _)).symm

theorem Route.bundle_limit (L : Route P c ω.val δ a) (H : Guard f a g b)
    (hv : v ∈ testFunctions univ) (hs : tsupport v ⊆ closedBall 0 δ) (ha : 2*π*b < A)
    (hd : ∀ᶠ j in atTop, closedBall c (δ+Real.sqrt d*A) ⊆ (P j).region)
    (hQ : Tendsto Q atTop atTop) :
    Tendsto (fun j => bundle (T j) (spot c v) f (Q j) ω) atTop
      (𝓝 ((∫ x, v x ^ 2) * ∫ s, f s)) := by
  have hu := spot_test c hv
  rw [← integral_sub_right_eq_self (fun x => v x ^ 2) c]
  exact radial_dct hu H.test H.bound hQ ω (fun j => response (T j) (spot c v) (edges f (Q j)))
    (fun j => response_meas _ hu _) (hd.mono fun j hj =>
      H.dominates (T j) hu (spot_support c hs) hj ha _) fun s =>
        L.response_limit T (unit ω) hv hs (center_limit hQ s) H.test

end Stacks.Packets
