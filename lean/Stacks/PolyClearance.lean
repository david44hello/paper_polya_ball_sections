-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyReduction

@[expose] public noncomputable section
open Drum Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Stacks.Polytope.Sequence
variable {d M : ℕ} {P : ℕ → Body d M} {k : ℕ → ℝ} (S : Sequence P k)

/-- Use only subsequential limits of actual intersections, with the
subsequence fixed before forming this exceptional set. -/
def seams (φ : ℕ → ℕ) : Set (Euc d) :=
  {b | ∃ (ψ : ℕ → ℕ) (w : ℕ → Euc d), StrictMono ψ ∧
    (∀ n, w n ∈ crossings (S.Q (φ (ψ n))).H.walls) ∧ Tendsto w atTop (𝓝 b)}

theorem thin {φ : ℕ → ℕ} (hφ : StrictMono φ) : S.seams φ ⊆ exceptionalPlanes S.G S.L := by
  rintro b ⟨ψ,w,hψ,hw,ht⟩
  by_contra hn
  have ha := away_from_planes (S.W.comp (hφ.comp hψ)).limit
    (S.converges.comp (hφ.comp hψ).tendsto_atTop) (fun n => S.meets (φ (ψ n))) ht hn
  obtain ⟨n,hn'⟩ := ha.exists
  exact hn' (hw n)

def size (j : ℕ) (i : Fin (S.Q j).net.n) :=
  (S.patches j).g i / (S.Q j).H.x.short

theorem size_le (j) (i : Fin (S.Q j).net.n) : S.size j i ≤ S.R :=
  (div_le_iff₀' (S.Q j).H.x.short_pos).mpr (((S.Q j).H.g_le (S.high j) _).trans (S.Q j).H.upper)

theorem separated (j) (i : Fin (S.Q j).net.n) (h : (k j)⁻¹ < (S.patches j).g i)
    {w : Euc d} (hw : w ∈ crossings (S.Q j).H.walls) :
    S.size j i ≤ dist (S.center j i) w := by
  let H := (S.Q j).H
  let c := (S.Q j).net.c i
  have hg : H.g c ≤ Metric.infDist (H.back c) H.edges := by
    have he : H.g c = min (P j).inradius (Metric.infDist (H.back c) H.edges) :=
      max_eq_right (lt_of_not_ge fun h' => h.not_ge (max_le le_rfl h')).le
    exact he.le.trans (min_le_right _ _)
  have hl := hg.trans (Metric.infDist_le_dist_of_mem (show H.x.short • w ∈ H.edges from ⟨w,hw,rfl⟩))
  rw [Position.back,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_of_nonneg H.x.short_pos.le,← dist_eq_norm] at hl
  exact (div_le_iff₀' H.x.short_pos).mpr hl

/-- Distance to each actual limiting seam is at least the limiting
dimensionless scale. The larger set of exceptional planes is used only
for the rank calculation. -/
theorem clearance {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {i : (n : ℕ) → Fin (S.Q (φ n)).net.n} {a : Euc d} {r δ : ℝ} (hd : 0 < δ)
    (hi : ∀ n, δ * (P (φ n)).inradius < (S.patches (φ n)).g (i n))
    (ha : Tendsto (fun n => S.center (φ n) (i n)) atTop (𝓝 a))
    (hr : Tendsto (fun n => S.size (φ n) (i n)) atTop (𝓝 r)) :
    ∀ b ∈ S.seams φ, r ≤ dist a b := by
  rintro b ⟨ψ,z,hψ,hz,hb⟩
  refine le_of_tendsto_of_tendsto (hr.comp hψ.tendsto_atTop)
    ((ha.comp hψ.tendsto_atTop).dist hb) ?_
  filter_upwards [(S.limit.comp (hφ.comp hψ).tendsto_atTop).eventually
    (eventually_ge_atTop δ⁻¹)] with n hn
  apply S.separated _ _ _ (hz n)
  refine lt_of_le_of_lt ?_ (hi (ψ n))
  rw [inv_le_iff_one_le_mul₀ (S.Q _).H.k_pos]
  have ht : δ⁻¹ ≤ k (φ (ψ n)) * (P (φ (ψ n))).inradius := hn
  exact (inv_le_iff_one_le_mul₀ hd).mp ht |>.trans_eq (by ring)

theorem margin {φ : ℕ → ℕ} {a : Euc d} {r : ℝ} (hr : 0 < r)
    (hc : ∀ b ∈ S.seams φ, r ≤ dist a b)
    {z : Euc d} (hz : ‖z‖ ≤ 6 * shrinkFactor S.R * r) :
    a + S.T z ∉ S.seams φ := by
  intro h
  have hm := hc _ h
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left] at hm
  have hu := S.T.le_opNorm z
  rw [Stretch.reverse_unit S.reverse,one_mul] at hu
  have ht := (factor_bounds S.large).2.1
  linarith [mul_le_mul_of_nonneg_right ht hr.le]

end Stacks.Polytope.Sequence
