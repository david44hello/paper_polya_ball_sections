-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PolyDirections

@[expose] public noncomputable section
open Drum Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Stacks.Polytope
variable {d M : ℕ} {P : ℕ → Body d M} {k : ℕ → ℝ}

structure Sequence (P : ℕ → Body d M) (k : ℕ → ℝ) where
  R : ℝ
  large : 1 ≤ R
  Q : ∀ j, Sample (P j) (k j) R
  high : ∀ j, (k j)⁻¹ ≤ (P j).inradius
  limit : Tendsto (fun j => k j * (P j).inradius) atTop atTop
  G : Planes d M
  W : Compact (fun j => (Q j).H.walls) G R
  D : ℕ → Directions d M
  L : Directions d M
  unit : ∀ i j, ‖L i j‖ = 1
  converges : Tendsto D atTop (𝓝 L)
  meets : ∀ j, Meets (Q j).H.walls (D j)
  T : Bounded.Op d
  reverse : Tendsto (fun j => (Q j).H.x.reverseMap) atTop (𝓝 T)

/-- Extract all normal and edge directions before any small parameter
is chosen. One subsequence is used for every tolerance. -/
theorem prepare (hd : 2 ≤ d) (hk : ∀ j, 0 < k j)
    (ht : Tendsto (fun j => k j * (P j).inradius) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Sequence (P ∘ φ) (k ∘ φ)) := by
  obtain ⟨R,hR,h⟩ := positions d M hd
  let Q := fun j => (sample (h (P j) (k j) (hk j)).some).some
  obtain ⟨φ,G,hφ,hg⟩ := extract (W := fun j => (Q j).H.walls)
    (fun j => (Q j).H.walls_bound) (R := R) (by
      intro j
      rw [← (Q j).H.walls_eq]
      exact (Q j).H.outside)
  obtain ⟨ψ,D,L,hψ,hc,hu,hl⟩ := extract_directions hd (fun j => (Q (φ j)).H.walls)
  obtain ⟨ξ,T,hξ,hT⟩ := Stretch.reverse_limit (fun j => (Q (φ (ψ j))).H.x)
  have hr := hφ.comp (hψ.comp hξ)
  obtain ⟨β,hβ,hb⟩ := extraction_of_frequently_atTop
    (((ht.comp hr.tendsto_atTop).eventually (eventually_ge_atTop 1)).frequently)
  let ρ := φ ∘ ψ ∘ ξ ∘ β
  have hρ : StrictMono ρ := hφ.comp (hψ.comp (hξ.comp hβ))
  refine ⟨ρ,hρ,⟨⟨R,hR,fun j => Q (ρ j),?_,ht.comp hρ.tendsto_atTop,G,
    hg.comp (hψ.comp (hξ.comp hβ)),D ∘ ξ ∘ β,L,hu,hl.comp (hξ.comp hβ).tendsto_atTop,
    fun j => hc _,T,hT.comp hβ.tendsto_atTop⟩⟩⟩
  intro j
  exact (inv_le_iff_one_le_mul₀ (hk (ρ j))).mpr (by rw [mul_comm]; exact hb j)

namespace Sequence
variable (S : Sequence P k)

def patches (j) := (S.Q j).patches
def charts (j) : Charts (S.patches j) := (S.Q j).charts (S.high j)
def center (j) (i : Fin (S.Q j).net.n) := (S.Q j).H.origin ((S.Q j).net.c i)

theorem center_limit {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (i : (n : ℕ) → Fin (S.Q (φ n)).net.n) {a : Euc d}
    (ha : Tendsto (fun n => S.center (φ n) (i n)) atTop (𝓝 a)) :
    a ∈ closure (cell S.G) := by
  rw [cell_closure]
  intro l
  have hg := tendsto_pi_nhds.mp (S.W.comp hφ).limit l
  exact le_of_tendsto' (hg.inner ha) fun n =>
    (cell_closure _ _).mp ((S.Q _).H.origin_closure ((S.Q _).net.mem (i n))) l

theorem center_subseq {φ : ℕ → ℕ} (i : (n : ℕ) → Fin (S.Q (φ n)).net.n) :
    ∃ (a : Euc d) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun n => S.center (φ (ψ n)) (i (ψ n))) atTop (𝓝 a) := by
  obtain ⟨a,_,ψ,hψ,ht⟩ := (isCompact_closedBall (0 : Euc d) S.R).tendsto_subseq
    (x := fun n => S.center (φ n) (i n)) (by
      intro n
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (S.Q _).H.origin_norm ((S.Q _).net.mem _))
  exact ⟨a,ψ,hψ,ht⟩

def localPoint (j) (i : Fin (S.Q j).net.n) (v : Euc d) :=
  (S.Q j).net.c i + (S.Q j).H.x.short • v

theorem local_eq (j) (i : Fin (S.Q j).net.n) (v : Euc d) :
    (S.Q j).H.origin (S.localPoint j i v) =
      S.center j i + (S.Q j).H.x.reverseMap v := by
  unfold center localPoint Position.origin
  rw [add_sub_right_comm,map_add,map_smul]
  rfl

theorem local_limit {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {i : (n : ℕ) → Fin (S.Q (φ n)).net.n} {a : Euc d}
    (ha : Tendsto (fun n => S.center (φ n) (i n)) atTop (𝓝 a))
    {z : ℕ → Euc d} {b : Euc d} (hz : Tendsto z atTop (𝓝 b)) :
    Tendsto (fun n => (S.Q (φ n)).H.origin (S.localPoint (φ n) (i n) (z n)))
      atTop (𝓝 (a + S.T b)) := by
  simp_rw [S.local_eq]
  exact ha.add (Boxes.evaluate (S.reverse.comp hφ.tendsto_atTop) hz)

theorem clear {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {i : (n : ℕ) → Fin (S.Q (φ n)).net.n} {a : Euc d}
    (ha : Tendsto (fun n => S.center (φ n) (i n)) atTop (𝓝 a))
    {z : ℕ → Euc d} {b : Euc d} (hz : Tendsto z atTop (𝓝 b))
    (hb : a + S.T b ∉ exceptionalPlanes S.G S.L) :
    ∀ᶠ n in atTop, (S.Q (φ n)).H.origin (S.localPoint (φ n) (i n) (z n)) ∉
      crossings (S.Q (φ n)).H.walls :=
  away_from_planes (S.W.comp hφ).limit (S.converges.comp hφ.tendsto_atTop)
    (fun n => S.meets (φ n)) (S.local_limit hφ ha hz) hb

end Sequence
end Stacks.Polytope
