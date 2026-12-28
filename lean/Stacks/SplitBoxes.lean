-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.BoundedVolume
public import Stacks.StretchAxes
public import Stacks.SplitCharts

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff
namespace Stacks.Splitting
open Stretch

variable {m p d : ℕ} {U : Set (Euc d)} {x : ℕ → Test d}


/-- The residual box comparisons for an already fixed splitting. The
finite coordinates, the moving charts and their limit have all been
chosen. The input concerns only the two spectral comparisons and the
convergence of their densities at regular heights. -/
def Comparisons (d : ℕ) : Prop :=
  ∀ (x : ℕ → Test d) (U : Stretch.Domain d) (F : Frame d) (k : ℝ),
    Limit x U → 0 < k → Tendsto (fun j => (x j).freq) atTop (𝓝 k) →
    ∀ C : ℕ → (Euc F.m × Euc F.p) ≃L[ℝ] Euc d, ∀ L : ℕ → Fin F.p → ℝ,
    (∀ z, Tendsto (fun j => C j z) atTop (𝓝 (F.chart z))) →
    (∀ i, Tendsto (fun j => L j i) atTop atTop) →
    (∀ᶠ j in atTop, (∀ i, 0 < L j i) ∧ ∀ v w,
      ‖Bounded.normalized (x j) (C j (v,w))‖^2 =
        ‖v‖^2 + ∑ i : Fin F.p, (L j i)^2 * (w i)^2) →
    Nonempty (Brackets
      (fun j => count (x j).D (x j).k / ∏ i, L j i) (F.density U k))

theorem split_comp (hs : Split x p) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Split (x ∘ φ) p :=
  ⟨hs.hp,hs.hd,fun i hi hi' => (hs.long i hi hi').comp hφ,
    fun i hi hi' => (hs.finite i hi hi').comp hφ⟩

theorem jacobian (a : Test d) (p : ℕ) :
    (∏ i : Fin p, a.ratio (p-i.val)) = a.jacobian p := by
  rw [Test.jacobian, ← Fin.prod_univ_eq_prod_range (fun i => a.ratio (i+1))]
  refine Fintype.prod_equiv Fin.revPerm _ _ ?_
  intro i
  change a.ratio (p-i.val) = a.ratio (i.rev.val+1)
  congr 1
  simp
  omega

theorem aligned_boxes (h : Comparisons d) {F : Frame d} {k : ℝ}
    (hu : Limit x U) (hs : Split x F.p) (ha : Aligned x F) (hk : 0 < k)
    (ht : Tendsto (fun j => (x j).freq) atTop (𝓝 k)) :
    Nonempty (Brackets
      (fun j => count (x j).D (x j).k / (x j).jacobian F.p) (F.density U k)) := by
  have hb := h x U F k hu hk ht (fun j => moving F.dim (x j))
    (fun j i => (x j).ratio (F.p-i.val)) ha.2
    (fun i => hs.long _ (by omega) (Nat.sub_le _ _))
    (Eventually.of_forall fun j => ⟨fun i => zero_lt_one.trans_le
      ((x j).ratio_ge ((Nat.sub_le _ _).trans hs.hd.le)),moving_metric F.dim (x j)⟩)
  simpa only [jacobian] using hb

theorem boxes (h : Comparisons d) : SplitBoxes d := by
  intro x U p k hu hs hk ht
  obtain ⟨F,φ,rfl,hφ,ha⟩ := select hs
  exact ⟨F,φ,rfl,hφ,ha.1,limit_volume F (hu.comp hφ) ha.1,
    aligned_boxes h (hu.comp hφ) (split_comp hs hφ) ha hk (ht.comp hφ.tendsto_atTop)⟩

end Stacks.Splitting
