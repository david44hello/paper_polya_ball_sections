-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.SeparationContraction

@[expose] public section

open Drum Drum.Projection Drum.UpperTrial MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section
namespace Stacks.Separation

/-- For the nonnegative Parseval series the pointwise sum is an integrable majorant. -/
theorem integrate_series {d : ℕ} {F : ℕ → Euc d → ℝ} {G : Euc d → ℝ}
    (hm : ∀ n, Continuous (F n)) (hn : ∀ n x, 0 ≤ F n x)
    (hi : Integrable G) (hs : ∀ x, HasSum (fun n => F n x) (G x)) :
    HasSum (fun n => ∫ x, F n x) (∫ x, G x) := by
  have he : (fun x => ∑' n, F n x) = G := funext fun x => (hs x).tsum_eq
  exact hasSum_integral_of_dominated_convergence F
    (fun n => (hm n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun x => (Real.norm_of_nonneg (hn n x)).le)
    (Eventually.of_forall fun x => (hs x).summable)
    (by rw [he]; exact hi) (Eventually.of_forall hs)

theorem sum_rows {F : ℕ × ℕ → ℝ} {G : ℕ → ℝ} {r : ℝ}
    (hn : ∀ p, 0 ≤ F p) (hs : ∀ i, HasSum (fun j => F (i,j)) (G i))
    (hg : HasSum G r) : HasSum F r := by
  have he : (fun i => ∑' j, F (i,j)) = G := funext fun i => (hs i).tsum_eq
  have h : Summable F := (summable_prod_of_nonneg hn).mpr
    ⟨fun i => (hs i).summable, by rw [he]; exact hg.summable⟩
  have hsum : ∑' p, F p = r := h.tsum_prod.trans ((congrArg tsum he).trans hg.tsum_eq)
  exact hsum ▸ h.hasSum

variable {U A B : Domain}
variable {a : ℕ → H A.dim} {b : ℕ → H B.dim}
variable {f : ℕ → Euc A.dim → ℝ} {g : ℕ → Euc B.dim → ℝ}

/-- The first index belongs to the second factor, so a row has fixed residual energy. -/
def level (A B : Domain) (p : ℕ × ℕ) :=
  dirichletEig0 A.carrier p.2 + dirichletEig0 B.carrier p.1

namespace Chart

variable (c : Chart U A B)

def modes (f : ℕ → Euc A.dim → ℝ) (g : ℕ → Euc B.dim → ℝ) (p : ℕ × ℕ) :=
  c.tensor (f p.2) (g p.1)

theorem rows (ha : RealModes A.carrier a f) (hb : RealModes B.carrier b g)
    (w : testFunctions U.carrier) (j : ℕ) :
    HasSum (fun i => l2Inner (c.modes f g (j,i)) w.val ^ 2) (mass (c.contract w (g j))) := by
  have h := ((ha.expansion A.hd A.good).2 _ (c.contract_test w (mode_integrable hb j))).1
  exact h.congr_fun fun i => congrArg (fun x : ℝ => x ^ 2)
    (c.tensor_inner_test w (mode_integrable ha i) (mode_integrable hb j))

theorem mass_series (ha : RealModes A.carrier a f) (hb : RealModes B.carrier b g)
    (w : testFunctions U.carrier) :
    HasSum (fun p => l2Inner (c.modes f g p) w.val ^ 2) (mass w.val) := by
  refine sum_rows (F := fun p => l2Inner (c.modes f g p) w.val ^ 2)
    (G := fun j => mass (c.contract w (g j))) (fun _ => sq_nonneg _) (c.rows ha hb w) ?_
  rw [← (c.mass_slices w).2]
  exact integrate_series (F := fun j x => c.contract w (g j) x ^ 2)
    (fun j => (c.contract_test w (mode_integrable hb j)).1.continuous.pow 2)
    (fun _ _ => sq_nonneg _) (c.mass_slices w).1
    (fun x => ((hb.expansion B.hd B.good).2 _ (c.slice_test w x)).1)

theorem part_series (ha : RealModes A.carrier a f) (hb : RealModes B.carrier b g)
    (w : testFunctions U.carrier) :
    HasSum (fun p => dirichletEig0 B.carrier p.1 * l2Inner (c.modes f g p) w.val ^ 2)
      (∫ z, c.part w z) := by
  let L := dirichletEig0 B.carrier
  refine sum_rows (F := fun p => L p.1 * l2Inner (c.modes f g p) w.val ^ 2)
    (G := fun j => L j * mass (c.contract w (g j)))
    (fun p => mul_nonneg (dirichletEig0_nonneg _ _) (sq_nonneg _))
    (fun j => (c.rows ha hb w j).mul_left (L j)) ?_
  rw [← (c.part_slices w).2]
  have h := integrate_series (F := fun j x => L j * c.contract w (g j) x ^ 2)
    (fun j => continuous_const.mul
      ((c.contract_test w (mode_integrable hb j)).1.continuous.pow 2))
    (fun _ _ => mul_nonneg (dirichletEig0_nonneg _ _) (sq_nonneg _))
    (c.part_slices w).1 (fun x => ((hb.expansion B.hd B.good).2 _ (c.slice_test w x)).2)
  exact h.congr_fun fun j => (integral_const_mul _ _).symm

/-- The full diagonalization on the smooth core. No density of separated tests
is needed. The two energy blocks are expanded in opposite orders. -/
theorem energy_series (ha : RealModes A.carrier a f) (hb : RealModes B.carrier b g)
    (w : testFunctions U.carrier) :
    HasSum (fun p => level A B p * l2Inner (c.modes f g p) w.val ^ 2) (energy w.val) := by
  rw [c.energy_split w]
  have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (c.flip.part_series hb ha w)
  apply (h.add (c.part_series ha hb w)).congr_fun
  intro p
  simp only [level, add_mul, modes, Function.comp_apply, Equiv.prodComm_apply,
    Prod.fst_swap, Prod.snd_swap, c.tensor_flip]

end Chart

end Stacks.Separation
end
