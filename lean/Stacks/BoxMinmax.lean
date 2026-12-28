-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.BoxIMS

@[expose] public noncomputable section

open Drum Drum.Projection Drum.UpperTrial Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Stacks.Boxes
variable {d : ℕ} {ι : Type} [Fintype ι] {D : Set (Euc d)}
  {V : ι → Set (Euc d)} {δ E t : ℝ}

/-- Projection on the modes up to the closed cutoff. This statement includes
an empty comparison patch, when every admissible test is identically zero. -/
theorem constraints (hd : 1 ≤ d) (ho : IsOpen D) (hb : Bornology.IsBounded D) (t : ℝ) :
    ∃ L : testFunctions D →ₗ[ℝ] (Fin (dirichletCount D t) → ℝ),
      ∀ u, L u = 0 → t * mass u.val ≤ energy u.val := by
  rcases D.eq_empty_or_nonempty with h | hn
  · refine ⟨0,fun u _ => ?_⟩
    have he : u.val = 0 := funext fun x => (Infimum.away u.property (by simp [h])).1
    simp [he,mass,energy,gradSq,pd]
  have hu : IsFiniteVolOpen D := ⟨ho,ho.measure_pos volume hn,hb.measure_lt_top⟩
  obtain ⟨b,hb⟩ := makeModes hd hu
  let n := dirichletCount D t
  let L : testFunctions D →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun i : Fin n => (innerSL ℝ (low (b i))).toLinearMap.comp
      ((lowL d).toLinearMap.comp (liftCore D))
  refine ⟨L, fun u hz => ?_⟩
  have he : t < dirichletEig0 D n := by
    have hne : ¬ n+1 ≤ dirichletCount D t := Nat.not_succ_le_self n
    rw [le_dirichletCount_iff_eig_le hd hu (Nat.succ_pos n),dirichletEig,
      Nat.succ_sub_one] at hne
    exact lt_of_not_ge hne
  have hv : liftCore D u ∈ form D := subset_closure (LinearMap.mem_range_self _ u)
  have hl := (spectral hb n).1 (liftCore D u) hv (fun i hi => congrFun hz ⟨i,hi⟩)
  rw [liftMass,liftNorm] at hl
  have hm : 0 ≤ mass u.val := integral_nonneg fun _ => sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right he.le hm]

namespace Cut

variable (Q : Cut D V δ)

def multiply (i : ι) : testFunctions D →ₗ[ℝ] testFunctions (V i) where
  toFun u := ⟨Q.ψ i * u.val, Q.test i u.property⟩
  map_add' u v := Subtype.ext (mul_add _ _ _)
  map_smul' a u := by
    apply Subtype.ext
    change Q.ψ i * (a • u.val) = a • (Q.ψ i * u.val)
    rw [mul_smul_comm]

include Q in
theorem upper (hd : 1 ≤ d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hv : ∀ i, IsOpen (V i)) (hc : ∀ i, Bornology.IsBounded (V i))
    (ht : E + δ < t) :
    dirichletCount D E ≤ ∑ i, dirichletCount (V i) t := by
  obtain ⟨s,hs,hs'⟩ := exists_between (show E < t-δ by linarith)
  obtain ⟨W,_,hw,hdim,he⟩ := Infimum.trial_of_count hd ho hb hs
  choose L hL using fun i => constraints hd (hv i) (hc i) t
  let P := LinearMap.pi (fun i => (L i).comp ((Q.multiply i).comp (Submodule.inclusion hw)))
  have hi : LinearMap.ker P = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    by_contra hn
    have hpos := coreMassPos (hw u.property) (show u.val ≠ 0 from fun h => hn (Subtype.ext h))
    have hlow : t * mass u.val ≤ ∑ i, energy (Q.ψ i * u.val) := by
      rw [← Q.mass_eq (hw u.property),Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hL i _ (congrFun hu i)
    have hhigh := hlow.trans (Q.energy_le ho (hw u.property))
    linarith [he u.val u.property,mul_lt_mul_of_pos_right hs' hpos]
  have hf := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hi)
  rw [hdim,Module.finrank_pi_fintype] at hf
  simpa only [Module.finrank_pi,Fintype.card_fin] using hf

end Cut
end Stacks.Boxes
