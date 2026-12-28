-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.CausalZero
public import Stacks.Fundamental
public import Stacks.LocalPrimitive
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution
namespace Stacks.Local
open Stacks.Causal
variable {R : ℝ} {L : ℕ} {b f g φ : ℝ → ℝ}


theorem pair_int (h : Right R f) (hc : Continuous φ) (hk : HasCompactSupport φ) :
    Integrable (fun x => f x * φ x) :=
  h.loc.integrable_smul_right_of_hasCompactSupport hc hk

theorem HasOrder.diff {T U : (ℝ → ℝ) → ℝ} (h : HasOrder R L T) (h' : HasOrder R L U) :
    HasOrder R L (fun φ => T φ - U φ) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,he'⟩ := h'
  refine ⟨_,ha.sub hb,fun φ hc hk => ?_⟩
  obtain ⟨hc',hk'⟩ := deriv_test hc hk L
  simp only [he φ hc hk,he' φ hc hk,Pi.sub_apply,sub_mul]
  exact (integral_sub (pair_int ha hc'.continuous hk') (pair_int hb hc'.continuous hk')).symm

def Sob (L : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ j ≤ L, ∃ b, MemLp b 2 volume ∧ Even.WeakDerivative j f b

theorem iterated_order (k L : ℕ) (φ : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv L φ) = iteratedDeriv (k+L) φ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_add,iteratedDeriv_succ,iteratedDeriv_succ,ih]

theorem monomial (hf : Integrable f) (hs : Even.Supported R f) (hw : Sob L f)
    (j : ℕ) (hj : j ≤ 2*L) :
    HasOrder R L (fun φ => ∫ x, f x * iteratedDeriv j φ x) := by
  rcases le_total j L with h|h
  · exact HasOrder.mono ⟨_,of_supported hf hs,fun _ _ _ => rfl⟩ h
  let k := j-L
  obtain ⟨b,hb,hd⟩ := hw k (by unfold k; omega)
  have hi := hb.locallyIntegrable (by norm_num)
  have ht := hd.supported hs hi
  refine ⟨_,(of_supported (ht.integrable hi) ht).smul ((-1)^k),fun φ hc hk => ?_⟩
  obtain ⟨hc',hk'⟩ := deriv_test hc hk L
  have he := hd (iteratedDeriv L φ) hc' hk'
  have hh : iteratedDeriv k (iteratedDeriv L φ) = iteratedDeriv j φ := by
    rw [iterated_order,show k+L=j by unfold k; omega]
  rw [hh] at he
  simp_rw [mul_assoc,integral_const_mul,mul_comm (b _) _,he,← mul_assoc,← sq,
    ← pow_mul, mul_comm k 2, pow_mul,neg_sq,one_pow,one_mul,mul_comm (f _)]

theorem op_iterate (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (j p : ℕ) :
    iteratedDeriv j (op (p+1) φ) =
      iteratedDeriv (j+2) (op p φ) - iteratedDeriv j (op p φ) := by
  obtain ⟨ht,ht'⟩ := Fundamental.op_test p hc hk
  have hd := (deriv_test ht ht' 2).1
  rw [show 2 = 0+1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero] at hd
  rw [op]
  funext x
  rw [iteratedDeriv_sub (hd.of_le (by simp)).contDiffAt (ht.of_le (by simp)).contDiffAt,
    show j+2=j+1+1 from rfl,iteratedDeriv_succ',iteratedDeriv_succ',Pi.sub_apply]

theorem differential (hf : Integrable f) (hs : Even.Supported R f) (hw : Sob L f)
    (p j : ℕ) (hj : j+2*p ≤ 2*L) :
    HasOrder R L (fun φ => ∫ x, f x * iteratedDeriv j (op p φ) x) := by
  induction p generalizing j with
  | zero => simpa only [op] using monomial hf hs hw j (by omega)
  | succ p ih =>
    obtain ⟨b,hb,he⟩ := (ih (j+2) (by omega)).diff (ih j (by omega))
    refine ⟨b,hb,fun φ hc hk => ?_⟩
    obtain ⟨ht,ht'⟩ := Fundamental.op_test p hc hk
    have hi (k) := pair_int (of_supported hf hs) (deriv_test ht ht' k).1.continuous
      (deriv_test ht ht' k).2
    rw [← he φ hc hk]
    dsimp only
    rw [op_iterate hc hk]
    simp only [Pi.sub_apply,mul_sub]
    exact integral_sub (hi _) (hi _)

end Stacks.Local
