-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.AngularRealization
public import Stacks.AngularLeading
@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l j : ℕ} {R a : ℝ} {c : Euc n} {v z : Projection.H n}


def onProduct (n : ℕ) := (σ n).prod (volume : Measure (Euc n))
def window (c : Euc n) (R : ℝ) := (univ : Set (Direction n)) ×ˢ closedBall c R

theorem product_data (hr : 0 < R) (hv : Inside c R v) :
    CompactData (onProduct n) (window c R) (fun p => v p.2) := by
  have hd := physical hr hv
  refine ⟨isCompact_univ.prod hd.compact,?_,?_⟩
  · exact hd.int.comp_snd (σ n)
  · unfold onProduct
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hd.support] with p hp hn
    exact hp fun h' => hn ⟨mem_univ _,h'⟩

def projection (x : Euc n) (l : ℕ) (g : Euc n → ℂ) :=
  ∫ θ : Direction n, (⟪x,θ.val⟫:ℂ)^l * g θ.val ∂σ n

theorem coefficient_integrable (hr : 0 < R) (hv : Inside c R v) (a : ℝ) (j : ℕ)
    (p : Euc n) : Integrable (fun y => phaseCoeff a c p y ^ j * v y) :=
  ((physical hr hv).mul (by unfold phaseCoeff; fun_prop)).int

theorem good_direction (hr : 0 < R) (hv : Inside c R v) (h : active a c v l) :
    ∃ x, projection x l (coefficient a c v l) ≠ 0 := by
  by_contra! hz
  let g := coefficient a c v l
  have hc : Continuous g := coef_cont hr hv a l
  let F := fun (θ : Direction n) (y : Euc n) =>
    conj (g θ.val) * (phaseCoeff a c θ.val y ^ l * v y)
  have hi : Integrable (Function.uncurry F) (onProduct n) := by
    have hd := product_data hr hv
    have ht : Continuous (fun p : Direction n × Euc n => phaseCoeff a c p.1.val p.2 ^ l) :=
      by unfold phaseCoeff; fun_prop
    exact ((hd.mul ht).mul (by fun_prop)).int
  have h₁ (θ : Direction n) : (∫ y, F θ y) = (‖g θ.val‖^2 : ℝ) := by
    rw [show (∫ y, F θ y) = conj (g θ.val) * g θ.val from integral_const_mul _ _]
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h₂ (y : Euc n) : (∫ θ : Direction n, F θ y ∂σ n) = 0 := by
    let D := ((-a:ℝ):ℂ)*Complex.I
    have he (θ : Direction n) : F θ y =
        (D^l * v y) * conj ((⟪y-c,θ.val⟫:ℂ)^l * g θ.val) := by
      unfold F D phaseCoeff
      simp only [map_mul,map_pow,Complex.conj_ofReal,Complex.ofReal_mul,mul_pow]
      ring
    simp_rw [he]
    rw [integral_const_mul,integral_conj]
    change _ * conj (projection (y-c) l (coefficient a c v l)) = _
    rw [hz,map_zero,mul_zero]
  have he := integral_integral_swap hi
  change (∫ θ, ∫ y, F θ y ∂volume ∂σ n) =
    (∫ y, ∫ θ, F θ y ∂σ n ∂volume) at he
  simp_rw [h₁,h₂,integral_zero,integral_complex_ofReal] at he
  have hzero := Complex.ofReal_eq_zero.mp he
  obtain ⟨θ,hθ⟩ := h
  have hp : Continuous (fun p : Direction n => ‖g p.val‖^2) := by fun_prop
  have hint := hp.continuousOn.integrableOn_compact (μ := σ n) isCompact_univ
  have hpos : 0 < (∫ p : Direction n, ‖g p.val‖^2 ∂σ n) := by
    apply (integral_pos_iff_support_of_nonneg (fun p => sq_nonneg _) (integrableOn_univ.mp hint)).mpr
    exact (isOpen_ne_fun hp continuous_const).measure_pos _ ⟨θ,
      (sq_pos_of_pos (norm_pos_iff.mpr hθ)).ne'⟩
  exact hpos.ne hzero.symm

theorem choose_degree (hn : 1 ≤ n) (ha : 0 < a) (hr : 0 < R) (hv : Inside c R v)
    (hne : v ≠ 0) (hz : Inside c R z) :
    ∃ (l : ℕ) (x : Euc n),
      (∀ j < l, ¬ active a c v j ∧ ¬ active a c z j) ∧
      (projection x l (coefficient a c v l) ≠ 0 ∨ projection x l (coefficient a c z l) ≠ 0) := by
  classical
  have hp : ∃ j, active a c v j ∨ active a c z j :=
    (exists_active hn ha hr hv hne).imp fun _ h => .inl h
  let l := Nat.find hp
  have hl (j) (hj : j < l) : ¬ active a c v j ∧ ¬ active a c z j :=
    not_or.mp (Nat.find_min hp hj)
  rcases Nat.find_spec hp with h|h
  · obtain ⟨x,hx⟩ := good_direction hr hv h
    exact ⟨l,x,hl,.inl hx⟩
  · obtain ⟨x,hx⟩ := good_direction hr hz h
    exact ⟨l,x,hl,.inr hx⟩

end Stacks.Angular
