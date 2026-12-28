-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.OddMoments
public import Stacks.OddVolterra

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace Stacks.Odd


/-!
## Strict determinant for the causal convolution

The two gamma kernels are `phi L 1` and `phi L (-1)`. The derivative
identity is `entry_integral`. The full-cube version of continuous
Cauchy–Binet is `density_integral`. Sorting does not change the product
of determinants, and the interlacing region contains a product of
positive-measure boxes. No distributional inversion is used here.
-/

variable {L : ℕ} {T : ℝ}

/-- **Lemma 4.1.** The signed Hankel determinant of the derivatives of
`g = φ₊ ⋆ (𝟙_{(0,∞)} ⋆ φ₋)` is strictly positive.
The empty determinant convention also covers `L = 0`. -/
theorem lemma_4_1 (L : ℕ) (hT : 0 < T) :
    0 < (-1 : ℝ) ^ (L * (L - 1) / 2) *
      (of fun a b : Fin L => iteratedDeriv (a.val + b.val) (g L) T).det := by
  have h := integral_density_pos hT (fun x => (density_integral_inner hT x).1)
    (density_integral L hT).1
  rw [(density_integral L hT).2] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

theorem det_hankel_ne_zero (L : ℕ) (hT : 0 < T) : (hankel L T).det ≠ 0 :=
  right_ne_zero_of_mul (lemma_4_1 L hT).ne'

/-- The endpoint trace system has trivial kernel. -/
theorem coefficients_zero (hT : 0 < T) {c : Fin L → ℝ}
    (hc : ∀ b : Fin L, ∑ a : Fin L, c a * iteratedDeriv (a.val + b.val) (g L) T = 0) :
    c = 0 := by
  apply Matrix.eq_zero_of_mulVec_eq_zero (det_hankel_ne_zero L hT)
  funext b
  change (∑ a : Fin L, iteratedDeriv (b.val + a.val) (g L) T * c a) = 0
  simpa only [add_comm, mul_comm] using hc b

/-- The linear combination appearing after causal inversion. -/
def expansion (c : Fin L → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin L, c i * iteratedDeriv i.val (g L) x

theorem iteratedDeriv_expansion (c : Fin L → ℝ) {b : ℕ} (hb : b < L) (hT : 0 < T) :
    iteratedDeriv b (expansion c) T =
      ∑ i : Fin L, c i * splitIntegral L 1 (-1) i b T := by
  induction b generalizing T with
  | zero =>
    rw [iteratedDeriv_zero, expansion]
    exact Finset.sum_congr rfl fun i _ => by rw [iteratedDeriv_g_left i.isLt hT]
  | succ b ih =>
    have he : iteratedDeriv b (expansion c) =ᶠ[𝓝 T]
        fun x => ∑ i : Fin L, c i * splitIntegral L 1 (-1) i b x :=
      (eventually_gt_nhds hT).mono fun _ hx => ih (by omega) hx
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_split_right i.isLt hb 1 (-1) hT).const_mul (c i)).deriv

theorem continuousOn_expansion (c : Fin L → ℝ) :
    ContinuousOn (expansion c) (Ioo 0 T) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold expansion ContinuousAt
  refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
  exact continuousAt_iteratedDeriv_g i.isLt (Nat.zero_lt_of_lt i.isLt) hx.1

theorem expansion_left_limit (c : Fin L → ℝ) {b : ℕ} (hb : b < L) (hT : 0 < T) :
    Tendsto (iteratedDeriv b (expansion c)) (𝓝[<] T)
      (𝓝 (∑ i : Fin L, c i * iteratedDeriv (i.val + b) (g L) T)) := by
  have he : (fun x => ∑ i : Fin L, c i * iteratedDeriv (i.val + b) (g L) x)
      =ᶠ[𝓝[<] T] iteratedDeriv b (expansion c) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds hT)] with x hx
    rw [iteratedDeriv_expansion c hb hx]
    exact Finset.sum_congr rfl fun i _ => by rw [iteratedDeriv_g i.isLt hb hx]
  refine Tendsto.congr' he (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_)
  exact (continuousAt_iteratedDeriv_g i.isLt hb hT).continuousWithinAt.tendsto

/-- Trace argument for a continuous representative. The regularity of
orders below `L` and the interior representation are explicit inputs.
Both representation and vanishing to the right may hold just a.e. -/
theorem trace_rigidity (hL : 1 ≤ L) (hT : 0 < T) {c : Fin L → ℝ} {u : ℝ → ℝ}
    (hreg : ∀ b < L, Continuous (iteratedDeriv b u))
    (hrep : u =ᵐ[volume.restrict (Ioo 0 T)] expansion c)
    (hsupp : u =ᵐ[volume.restrict (Ioi T)] 0) :
    c = 0 ∧ EqOn u 0 (Ioo 0 T) := by
  have hcont : Continuous u := by simpa using hreg 0 hL
  have hin := Measure.eqOn_open_of_ae_eq hrep isOpen_Ioo hcont.continuousOn
    (continuousOn_expansion c)
  have hout := Measure.eqOn_open_of_ae_eq hsupp isOpen_Ioi hcont.continuousOn
    continuousOn_const
  have hc : c = 0 := by
    apply coefficients_zero hT
    intro b
    have hzero : iteratedDeriv b.val u T = 0 := by
      have he : iteratedDeriv b.val u =ᶠ[𝓝[>] T] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have he' : u =ᶠ[𝓝 x] fun _ => 0 :=
          (isOpen_Ioi.eventually_mem hx).mono fun _ hy => hout hy
        rw [he'.iteratedDeriv_eq b.val, iteratedDeriv_const]
        simp
      exact tendsto_nhds_unique (hreg _ b.isLt |>.continuousAt.continuousWithinAt.tendsto)
        (tendsto_const_nhds.congr' he.symm)
    have he : iteratedDeriv b.val u =ᶠ[𝓝[<] T] iteratedDeriv b.val (expansion c) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hT]
      filter_upwards [self_mem_nhdsWithin] with x hx
      have he' : u =ᶠ[𝓝 x] expansion c :=
        (isOpen_Ioo.eventually_mem hx).mono fun _ hy => hin hy
      exact he'.iteratedDeriv_eq b.val
    exact (tendsto_nhds_unique (expansion_left_limit c b.isLt hT)
      ((hreg _ b.isLt).continuousAt.continuousWithinAt.tendsto.congr' he)).trans hzero
  refine ⟨hc, ?_⟩
  intro x hx
  rw [hin hx, hc]
  simp [expansion]

end Stacks.Odd

end
