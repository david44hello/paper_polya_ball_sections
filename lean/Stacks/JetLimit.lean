-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchSequence

@[expose] public noncomputable section

open Drum Stacks.Stretch Set Topology Filter
open scoped ContDiff

namespace Stacks.Jets

section Calculus

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Convergence through order `k` along a sequence of evaluation points. -/
def Through (k : ℕ) (z : ℕ → E) (a : E) (f : ℕ → E → F) (g : E → F) : Prop :=
  ∀ i ≤ k, Tendsto (fun j => iteratedFDeriv ℝ i (f j) (z j)) atTop
    (𝓝 (iteratedFDeriv ℝ i g a))

namespace Through

variable {k : ℕ} {z : ℕ → E} {a : E} {f : ℕ → E → F} {g : E → F}

theorem mono {m : ℕ} (h : Through k z a f g) (hm : m ≤ k) : Through m z a f g :=
  fun i hi => h i (hi.trans hm)

theorem fixedAt (hz : Tendsto z atTop (𝓝 a)) (hg : ContDiffAt ℝ ∞ g a) :
    Through k z a (fun _ => g) g :=
  fun _ _ => (hg.continuousAt_iteratedFDeriv (by simp)).tendsto.comp hz

theorem fixed (hz : Tendsto z atTop (𝓝 a)) (hg : ContDiff ℝ ∞ g) :
    Through k z a (fun _ => g) g :=
  fixedAt hz hg.contDiffAt

theorem value (h : Through k z a f g) : Tendsto (fun j => f j (z j)) atTop (𝓝 (g a)) := by
  have h₀ := h 0 (Nat.zero_le _)
  have hc := (continuousMultilinearCurryFin0 ℝ E F).continuous.continuousAt.tendsto.comp h₀
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using hc

theorem zero_iff : Through 0 z a f g ↔ Tendsto (fun j => f j (z j)) atTop (𝓝 (g a)) := by
  refine ⟨value, fun h i hi => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hi
  simp only [iteratedFDeriv_zero_eq_comp]
  exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.tendsto.comp h

theorem deriv (h : Through (k + 1) z a f g) :
    Through k z a (fun j => fderiv ℝ (f j)) (fderiv ℝ g) := by
  intro i hi
  have hc := (continuousMultilinearCurryRightEquiv' ℝ i E F).continuous.continuousAt.tendsto.comp
    (h (i + 1) (Nat.succ_le_succ hi))
  simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using hc

theorem succ_iff : Through (k + 1) z a f g ↔
    Tendsto (fun j => f j (z j)) atTop (𝓝 (g a)) ∧
    Through k z a (fun j => fderiv ℝ (f j)) (fderiv ℝ g) := by
  refine ⟨fun h => ⟨h.value, h.deriv⟩, fun ⟨hv, hd⟩ i hi => ?_⟩
  cases i with
  | zero => exact (zero_iff.mpr hv) 0 le_rfl
  | succ i =>
    simp only [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ i E F).symm.continuous.continuousAt.tendsto.comp
      (hd i (Nat.le_of_succ_le_succ hi))

theorem pair {u : ℕ → E → G} {v : E → G} (hf : Through k z a f g) (hu : Through k z a u v)
    (sf : ∀ j, ContDiff ℝ ∞ (f j)) (sg : ContDiff ℝ ∞ g)
    (su : ∀ j, ContDiff ℝ ∞ (u j)) (sv : ContDiff ℝ ∞ v) :
    Through k z a (fun j p => (f j p, u j p)) (fun p => (g p, v p)) := by
  intro i hi
  have he (j : ℕ) := iteratedFDeriv_prodMk (i := i) ((sf j).contDiffAt (x := z j))
    (su j).contDiffAt (by simp)
  simp only [he, iteratedFDeriv_prodMk (i := i) (sg.contDiffAt (x := a)) sv.contDiffAt (by simp)]
  let P := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i => E) F G
  exact P.continuous.continuousAt.tendsto.comp ((hf i hi).prodMk_nhds (hu i hi))

/-- Composition preserves convergence of jets. The outer maps only need to be
smooth along the images of the inner ones. -/
theorem comp {u : ℕ → F → G} {v : F → G}
    (hu : Through k (fun j => f j (z j)) (g a) u v) (hf : Through k z a f g)
    (sf : ∀ j, ContDiff ℝ ∞ (f j)) (sg : ContDiff ℝ ∞ g)
    (su : ∀ j p, ContDiffAt ℝ ∞ (u j) (f j p)) (sv : ∀ p, ContDiffAt ℝ ∞ v (g p)) :
    Through k z a (fun j => u j ∘ f j) (v ∘ g) := by
  induction k generalizing F G with
  | zero => exact zero_iff.mpr hu.value
  | succ k ih =>
    refine succ_iff.mpr ⟨hu.value, ?_⟩
    -- Apply the induction hypothesis to the outer derivative at the inner values.
    have hout := ih hu.deriv (hf.mono (Nat.le_succ _)) sf sg
      (fun j p => (su j p).fderiv_right (by simp)) (fun p => (sv p).fderiv_right (by simp))
    have slo (j : ℕ) : ContDiff ℝ ∞ (fderiv ℝ (u j) ∘ f j) :=
      contDiff_iff_contDiffAt.mpr fun p =>
        ((su j p).fderiv_right (by simp)).comp p (sf j).contDiffAt
    have sl : ContDiff ℝ ∞ (fderiv ℝ v ∘ g) :=
      contDiff_iff_contDiffAt.mpr fun p =>
        ((sv p).fderiv_right (by simp)).comp p sg.contDiffAt
    have sri (j : ℕ) : ContDiff ℝ ∞ (fderiv ℝ (f j)) := (sf j).fderiv_right (by simp)
    have sr : ContDiff ℝ ∞ (fderiv ℝ g) := sg.fderiv_right (by simp)
    -- Pair the two factors in the chain rule. Composition of linear maps is
    -- smooth, so the same induction hypothesis applies to this pair.
    have hp := hout.pair hf.deriv slo sl sri sr
    let B := fun q : (F →L[ℝ] G) × (E →L[ℝ] F) => q.1.comp q.2
    have hb : ContDiff ℝ ∞ B := contDiff_fst.clm_comp contDiff_snd
    have hr := ih (fixed hp.value hb) hp (fun j => (slo j).prodMk (sri j))
      (sl.prodMk sr) (fun _ _ => hb.contDiffAt) (fun _ => hb.contDiffAt)
    have he (j : ℕ) : fderiv ℝ (u j ∘ f j) =
        fun p => (fderiv ℝ (u j) (f j p)).comp (fderiv ℝ (f j) p) :=
      funext fun p => fderiv_comp p ((su j p).differentiableAt (by simp))
        ((sf j).differentiable (by simp) p)
    have he' : fderiv ℝ (v ∘ g) = fun p => (fderiv ℝ v (g p)).comp (fderiv ℝ g p) :=
      funext fun p => fderiv_comp p ((sv p).differentiableAt (by simp))
        (sg.differentiable (by simp) p)
    simp only [he, he']
    exact hr

end Through
end Calculus

variable {d : ℕ} {x : ℕ → Test d} {U : Set (Euc d)} (A : Atlas x U)
  {z : ℕ → Euc d} {a : Euc d}

theorem inverse_value (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun j => (A.motion j).e.symm (z j)) atTop (𝓝 a) := by
  have h : Tendsto (fun j => z j - (A.motion j).e.symm (z j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ Bounded.margin_zero
    filter_upwards with j
    have hb := A.close j 0 (Nat.zero_le j) ((A.motion j).e.symm (z j))
    rw [norm_iteratedFDeriv_zero, Homeomorph.apply_symm_apply] at hb
    exact hb
  simpa only [sub_zero, sub_sub_cancel] using hz.sub h

theorem forward (hz : Tendsto z atTop (𝓝 a)) (k : ℕ) :
    Through k z a (fun j => (A.motion j).e) id := by
  intro i _
  have h : Tendsto (fun j => iteratedFDeriv ℝ i (A.motion j).e (z j) -
      iteratedFDeriv ℝ i id (z j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ Bounded.margin_zero
    filter_upwards [eventually_ge_atTop i] with j hj
    have hb := A.close j i hj (z j)
    change ‖iteratedFDeriv ℝ i (⇑(A.motion j).e - id) (z j)‖ ≤ _ at hb
    rw [iteratedFDeriv_sub ((A.motion j).forward.of_le (by simp)) contDiff_id] at hb
    exact hb
  simpa only [zero_add, sub_add_cancel] using h.add (Through.fixed hz contDiff_id i (le_refl i))

/-- The derivative of a motion at the inverse point, with its two-sided inverse. -/
def linearPart {V : Set (Euc d)} (M : Motion U V) (p : Euc d) : Euc d ≃L[ℝ] Euc d :=
  { M.A p with
    invFun := M.R p
    left_inv := M.left p
    right_inv := M.right p
    continuous_toFun := (M.A p).continuous
    continuous_invFun := (M.R p).continuous }

/-- At order `k + 1`, the order-`k` jet of the inverse map suffices to evaluate
the forward derivative at inverse points. Inverting those linear maps gives
the order-`k` jet of the inverse derivative. -/
theorem backward (hz : Tendsto z atTop (𝓝 a)) (k : ℕ) :
    Through k z a (fun j => (A.motion j).e.symm) id := by
  have hv := inverse_value A hz
  induction k with
  | zero => exact Through.zero_iff.mpr hv
  | succ k ih =>
    refine Through.succ_iff.mpr ⟨hv, ?_⟩
    have hA := (forward A hv (k + 1)).deriv.comp ih
      (fun j => (A.motion j).backward) contDiff_id
      (fun j _ => ((A.motion j).forward.fderiv_right (by simp)).contDiffAt)
      (fun _ => ((contDiff_id (n := ∞)).fderiv_right (by simp)).contDiffAt)
    have hI : fderiv ℝ (id : Euc d → Euc d) = (fun _ => ContinuousLinearMap.id ℝ (Euc d)) :=
      funext fun _ => fderiv_id
    have hA' : Through k z a (fun j => (A.motion j).A)
        (fun _ => ContinuousLinearMap.id ℝ (Euc d)) := by
      rw [Function.comp_id, hI] at hA
      exact hA
    have hInv := Through.fixedAt (k := k) hA'.value
      (contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ (Euc d)))
    have hs (j : ℕ) : ContDiff ℝ ∞ (A.motion j).A :=
      ((A.motion j).forward.fderiv_right (by simp)).comp (A.motion j).backward
    have hh := hInv.comp hA' hs contDiff_const
      (fun j p => contDiffAt_map_inverse (linearPart (A.motion j) p))
      (fun _ => contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ (Euc d)))
    have he (j : ℕ) : ContinuousLinearMap.inverse ∘ (A.motion j).A =
        fderiv ℝ (A.motion j).e.symm := by
      funext p
      exact ContinuousLinearMap.inverse_equiv (linearPart (A.motion j) p)
    simp only [he] at hh
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_id, hI] using hh

/-- Every derivative of the inverse motions converges along moving points. -/
theorem inverse (hz : Tendsto z atTop (𝓝 a)) (n : ℕ) :
    Tendsto (fun j => iteratedFDeriv ℝ n (A.motion j).e.symm (z j)) atTop
      (𝓝 (iteratedFDeriv ℝ n id a)) :=
  backward A hz n n le_rfl

/-- The transported defining functions converge to the original one at every order. -/
theorem transported (hz : Tendsto z atTop (𝓝 a)) (n : ℕ) :
    Tendsto (fun j => iteratedFDeriv ℝ n (A.grid j).data.f (z j)) atTop
      (𝓝 (iteratedFDeriv ℝ n A.f a)) := by
  have h := backward A hz n
  have hf := (Through.fixed h.value A.defines.1).comp h
    (fun j => (A.motion j).backward) contDiff_id
    (fun _ _ => A.defines.1.contDiffAt) (fun _ => A.defines.1.contDiffAt)
  simpa only [A.transport, Function.comp_id] using hf n le_rfl

end Stacks.Jets
