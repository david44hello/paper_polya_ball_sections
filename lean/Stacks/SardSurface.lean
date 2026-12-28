-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchSard
public import Stacks.SlabsSurface
public import Stacks.MorseSard.CriticalValues

@[expose] public noncomputable section
open Drum Set MeasureTheory Filter Topology
open scoped ContDiff
open ExoticFourSphere.Analysis.Sard

namespace Stacks.Stretch

/-- For a smooth parametrization of a zero level set, surjectivity of
the derivative of the projected parametrization would imply surjectivity
of the projection on the tangent space. -/
private theorem critical_chart {d p : ℕ} {U : Domain d} {f : Euc d → ℝ}
    (hf : Defines U f) (Q : Euc d →ₗ[ℝ] Euc p)
    {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {g : K → Euc d} {u : K} (hg : ContDiffAt ℝ ∞ g u)
    (hz : ∀ᶠ v in 𝓝 u, f (g v) = 0) (hc : g u ∈ critical U f Q) :
    ¬ Function.Surjective (fderiv ℝ (Q ∘ g) u) := by
  have hd := (hg.differentiableAt (by simp)).hasFDerivAt
  have hfg := ((hf.1.differentiable (by simp) (g u)).hasFDerivAt.comp u hd)
  have he : (fderiv ℝ f (g u)).comp (fderiv ℝ g u) = 0 :=
    hfg.unique ((hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hz)
  have hq : HasFDerivAt (Q ∘ g) (Q.toContinuousLinearMap.comp (fderiv ℝ g u)) u :=
    Q.toContinuousLinearMap.hasFDerivAt.comp u hd
  intro hs
  apply hc.2
  intro y
  obtain ⟨v, hv⟩ := hs y
  rw [hq.fderiv] at hv
  exact ⟨_, DFunLike.congr_fun he v, hv⟩

/-- A linear projection of a smooth hypersurface has a null set of
critical values. Work in the zero slice of a submersion chart. -/
theorem sard_surface {d : ℕ} : Sard d := by
  intro U f _ hf p Q
  apply measure_image_eq_zero_of_local
  intro x hx
  obtain ⟨B⟩ := exists_submersionChart (f := f) (x := x)
    (Eventually.of_forall fun _ => hf.1.contDiffAt) (hf.2.2 x hx.1)
  let K := Kernel (fderiv ℝ f x)
  let e := B.chart
  let i : K → ℝ × K := fun v => (0, v)
  let g := e.symm ∘ i
  have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
  have eq {z : Euc d} (hz : z ∈ frontier U) : i (e z).2 = e z :=
    Prod.ext ((B.fst_eq z).trans (Slabs.zero_on_frontier hf hz)).symm rfl
  have ht : ∀ᶠ y in 𝓝 (i (e x).2), y ∈ e.target ∧ ContDiffAt ℝ ∞ e.symm y := by
    rw [eq hx.1]
    exact (eventually_mem_set.mpr (e.open_target.mem_nhds (e.map_source B.mem_source))).and
      B.smooth_inverse_near
  obtain ⟨V, sub, ho, hxV⟩ := mem_nhds_iff.mp (hi.continuous.continuousAt.eventually ht)
  have smooth (u) (hu : u ∈ V) : ContDiffAt ℝ ∞ g u :=
    (sub hu).2.comp u hi.contDiffAt
  have null := measure_criticalValues volume (Q ∘ g) V ho
    (fun u hu => Q.toContinuousLinearMap.contDiff.contDiffAt.comp u (smooth u hu))
  refine ⟨e.source ∩ (fun z => (e z).2) ⁻¹' V,
    inter_mem (e.open_source.mem_nhds B.mem_source)
      ((e.continuousAt B.mem_source).snd (ho.mem_nhds hxV)), measure_mono_null ?_ null⟩
  rintro _ ⟨z, ⟨⟨hsrc, hv⟩, hz⟩, rfl⟩
  have hgz : g (e z).2 = z := by
    rw [show g (e z).2 = e.symm (i (e z).2) from rfl, eq hz.1, e.left_inv hsrc]
  refine ⟨(e z).2, ⟨hv, critical_chart hf Q (smooth _ hv) ?_ (hgz.symm ▸ hz)⟩,
    congrArg Q hgz⟩
  filter_upwards [ho.mem_nhds hv] with u hu
  rw [← B.fst_eq, show B.chart (g u) = i u from e.right_inv (sub hu).1]

end Stacks.Stretch
