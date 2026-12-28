-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.MicroField

@[expose] public noncomputable section
open Drum MeasureTheory Filter Topology Set
open Drum.Projection Drum.UpperTrial
open scoped ContDiff RealInnerProductSpace

namespace Stacks.Micro

variable {d : ℕ} {D : Set (Euc d)} {k : ℝ}

/-- A coordinate derivative of a smooth test, viewed in real L². -/
def gradCore (i : Fin d) : testFunctions D →ₗ[ℝ] RealSpace d where
  toFun v := physical ⟨_, pd_mem v.property i⟩
  map_add' v w := by
    apply Lp.ext
    filter_upwards [physicalAE ⟨_, pd_mem (v + w).property i⟩,
      physicalAE ⟨_, pd_mem v.property i⟩, physicalAE ⟨_, pd_mem w.property i⟩,
      Lp.coeFn_add (physical ⟨_, pd_mem v.property i⟩) (physical ⟨_, pd_mem w.property i⟩)]
      with x hx hv hw he
    rw [hx, he, Pi.add_apply, hv, hw]
    change pd i (v.val + w.val) x = pd i v.val x + pd i w.val x
    rw [pd, fderiv_add (v.property.1.differentiable (by simp) x)
      (w.property.1.differentiable (by simp) x)]
    rfl
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [physicalAE ⟨_, pd_mem (c • v).property i⟩,
      physicalAE ⟨_, pd_mem v.property i⟩, Lp.coeFn_smul c (physical ⟨_, pd_mem v.property i⟩)]
      with x hx hv he
    rw [RingHom.id_apply, hx, he, Pi.smul_apply, hv]
    change pd i (c • v.val) x = c • pd i v.val x
    rw [pd, fderiv_const_smul (v.property.1.differentiable (by simp) x)]
    rfl

theorem gradCore_ae (i : Fin d) (v : testFunctions D) :
    (gradCore i v : Euc d → ℝ) =ᵐ[volume] pd i v.val :=
  physicalAE ⟨_, pd_mem v.property i⟩

private theorem gradCore_energy (v : testFunctions D) :
    ∑ i, ‖gradCore i v‖ ^ 2 = ‖liftCore D v‖ ^ 2 - ‖low (liftCore D v)‖ ^ 2 := by
  rw [liftNorm, liftMass, add_sub_cancel_left]
  unfold energy gradSq
  rw [integral_finsetSum _ fun i _ =>
    (Represents.core ⟨_, pd_mem v.property i⟩).lp.integrable_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (physicalMass ⟨_, pd_mem v.property i⟩).trans (liftMass _)

private theorem gradCore_dist (i : Fin d) (v w : testFunctions D) :
    dist (gradCore i v) (gradCore i w) ≤ dist (liftCore D v) (liftCore D w) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine (Finset.single_le_sum (f := fun j => ‖gradCore j (v - w)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
  rw [gradCore_energy]
  exact sub_le_self _ (sq_nonneg _)

/-- Convergence in the form norm controls each derivative in real L². -/
theorem gradCore_limit {v : ℕ → testFunctions D} {z : H d}
    (hv : Tendsto (fun n => liftCore D (v n)) atTop (𝓝 z)) (i : Fin d) :
    ∃ G : RealSpace d, Tendsto (fun n => gradCore i (v n)) atTop (𝓝 G) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq ε hε
  exact ⟨N, fun m hm n hn => (gradCore_dist i (v m) (v n)).trans_lt (hN m hm n hn)⟩

private theorem inner_realSpace {F G : RealSpace d} {f g : Euc d → ℝ}
    (hF : (F : Euc d → ℝ) =ᵐ[volume] f) (hG : (G : Euc d → ℝ) =ᵐ[volume] g) :
    ⟪F, G⟫ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF, hG] with x hx hy
  rw [Real.inner_apply, hx, hy]

private theorem gradCore_parts (v : testFunctions D) (i : Fin d)
    (w : testFunctions (univ : Set (Euc d))) :
    ⟪physical v, gradCore i w⟫ = -⟪gradCore i v, physical w⟫ := by
  rw [inner_realSpace (physicalAE v) (gradCore_ae i w),
    inner_realSpace (gradCore_ae i v) (physicalAE w)]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := v.val) (g := w.val) (v := EuclideanSpace.single i 1)
    ((lp_test (pd_mem v.property i)).integrable_mul (lp_test w.property))
    ((lp_test v.property).integrable_mul (lp_test (pd_mem w.property i)))
    ((lp_test v.property).integrable_mul (lp_test w.property))
    (fun x _ => v.property.1.differentiable (by simp) x)
    (fun x _ => w.property.1.differentiable (by simp) x)

private theorem gradCore_weak {v : ℕ → testFunctions D} {f : Euc d → ℝ}
    (hf : MemLp f 2) (hv : Tendsto (fun n => physical (v n)) atTop (𝓝 (hf.toLp f)))
    {i : Fin d} {G : RealSpace d} (hg : Tendsto (fun n => gradCore i (v n)) atTop (𝓝 G))
    (w : Euc d → ℝ) (hw : w ∈ testFunctions univ) :
    (∫ x, f x * pd i w x) = -(∫ x, G x * w x) := by
  let W : testFunctions (univ : Set (Euc d)) := ⟨w, hw⟩
  have he : ⟪hf.toLp f, gradCore i W⟫ = -⟪G, physical W⟫ :=
    tendsto_nhds_unique (hv.inner tendsto_const_nhds)
      ((hg.inner tendsto_const_nhds).neg.congr'
        (.of_forall fun n => (gradCore_parts (v n) i W).symm))
  rw [inner_realSpace hf.coeFn_toLp (gradCore_ae i W),
    inner_realSpace (F := G) EventuallyEq.rfl (physicalAE W)] at he
  exact he

/-- The form energy is diagonal in the Dirichlet basis. -/
private theorem mode_energy (S : Patch.Spectrum D k) (I : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ j ∈ I, a j • S.b j‖ ^ 2 - ‖low (∑ j ∈ I, a j • S.b j)‖ ^ 2 =
      ∑ j ∈ I, dirichletEig0 D j * (a j) ^ 2 := by
  have hl : low (∑ j ∈ I, a j • S.b j) = ∑ j ∈ I, a j • low (S.b j) := by
    change lowL d _ = ∑ j ∈ I, a j • lowL d (S.b j)
    simp only [map_sum, map_smul]
  rw [hl, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    sum_inner, sum_inner, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [inner_sum, inner_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem j hj]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      normMode S.basis.toModes, S.basis.unit]
    ring
  · intro m _ hm
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, (UpperTrial.spectral S.basis.toModes j).2 _ (S.basis.mem m),
      S.basis.orth j m hm.symm]
    ring

private theorem gradCore_energy_limit (S : Patch.Spectrum D k)
    {v : ℕ → ℕ → testFunctions D} {G : ℕ → Fin d → RealSpace d}
    (hv : ∀ j, Tendsto (fun n => liftCore D (v j n)) atTop (𝓝 (S.b j)))
    (hg : ∀ j i, Tendsto (fun n => gradCore i (v j n)) atTop (𝓝 (G j i)))
    (I : Finset ℕ) (a : ℕ → ℝ) :
    ∑ i, ‖∑ j ∈ I, a j • G j i‖ ^ 2 = ∑ j ∈ I, dirichletEig0 D j * (a j) ^ 2 := by
  let u (n : ℕ) := ∑ j ∈ I, a j • v j n
  have hu : Tendsto (fun n => liftCore D (u n)) atTop (𝓝 (∑ j ∈ I, a j • S.b j)) := by
    simp only [u, map_sum, map_smul]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.smul (hv j)
  have hd (i : Fin d) :
      Tendsto (fun n => gradCore i (u n)) atTop (𝓝 (∑ j ∈ I, a j • G j i)) := by
    simp only [u, map_sum, map_smul]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.smul (hg j i)
  rw [← mode_energy S I a]
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => (hd i).norm.pow 2)
    (((hu.norm.pow 2).sub (((lowCont.tendsto _).comp hu).norm.pow 2)).congr' ?_)
  exact .of_forall fun n => (gradCore_energy (u n)).symm

/-- The same test sequence converges in the form norm, in real L², and in real L²
after taking any one of the coordinate derivatives. -/
theorem gradients_L2 (S : Patch.Spectrum D k) :
    ∃ (G : ℕ → Fin d → RealSpace d) (v : ℕ → ℕ → testFunctions D),
      (∀ j, Tendsto (fun n => liftCore D (v j n)) atTop (𝓝 (S.b j))) ∧
      (∀ j, Tendsto (fun n => physical (v j n)) atTop
        (𝓝 ((S.basis.rep j).lp.toLp (S.φ j)))) ∧
      (∀ j i, Tendsto (fun n => gradCore i (v j n)) atTop (𝓝 (G j i))) ∧
      (∀ j i, ∀ w ∈ testFunctions (univ : Set (Euc d)),
        (∫ x, S.φ j x * pd i w x) = -(∫ x, G j i x * w x)) ∧
      ∀ (I : Finset ℕ) (a : ℕ → ℝ),
        ∑ i, ‖∑ j ∈ I, a j • G j i‖ ^ 2 = ∑ j ∈ I, dirichletEig0 D j * (a j) ^ 2 := by
  have hs (j : ℕ) : ∃ v : ℕ → testFunctions D,
      Tendsto (fun n => liftCore D (v n)) atTop (𝓝 (S.b j)) ∧
      Tendsto (fun n => physical (v n)) atTop (𝓝 ((S.basis.rep j).lp.toLp (S.φ j))) := by
    obtain ⟨v, F, he, hv, hF⟩ := S.basis.rep j
    have h : F = (S.basis.rep j).lp.toLp (S.φ j) :=
      Lp.ext (he.trans (S.basis.rep j).lp.coeFn_toLp.symm)
    exact ⟨v, hv, h ▸ hF⟩
  choose v hv hp using hs
  choose G hg using fun j i => gradCore_limit (hv j) i
  exact ⟨G, v, hv, hp, hg, fun j i => gradCore_weak (S.basis.rep j).lp (hp j) (hg j i),
    gradCore_energy_limit S hv hg⟩

private theorem realSpace_mass {F : RealSpace d} {f : Euc d → ℝ}
    (he : (F : Euc d → ℝ) =ᵐ[volume] f) : ‖F‖ ^ 2 = mass f := by
  rw [← real_inner_self_eq_norm_sq, inner_realSpace he he]
  simp only [mass, sq]

private theorem realSpace_mass_limit {F : ℕ → RealSpace d} {G : RealSpace d}
    {f : ℕ → Euc d → ℝ} {g : Euc d → ℝ} (ht : Tendsto F atTop (𝓝 G))
    (hf : ∀ n, (F n : Euc d → ℝ) =ᵐ[volume] f n) (hg : (G : Euc d → ℝ) =ᵐ[volume] g) :
    Tendsto (fun n => mass (f n - g)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ‖F n - G‖ ^ 2) atTop (𝓝 0) := by
    simpa using (ht.sub (tendsto_const_nhds (x := G))).norm.pow 2
  refine h.congr' (.of_forall fun n => realSpace_mass ?_)
  exact (Lp.coeFn_sub (F n) G).trans ((hf n).sub hg)

private theorem realSpace_sum (G : ℕ → RealSpace d) (I : Finset ℕ) (a : ℕ → ℝ) :
    (∫ x, (∑ j ∈ I, a j * G j x) ^ 2) = ‖∑ j ∈ I, a j • G j‖ ^ 2 := by
  refine (realSpace_mass (f := fun x => ∑ j ∈ I, a j * G j x) ?_).symm
  filter_upwards [Lp.coeFn_finsetSum I (fun j => a j • G j),
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (a j) (G j))] with x hx he
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => he j

/-- A single choice of weak gradients, with an exact energy formula and simultaneous
smooth approximations of each mode and all its derivatives in squared L² distance. -/
theorem gradients_approx (S : Patch.Spectrum D k) :
    ∃ g : ℕ → Fin d → Euc d → ℝ, (∀ j i, MemLp (g j i) 2) ∧
      (∀ j i, ∀ w ∈ testFunctions (univ : Set (Euc d)),
        (∫ x, S.φ j x * pd i w x) = -(∫ x, g j i x * w x)) ∧
      (∀ (I : Finset ℕ) (a : ℕ → ℝ),
        (∑ i : Fin d, ∫ x, (∑ j ∈ I, a j * g j i x)^2) =
        ∑ j ∈ I, dirichletEig0 D j * (a j)^2) ∧
      ∀ j, ∃ v : ℕ → testFunctions D,
        Tendsto (fun n => liftCore D (v n)) atTop (𝓝 (S.b j)) ∧
        Tendsto (fun n => mass ((v n).val - S.φ j)) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun n => mass (pd i (v n).val - g j i)) atTop (𝓝 0) := by
  obtain ⟨G, v, hv, hp, hg, hw, he⟩ := gradients_L2 S
  refine ⟨fun j i => G j i, fun j i => Lp.memLp (G j i), hw, ?_, ?_⟩
  · intro I a
    exact (Finset.sum_congr rfl fun i _ => realSpace_sum (fun j => G j i) I a).trans (he I a)
  · intro j
    refine ⟨v j, hv j, realSpace_mass_limit (hp j) (fun n => physicalAE (v j n))
      (S.basis.rep j).lp.coeFn_toLp, fun i => ?_⟩
    exact realSpace_mass_limit (hg j i) (fun n => gradCore_ae i (v j n)) EventuallyEq.rfl

theorem gradients {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k) :
    ∃ g : ℕ → Fin d → Euc d → ℝ, (∀ j i, MemLp (g j i) 2) ∧
      (∀ j i, ∀ v ∈ testFunctions (univ : Set (Euc d)),
        (∫ x, S.φ j x * pd i v x) = -(∫ x, g j i x * v x)) ∧
      ∀ (I : Finset ℕ) (a : ℕ → ℝ),
        (∑ i : Fin d, ∫ x, (∑ j ∈ I, a j * g j i x)^2) ≤
        ∑ j ∈ I, dirichletEig0 D j * (a j)^2 := by
  obtain ⟨g, hlp, hw, he, _⟩ := gradients_approx S
  exact ⟨g, hlp, hw, fun I a => (he I a).le⟩

end Stacks.Micro
