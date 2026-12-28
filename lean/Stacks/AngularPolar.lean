-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.PairProbe
public import Stacks.ProfileInterval

@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l m : ℕ} {R a : ℝ} {F G : ℂ → ℂ}


abbrev Direction (n : ℕ) := sphere (0 : Euc n) 1
def σ (n : ℕ) : Measure (Direction n) := (volume : Measure (Euc n)).toSphere

instance finite (n : ℕ) : IsFiniteMeasure (σ n) := by unfold σ; infer_instance
instance positive (n : ℕ) : (σ n).IsOpenPosMeasure := by unfold σ; infer_instance

def angular (g : Euc n → ℝ) (r : ℝ) : ℝ :=
  ∫ θ : Direction n, g (r • θ.val) ∂σ n

theorem polar (hn : 1 ≤ n) {g : Euc n → ℝ} (hg : Integrable g) :
    (∫ p, g p) = ∫ r in Ioi (0:ℝ), r^(n-1) * angular g r := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let U := homeomorphUnitSphereProd (Euc n)
  let H := fun y : Direction n × Ioi (0:ℝ) => g (y.2.val • y.1.val)
  have hm := (volume : Measure (Euc n)).measurePreserving_homeomorphUnitSphereProd
  have he : H ∘ U = g ∘ (Subtype.val : ({0}ᶜ : Set (Euc n)) → Euc n) := by
    funext x
    exact congrArg g (congrArg Subtype.val (U.symm_apply_apply x))
  have hi : Integrable H ((σ n).prod (Measure.volumeIoiPow (n-1))) := by
    have hh := (hm.integrable_comp_emb (g := H) U.measurableEmbedding).mp
    rw [finrank_euclideanSpace_fin] at hh
    apply hh
    rw [he]
    exact (integrableOn_iff_comap_subtypeVal (by measurability)).mp hg.integrableOn
  have hr := hm.integral_comp U.measurableEmbedding H
  rw [finrank_euclideanSpace_fin] at hr
  calc
    _ = ∫ p : ({0}ᶜ : Set (Euc n)), g p.val ∂((volume : Measure (Euc n)).comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl g,restrict_compl_singleton]
    _ = ∫ p, H p ∂(σ n).prod (Measure.volumeIoiPow (n-1)) := by
      change (∫ p : ({0}ᶜ : Set (Euc n)), (g ∘ Subtype.val) p
        ∂(volume : Measure (Euc n)).comap (↑)) = _
      rw [← he]
      exact hr
    _ = ∫ r : Ioi (0:ℝ), angular g r.val ∂Measure.volumeIoiPow (n-1) := integral_prod_symm H hi
    _ = _ := by
      simp only [Measure.volumeIoiPow,ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi fun r => Real.toNNReal (r^(n-1)) • angular g r,
        setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_]
      · rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),smul_eq_mul]
      · exact (measurable_subtypeVal.pow_const _).real_toNNReal

end Stacks.Angular
