-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.CausalZero
public import Stacks.Fundamental
public import Stacks.LocalJets
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution
namespace Stacks.Local
open Stacks.Causal
variable {R : ℝ} {L : ℕ} {b f g φ : ℝ → ℝ}


def represents (R : ℝ) (c : Fin L → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Iio R →
    (∫ x, applyJ f x * op L ψ x) = ∑ i, c i * iteratedDeriv i.val ψ (-R)

def signs (c : Fin L → ℝ) (i : Fin L) := c i * (-1:ℝ)^i.val

def series (R : ℝ) (c : Fin L → ℝ) (x : ℝ) := Odd.expansion c (x+R)

theorem integrate_series (h : Even.Test R φ) (c : Fin L → ℝ) :
    Integrable (fun x => series R c x * φ x) ∧
    (∫ x, series R c x * φ x) = ∑ i, c i * ∫ x, jet R L i.val x * φ x := by
  have hi (i : Fin L) : Integrable (fun x => c i * (jet R L i.val x * φ x)) :=
    (jet_int i.isLt h).const_mul _
  have he (x) : series R c x * φ x = ∑ i, c i * (jet R L i.val x * φ x) := by
    simp only [series,Odd.expansion,Finset.sum_mul,jet,mul_assoc]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul]

theorem recovery (hr : 0 < R) (hl : 1 ≤ L) (hf : Integrable f) (hs : Even.Supported R f)
    {c : Fin L → ℝ} (hc : represents R c f) :
    ∀ᵐ x, x ∈ Ioo (-R) R → f x = series R (signs c) x := by
  let u := series R (signs c)
  have hcont : ContinuousOn u (Ioo (-R) R) := by
    unfold u series
    exact (Odd.continuousOn_expansion (T := 2*R) (signs c)).comp
      (show ContinuousOn (fun x => x+R) _ by fun_prop)
      (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hloc := hcont.locallyIntegrableOn (μ := volume) measurableSet_Ioo
  have hz : ∀ᵐ x, x ∈ Ioo (-R) R → (f - u) x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.locallyIntegrable.locallyIntegrableOn _).sub hloc)
    intro ψ hd hk ht
    have h : Even.Test R ψ := ⟨hd,ht⟩
    obtain ⟨ha,hb,hs'⟩ := backward_test h hr hl
    obtain ⟨hu,he⟩ := integrate_series h (signs c)
    have hi := pair_int (of_supported hf hs) hd.continuous hk
    have eq : (∫ x, f x * ψ x) = ∫ x, u x * ψ x := by
      rw [← inverse hr hl hf hs h,hc _ ha hb hs',he]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [backward_jet i.isLt h,signs,mul_assoc]
    have hx (x) : ψ x • (f-u) x = f x * ψ x - u x * ψ x := by
      rw [smul_eq_mul,Pi.sub_apply,mul_comm,sub_mul]
    simp_rw [hx]
    rw [integral_sub hi hu,eq,sub_self]
  exact hz.mono fun _ ht hh => sub_eq_zero.mp (ht hh)

theorem translate_rep {u : ℝ → ℝ} (hu : f =ᵐ[volume] u)
    (hs : Even.Supported R f) (hc : ∀ j < L, Continuous (iteratedDeriv j u))
    {c : Fin L → ℝ} (he : ∀ᵐ x, x ∈ Ioo (-R) R → f x = series R c x) :
    (∀ᵐ y, f y = shifted R u (y+R)) ∧
    (∀ j < L, Continuous (iteratedDeriv j (shifted R u))) ∧
    (shifted R u =ᵐ[volume.restrict (Ioi (2*R))] 0) ∧
    (shifted R u =ᵐ[volume.restrict (Ioo 0 (2*R))] Odd.expansion c) := by
  have ht := (measurePreserving_add_right volume (-R)).quasiMeasurePreserving
  refine ⟨hu.trans (shifted_ae R u),?_,?_,?_⟩
  · intro j hj
    unfold shifted
    rw [iteratedDeriv_comp_sub_const]
    exact (hc j hj).comp (continuous_id.sub continuous_const)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (ht.ae hs),
      ae_restrict_of_ae (ht.ae hu)] with x hx hs' hu'
    change u (x-R) = 0
    rw [sub_eq_add_neg,← hu']
    exact hs' (fun h => by linarith [h.2,show 2*R < x from hx])
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (ht.ae he),
      ae_restrict_of_ae (ht.ae hu)] with x hx he' hu'
    change u (x-R) = Odd.expansion c x
    rw [sub_eq_add_neg,← hu',he' ⟨by linarith [hx.1],by linarith [hx.2]⟩]
    simp [series]

end Stacks.Local
