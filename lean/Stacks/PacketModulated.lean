-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketVary

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {g : Euc d → ℂ}

def modulated (p : Euc d) (f : Euc d → ℂ) (x : Euc d) :=
  FreeWave.phase x p * f x

theorem mod_transform (p : Euc d) (f : Euc d → ℂ) :
    𝓕 (modulated p f) = fun ξ => 𝓕 f (ξ-p) := by
  funext ξ
  rw [Real.fourier_eq',Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [modulated,FreeWave.phase,smul_eq_mul,← mul_assoc,← Complex.exp_add,
    inner_sub_right,real_inner_comm x p]
  push_cast
  ring_nf

theorem packet {R : ℕ → ℝ} {w : ℕ → Euc d} (hR : Tendsto R atTop atTop)
    (hw : ∀ j, ‖w j‖ = 1) (t : ℝ)
    (G : ℕ → SchwartzMap (Euc d) ℂ) (g : SchwartzMap (Euc d) ℂ)
    (ht : Tendsto (fun j => ∫ ξ, ‖G j ξ - g ξ‖^2) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ‖spread (𝓕 (modulated (R j • w j) (G j))) t (w j) x‖^2)
      atTop (𝓝 0) := by
  have hi (v : SchwartzMap (Euc d) ℂ) : Integrable (fun ξ => ‖v ξ‖^2) :=
    (memLp_two_iff_integrable_sq_norm v.continuous.aestronglyMeasurable).mp (v.memLp 2 (by norm_num))
  have he (j : ℕ) : (∫ ξ, ‖(𝓕 (G j) : SchwartzMap (Euc d) ℂ) ξ - (𝓕 g : SchwartzMap (Euc d) ℂ) ξ‖^2) = ∫ ξ, ‖G j ξ - g ξ‖^2 := by
    have hh := (plancherel_core (G j - g).integrable ((G j - g).memLp 2 (by norm_num))).2
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_sub] at hh
    exact hh
  have hh : Tendsto (fun j => ∫ ξ, ‖(𝓕 (G j) : SchwartzMap (Euc d) ℂ) ξ - (𝓕 g : SchwartzMap (Euc d) ℂ) ξ‖^2) atTop (𝓝 0) := by
    simp_rw [he]
    exact ht
  simp_rw [mod_transform,← SchwartzMap.fourier_coe]
  exact varying hR hw t (G := fun j => ⇑(𝓕 (G j) : SchwartzMap (Euc d) ℂ)) (g := ⇑(𝓕 g : SchwartzMap (Euc d) ℂ))
    (fun j => (𝓕 (G j)).integrable) (fun j => hi _) (hi _) (fun j => hi (𝓕 (G j) - 𝓕 g)) hh

end Stacks.Packets
