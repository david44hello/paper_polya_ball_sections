-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketSpectrum

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open scoped FourierTransform ContDiff

namespace Stacks.Edges

theorem Profile.schwartz {f : ℝ → ℝ} {R : ℝ} (hf : Profile f R) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ x, g x = f x := by
  let F := fun x => (f x : ℂ)
  have hc : ContDiff ℝ ∞ (𝓕 F) := by
    apply Real.contDiff_fourier (N := ⊤)
    intro n _
    simpa only [F,Real.norm_eq_abs,Complex.norm_real,abs_mul,abs_pow,abs_abs] using (hf.rapid n).abs
  have hk : HasCompactSupport (𝓕 F) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    intro x hx
    exact abs_le.mp (le_of_not_gt fun h => hx (hf.limited x h))
  have h : Continuous F := Complex.continuous_ofReal.comp hf.cont
  have hi : Integrable F := hf.integrable.ofReal
  have he := h.fourierInv_fourier_eq hi (hc.continuous.integrable_of_hasCompactSupport hk)
  refine ⟨𝓕⁻ (hk.toSchwartzMap hc),fun x => ?_⟩
  rw [SchwartzMap.fourierInv_coe]
  exact congrFun he x

theorem Profile.decay {f : ℝ → ℝ} {R : ℝ} (hf : Profile f R) (n : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, (1+|s|)^n * |f s| ≤ C := by
  obtain ⟨g,hg⟩ := hf.schwartz
  have h (s : ℝ) := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (n,0)) (k := n) (n := 0) le_rfl le_rfl g s
  simp only [norm_iteratedFDeriv_zero,hg,Complex.norm_real,Real.norm_eq_abs] at h
  exact ⟨_,h⟩


theorem Profile.decay_zero {f : ℝ → ℝ} {R : ℝ} (hf : Profile f R) :
    Tendsto f atBot (𝓝 0) := by
  obtain ⟨C,hC⟩ := hf.decay 1
  have he : Tendsto (fun x : ℝ => 1 + |x|) atBot atTop :=
    tendsto_atTop_mono (f := fun x : ℝ => -x) (fun x => by linarith [neg_le_abs x])
      tendsto_neg_atBot_atTop
  apply squeeze_zero_norm _ ((tendsto_const_nhds (x := C)).div_atTop he)
  intro x
  rw [Real.norm_eq_abs,le_div_iff₀ (by positivity : 0 < 1+|x|),mul_comm]
  simpa only [pow_one] using hC x

end Stacks.Edges

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}

def centerFreq (q s : ℝ) := (q+s)/(2*π)
def shifted (q s : ℝ) (w ξ : Euc d) := FreeWave.freq (ξ + centerFreq q s • w)

theorem center_limit {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) (s : ℝ) :
    Tendsto (fun j => centerFreq (Q j) s) atTop atTop := by
  refine tendsto_atTop.mpr fun x => ?_
  filter_upwards [hQ.eventually (eventually_ge_atTop (x*(2*π)-s))] with j hj
  exact (le_div_iff₀ (by positivity : 0 < 2*π)).mpr (by linarith)

theorem offset_limit {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) (s : ℝ)
    (hw : ‖w‖ = 1) (ξ : Euc d) :
    Tendsto (fun j => shifted (Q j) s w ξ - Q j) atTop (𝓝 (s + 2*π*⟪ξ,w⟫)) := by
  have h := ((norm_shift (center_limit hQ s) (w := fun _ => w) (fun _ => hw) ξ).const_mul
    (2*π)).add_const (s + 2*π*⟪ξ,w⟫)
  rw [mul_zero,zero_add] at h
  refine h.congr' (.of_forall fun j => ?_)
  simp only [shifted,FreeWave.freq,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hw,centerFreq]
  field_simp
  ring

theorem edges_limit (hf : Profile f a) {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) (s : ℝ)
    (hw : ‖w‖ = 1) (ξ : Euc d) :
    Tendsto (fun j => edges f (Q j) (shifted (Q j) s w ξ)) atTop
      (𝓝 (f (s + 2*π*⟪ξ,w⟫))) := by
  have hh : Tendsto (fun j => -shifted (Q j) s w ξ - Q j) atTop atBot := by
    apply tendsto_atBot_mono _ (tendsto_neg_atTop_atBot.comp hQ)
    intro j
    have hn : 0 ≤ shifted (Q j) s w ξ := by unfold shifted FreeWave.freq;positivity
    dsimp only [Function.comp_apply]
    linarith
  simpa only [Function.comp_apply,add_zero,edges] using
    ((hf.cont.tendsto _).comp (offset_limit hQ s hw ξ)).add (hf.decay_zero.comp hh)

theorem offset_bound (hq : 0 ≤ q+s) (hw : ‖w‖ = 1) (ξ : Euc d) :
    |s| ≤ |shifted q s w ξ - q| + FreeWave.freq ξ := by
  have he : 2*π*‖centerFreq q s • w‖ = q+s := by
    rw [norm_smul,hw,mul_one,Real.norm_of_nonneg (by unfold centerFreq;positivity)]
    unfold centerFreq
    field_simp
  have hh := abs_norm_sub_norm_le (ξ + centerFreq q s • w) (centerFreq q s • w)
  rw [add_sub_cancel_right] at hh
  have hz : |s-(shifted q s w ξ-q)| ≤ FreeWave.freq ξ := by
    rw [show s-(shifted q s w ξ-q) = q+s-shifted q s w ξ by ring,abs_sub_comm,shifted,
      FreeWave.freq,← he,← mul_sub,abs_mul,abs_of_pos (show 0 < 2*π by positivity)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  linarith [abs_sub_abs_le_abs_sub s (shifted q s w ξ - q)]

end Stacks.Packets
