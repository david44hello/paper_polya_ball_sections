-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.FlightGrid

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.Polytope Metric
open scoped RealInnerProductSpace
namespace Stacks.Packets
variable {d M : ℕ} {P : ℕ → Body d M} {c w : Euc d} {t T δ : ℝ}
    {F : ℕ → ℝ → Place d}

def Admits (P : ℕ → Body d M) (c w : Euc d) (δ t : ℝ) :=
  ∃ (N : ℕ) (l : ℝ), t = (N+2 : ℕ)*l ∧
    ∀ᶠ j in atTop, ∃ G, Landing (P j) δ c w l N G

theorem Track.nearby (H : Track P c w T F) (ht : |t| < T) (ht' : t ≠ 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,t), Admits P c w z.1 z.2 := by
  obtain ⟨r,hr,hs⟩ := H.stencil
  obtain ⟨b,hb,hb'⟩ := H.endpoint ht.le ht'
  obtain ⟨E,hE,h₀,he⟩ := H.regular
  obtain ⟨N,l,_,hl,hsl,hm⟩ := divide hE ht' (lt_min hr hb)
  let L (s : ℝ) := s / (N+2 : ℕ)
  have hL : Continuous L := by unfold L;fun_prop
  have htL : L t = l := by unfold L;rw [hl,mul_div_cancel_left₀ _ (by positivity)]
  have hz s : s = (N+2 : ℕ)*L s := (mul_div_cancel₀ _ (by positivity)).symm
  have hfit : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,t), ∀ k ∈ {k : ℤ | k.natAbs ≤ N+1},
      ∀ᶠ j in atTop, closedBall (timed F (L z.2) j k).c z.1 ⊆ (P j).region := by
    refine (eventually_all_finite (segment_index (N+1))).mpr ?_
    intro k hk
    change k.natAbs ≤ N+1 at hk
    have ha := he ((k:ℝ)*l) ((node_time hk hl).trans ht.le) (by
      by_cases h : k = 0
      · simpa only [h,Int.cast_zero,zero_mul] using h₀
      exact hm k h hk)
    have hc : Continuous (fun z : ℝ × ℝ => (z.1,(k:ℝ)*L z.2)) := by fun_prop
    have h := hc.tendsto (0,t)
    simp only [htL] at h
    exact h.eventually ha
  have h₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,t), |z.1| < min r b :=
    (continuous_fst.abs.tendsto _).eventually_lt_const (by simpa using lt_min hr hb)
  have h₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,t), |L z.2| < min r b :=
    ((hL.comp continuous_snd).abs.tendsto _).eventually_lt_const (by simpa [htL] using hsl)
  have h₃ : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,t), |z.2| < T :=
    (continuous_snd.abs.tendsto _).eventually_lt_const ht
  have h₄ : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,t), dist z.2 t < b :=
    ((continuous_snd.dist (continuous_const (y := t))).tendsto _).eventually_lt_const (by simpa using hb)
  filter_upwards [hfit,h₁,h₂,h₃,h₄] with z hfit hz₁ hz₂ hz₃ hz₄
  obtain ⟨ha,hc⟩ := lt_min_iff.mp hz₁
  obtain ⟨hd,hf⟩ := lt_min_iff.mp hz₂
  have hpass := hs _ _ ha hd N (by rw [← hz];exact hz₃.le)
  have hend := hb' _ _ _ hc hz₄ hf N (hz _)
  refine ⟨N,L z.2,hz _,?_⟩
  filter_upwards [hpass,hend,(eventually_all_finite (segment_index (N+1))).mpr hfit]
    with j hp he hm
  refine ⟨timed F (L z.2) j,?_⟩
  exact { origin := by simp [timed,H.origin]
          fits := fun k hk => hm k hk
          pass := hp
          plus := by linarith [he (N+1 : ℕ) (by omega),abs_nonneg (L z.2)]
          minus := by linarith [he (-(↑(N+1 : ℕ) : ℤ)) (by omega),abs_nonneg (L z.2)]
          clear := he }

end Stacks.Packets
