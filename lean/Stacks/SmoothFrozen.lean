-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.WallMean
public import Stacks.SmoothSourceFinal

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.Packets Stacks.Edges Metric
open scoped ContDiff ENNReal
namespace Stacks.Short
variable {d : ℕ} {D : Set (Euc d)} {k t : ℝ}
    (S : Patch.Spectrum D k) (v : Euc d → ℝ)

/-- First mean of the energy of the semiclassical Dirichlet Laplacian. -/
def scaledTrace (h : ℝ) :=
  ∑' m : ℕ, max (1-h^2*dirichletEig0 D m) 0 * S.atom v m

theorem scaledTrace_eq (ht : 0 < t) :
    t^2 * scaledTrace S v t⁻¹ =
      ∑ m ∈ (retune S t).active, (t^2-dirichletEig0 D m) * S.atom v m := by
  have hv m : (t⁻¹)^2 * dirichletEig0 D m ≤ 1 ↔ dirichletEig0 D m ≤ t^2 := by
    rw [inv_pow,inv_mul_eq_div,div_le_one (by positivity)]
  unfold scaledTrace
  rw [tsum_eq_sum (s := (retune S t).active),Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro m hm
    have he := (hv m).mpr (((retune S t).mem_active m).mp hm)
    rw [max_eq_left (sub_nonneg.mpr he),← mul_assoc,mul_sub,mul_one,inv_pow,
      ← mul_assoc,mul_inv_cancel₀ (by positivity : t^2 ≠ 0),one_mul]
  intro m hm
  rw [(retune S t).mem_active,← hv,not_le] at hm
  rw [max_eq_right (sub_nonpos.mpr hm.le),zero_mul]

def surfaceWeight (D : Set (Euc d)) (v : Euc d → ℝ) :=
  unitBallVol (d-1) / 2^(d-1) * ∫ z in frontier D, v z ^ 2 ∂μH[((d-1 : ℕ) : ℝ)]

def phaseMean (d : ℕ) := ∫ s in Ioc (0:ℝ) 1, 2*s*(Stretch.c d*s^d)

theorem phaseMean_eq (d : ℕ) : phaseMean d = 2/((d:ℝ)+2)*Stretch.c d := by
  have he (s : ℝ) : 2*s*(Stretch.c d*s^d) = (2*Stretch.c d)*s^(d+1) := by rw [pow_succ];ring
  simp only [phaseMean,he,WallCos.moment _ _ zero_lt_one,one_pow,Nat.cast_add,Nat.cast_one]
  rw [show (d:ℝ)+1+1 = d+2 by ring]
  ring

def FrozenCoefficient (d : ℕ) (β : ℝ) :=
  ∃ (F : Slabs.Chart (d-1)) (W : ℝ → ℝ), ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ W 0 = 1 ∧
    Tendsto (WallCos.frozen F W) atTop (𝓝 β)

theorem FrozenCoefficient.value {β : ℝ} (h : FrozenCoefficient d β) (hd : 2 ≤ d) :
    β = -(2/((d:ℝ)+1)) * (Stretch.c (d-1)/4) := by
  obtain ⟨F,W,hw,hs,h0,ht⟩ := h
  have he := tendsto_nhds_unique ht
    (WallCos.frozen_limit F (show 1 ≤ d-1 by omega) hw hs h0)
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,show (d:ℝ)-1+2 = d+1 by ring] at he
  exact he

end Stacks.Short
