-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.EdgeFree
public import Stacks.ShortSum
public import Stacks.WaveMass

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum
open scoped ENNReal
namespace Stacks.Edges
variable {d n : ℕ} {D : Set (Euc d)} {k r : ℝ} {μ ν : Measure ℝ}

theorem count_split (S : Patch.Spectrum D k) (hk : 0 < k) (hr : 0 < r)
    {η : Euc d → ℝ} (hc : Continuous η) (hb : ∀ x, η x^2 ≤ 1)
    (ha : μ + ν = S.frequencies η r) :
    μ.real (Icc (-(k*r)) (k*r)) + ν.real (Icc (-(k*r)) (k*r)) =
      ∫ x in D, η x ^ 2 * S.ρ x := by
  have ht : (μ + ν) (Icc (-(k*r)) (k*r)) ≠ ⊤ := by
    rw [ha,S.frequency_mass _ hk.le hr]
    exact (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top).ne
  rw [on_interval ht,ha,S.frequency_trace _ hk.le hr hc hb]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := D) fun x hx => by rw [S.off x hx,mul_zero]).symm

/-- One interior spatial cutoff. Frequencies are expressed in units of r.
The spatial measure and phase coefficient remain in physical units. -/
structure Interior (d : ℕ) where
  D : Set (Euc d)
  k : ℝ
  positive : 0 < k
  r : ℝ
  pos : 0 < r
  S : Patch.Spectrum D k
  η : Euc d → ℝ
  cont : Continuous η
  bound : ∀ x, η x^2 ≤ 1

namespace Interior
variable (I : Interior d)

def q := I.k * I.r
def actual := I.S.frequencies I.η I.r
def coeff := Stretch.c d * (∫ z in I.D, I.η z^2) / I.r^d
def value := Short.deficit I.S I.η / I.q^(d-1)

variable {B : Band} {X : ℕ → Interior d} {b T C α : ℝ}

/-- The decomposition is an equality of positive measures. In particular
the two contributions cannot shift or discard an eigenvalue at the edge. -/
def Split (X : ℕ → Interior d) (B : Band) (T b C α : ℝ) :=
  ∃ (G : Piece B (d-1) (fun j => (X j).q) T C)
    (F : Piece B (d-1) (fun j => (X j).q) b α),
    ∀ᶠ j in atTop, G.actual j + F.actual j = (X j).actual ∧
      ∀ s, G.w j s + F.w j s = free (d-1) (X j).coeff s

theorem split_bound (hq : Tendsto (fun j => (X j).q) atTop atTop)
    (hb : 0 < b) (ht : 0 < T) (hc : 0 < C) (ha : 0 < α)
    (h : Split X B T b C α) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, |(X j).value| ≤ 4 * B.weight d * (C/T + α/b) + ε := by
  obtain ⟨G,F,h⟩ := h
  filter_upwards [h,G.estimate hq ht hc (half_pos he),F.estimate hq hb ha (half_pos he)]
    with j hj hg hf
  let I := X j
  have hp : 0 < I.q := mul_pos I.positive I.pos
  have hd : d - 1 + 1 = d := Nat.sub_add_cancel I.S.dim
  have hs := count_split I.S I.positive I.pos I.cont I.bound hj.1
  have hs' := free_pair (G.measurable j) (G.positive j) (F.positive j) hp hj.2
  rw [hd] at hs' hg hf
  have hv : (X j).value = G.relative j + F.relative j := by
    unfold Piece.relative
    rw [← add_div,show ∀ a b c d : ℝ, a-b+(c-d) = a+c-(b+d) by intros;ring]
    change I.value = ((G.actual j).real (Icc (-I.q) I.q) + (F.actual j).real (Icc (-I.q) I.q) -
      ((density (G.w j)).real (Icc (-I.q) I.q) + (density (F.w j)).real (Icc (-I.q) I.q))) /
      I.q^(d-1)
    rw [hs',show I.q = I.k * I.r from rfl,hs]
    rw [show (X j).coeff = I.coeff from rfl]
    unfold value Short.deficit coeff q
    rw [mul_pow]
    have hr := I.pos
    congr 2
    field_simp
    ring
  rw [hv]
  exact (abs_add_le _ _).trans ((add_le_add hg hf).trans_eq (by ring))

end Interior
end Stacks.Edges
