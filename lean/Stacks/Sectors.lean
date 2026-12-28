-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Ball
public import Stacks.ProfileIntegrals

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped Convolution ContDiff
namespace Stacks.Ball
open Stationary RadialVariationalModel

/-- Remaining links to radial functions. The profiles need their ordinary
radial Plancherel data, exponential type and the variations in the radial
space. The interval representation is derived from these data. -/
def Representation (m : ℕ) (D : DilationFamily) : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ v : (D.model R).V, ∀ z : (D.model R).Z,
    ∃ F G : ℂ → ℂ, ((∀ w, F w = 0) → v = 0) ∧ Radial.Data R (m-1) F G ∧
    ∀ η, Even.Test R η →
      ∃ (v' : (D.model R).V) (z' : (D.model R).Z),
        spectralVariation m F G (variationF η) (variationG η) =
          (D.model R).variation 1 (v,z) (v',z')

theorem radial_positive {m : ℕ} (hm : 1 ≤ m)
    {D : DilationFamily} (rep : Representation m D) {R a : ℝ}
    (hr : 0 < R) (ha : 0 ≤ a) {v : (D.model R).V} (hv : v ≠ 0) :
    0 < (D.model R).energy a v := by
  by_contra! h
  obtain ⟨R',hr',w,z,hw,_,_,_,_,_,hvar⟩ :=
    D.exists_unit_stationary_pair_of_failure hr ha hv h
  obtain ⟨F,G,hF,hdata,ht⟩ := rep R' hr' w z
  apply hw
  apply hF
  refine (Radial.unique hr' hm hdata ?_).1
  intro η hη
  obtain ⟨v',z',heq⟩ := ht η hη
  exact heq.trans (hvar v' z')

/-- Spherical-harmonic expansion at radius R. The dimension of each
term is n + 2ℓ. Repeated degrees permit multiplicities and real and
imaginary parts. A nonzero input has a nonzero component. -/
def Sectors (n : ℕ) (D : ℕ → DilationFamily) : Prop :=
  ∀ (c : Euc n) (R a : ℝ), 0 < R → 0 ≤ a → ∀ v : L2Euc n,
    SupportedH1 (Metric.ball c R) v →
    ∃ (l : ℕ → ℕ) (u : ∀ i : ℕ, ((D (n + 2 * l i)).model R).V),
      HasSum (fun i => ((D (n + 2 * l i)).model R).energy a (u i))
        (form (Metric.ball c R) a v) ∧
      (v ≠ 0 → ∃ i, u i ≠ 0)

/-- Theorem 1.3, conditional on the spherical-harmonic expansion and
radial transform representation. -/
theorem from_sector_models {n : ℕ} (hn : 1 ≤ n) (D : ℕ → DilationFamily)
    (sec : Sectors n D) (rep : ∀ l, Representation (n+2*l) (D (n+2*l))) : Estimate n := by
  intro c R a hr ha v hv hne
  obtain ⟨l,u,he,hactive⟩ := sec c R a hr ha v hv
  have hpos (i : ℕ) (hi : u i ≠ 0) : 0 < ((D (n+2*l i)).model R).energy a (u i) :=
    radial_positive (by omega) (rep (l i)) hr ha hi
  have hnn (i : ℕ) : 0 ≤ ((D (n+2*l i)).model R).energy a (u i) := by
    by_cases hz : u i = 0
    · simp [hz, RadialVariationalModel.energy]
    exact (hpos i hz).le
  obtain ⟨i,hi⟩ := hactive hne
  rw [← he.tsum_eq]
  exact (hpos i hi).trans_le (he.summable.le_tsum i (fun j _ => hnn j))

theorem theorem_1_3 {n : ℕ} (hn : 1 ≤ n) (D : ℕ → DilationFamily)
    (sec : Sectors n D) (rep : ∀ m, 1 ≤ m → Representation m (D m)) : Estimate n :=
  from_sector_models hn D sec (fun _ => rep _ (by omega))

/-- In even transverse dimension every sector uses the even kernel. -/
theorem theorem_1_3_even {n : ℕ} (hn : 1 ≤ n) (_he : n % 2 = 0)
    (D : ℕ → DilationFamily) (sec : Sectors n D)
    (rep : ∀ l, Representation (n+2*l) (D (n+2*l))) : Estimate n :=
  from_sector_models hn D sec rep

end Stacks.Ball
