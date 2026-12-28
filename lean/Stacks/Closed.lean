-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.Balance
public import Stacks.Separation
public import Stacks.Thin

@[expose] public noncomputable section
namespace Stacks.Domain

theorem count_separation : CountSeparation :=
  fun h => (Separation.separated h).2.2

variable {U A B : Domain} {k : ℝ}

/-- Theorem B1.2 for every open line factor. No spectral separation or
analytic inequality is assumed. Both deficits use the closed cutoff. -/
theorem theorem_B1_2_line (hp : 2 ≤ A.dim) (hq : B.dim = 1)
    (hs : U.Splits A B) (hk : 0 < k) :
    let X := B.size * A.loss (U.time k)
    let Y := A.size * B.loss (U.time k)
    ((∀ u : ℝ, 0 < u → u ≤ k → 0 ≤ A.deficit u) → (X+Y)/17 ≤ U.deficit k) ∧
    ((∀ u : ℝ, 0 < u → u ≤ k → -A.meanDeficit 1 u / 2000 ≤ A.deficit u) →
      (X+Y)/24 ≤ U.deficit k) := by
  have h := theorem_B1_2 hp (Separation.separated hs)
    (Separation.separated (Regroup.splits_symm hs)) hk
    (fun _ => by omega) (fun _ => by omega)
  exact ⟨h.1,h.2.1⟩

/-- With a nonnegative count deficit through k on the first factor, the
deficit on the product pays at least the loss of the second factor times
the first volume. The second factor can have any positive dimension. -/
theorem second_loss (hp : 2 ≤ A.dim) (hs : U.Splits A B) (hk : 0 < k)
    (h : ∀ u : ℝ, 0 < u → u ≤ k → 0 ≤ A.deficit u) :
    A.size * B.loss (U.time k) ≤ U.deficit k := by
  have hz : A.NearBound k 0 := fun u hu huk => by simpa using h u hu huk
  simpa using reverse_near hp (Separation.separated hs) hk le_rfl hz

/-- For any two line factors and one more open set of finite positive volume
in any dimension, the closed count satisfies the strict Pólya bound. -/
theorem two_lines {C D : Domain} (hu : U.Splits C B) (hc : C.Splits A D)
    (ha : A.dim = 1) (hd : D.dim = 1) (hk : 0 < k) : 0 < U.deficit k := by
  have hh : 2 ≤ C.dim := by rw [hc.1, ha, hd]
  apply (mul_pos C.size_pos (B.loss_positive (U.time_pos hk))).trans_le
  exact second_loss hh hu hk fun _ h _ => rectangle (Separation.separated hc) ha hd h

/-- The general product conclusions, isolating the remaining paired
analytic estimates of Lemmas B4.1 and B4.2. -/
def JointAndMixture : Prop :=
  ∀ A B : Domain, 2 ≤ B.dim → Moment.MatchedBounds A B

theorem products_of_joint (analytic : JointAndMixture)
    {ι : Type} [Fintype ι] (V : ι → Domain) (h : U.Product V)
    (hn : 16 ≤ Fintype.card ι) (hk : 0 < k) :
    U.loss (U.time k)/1000 ≤ U.deficit k ∧ 0 < U.loss (U.time k)/1000 :=
  theorem_B1_1 count_separation (Moment.balance_all count_separation analytic) V h hn hk

theorem stability_of_joint (analytic : JointAndMixture) (hp : 2 ≤ A.dim)
    (hs : U.Splits A B) (hk : 0 < k) :
    let X := B.size * A.loss (U.time k)
    let Y := A.size * B.loss (U.time k)
    ((∀ u : ℝ, 0 < u → u ≤ k → 0 ≤ A.deficit u) → (X+Y)/17 ≤ U.deficit k) ∧
    ((∀ u : ℝ, 0 < u → u ≤ k → -A.meanDeficit 1 u / 2000 ≤ A.deficit u) →
      (X+Y)/24 ≤ U.deficit k) ∧
    (2 ≤ B.dim → max (X-15*Y) (Y-15*X) ≤ U.deficit k) :=
  theorem_B1_2 hp (Separation.separated hs) (Separation.separated (Regroup.splits_symm hs))
    hk (fun hq => Moment.balance_all count_separation analytic hs hq hk)
    (fun _ => Moment.balance_all count_separation analytic (Regroup.splits_symm hs) hp hk)

end Stacks.Domain
