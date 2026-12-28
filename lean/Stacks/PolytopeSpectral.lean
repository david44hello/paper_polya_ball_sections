-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.PolytopeGeometry

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Drum
open scoped Pointwise RealInnerProductSpace

namespace Stacks.Polytope

/-! ### Frequency convention and statements of Theorem A1.5 -/

variable {d M : ℕ}

/-- Phase space density in the frequency convention. -/
def c (d : ℕ) : ℝ := unitBallVol d / (2 * Real.pi)^d

theorem c_pos (d : ℕ) : 0 < c d := by
  have hu : 0 < unitBallVol d :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc d) zero_lt_one).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  unfold c
  positivity

namespace Body

variable (P : Body d M)

/-- Closed Dirichlet count at frequency k, including equality. -/
def N (k : ℝ) : ℝ := dirichletCount P.region (k^2)

def phase (k : ℝ) := vol P.region * k^d

def wall (k : ℝ) := P.surface * k^(d-1)

def remainder (k : ℝ) := P.N k - c d * P.phase k + (c (d-1) / 4) * P.wall k

def aspect := P.diameter / P.inradius

theorem phase_pos {k : ℝ} (hk : 0 < k) : 0 < P.phase k :=
  mul_pos P.volume_pos (pow_pos hk _)

theorem wall_pos {k : ℝ} (hk : 0 < k) : 0 < P.wall k :=
  mul_pos P.surface_pos (pow_pos hk _)

theorem phase_le_wall {k : ℝ} (hk : 0 < k) (hd : 0 < d) :
    P.phase k ≤ P.wall k * (k * P.inradius) := by
  unfold phase wall
  calc
    _ ≤ P.surface * P.inradius * k ^ d :=
      mul_le_mul_of_nonneg_right P.volume_le_surface_mul_radius (pow_pos hk _).le
    _ = _ := by rw [show k^d = k^(d-1) * k by rw [← pow_succ, Nat.sub_add_cancel hd]]; ring

end Body

/-- The uniform little-o, in epsilon form. K is independent of the shape. -/
def UniformWeyl (d M : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (P : Body d M) (k : ℝ),
    0 < k → K ≤ k * P.inradius → |P.remainder k| ≤ ε * P.wall k

/-- Both alternatives use the same constants. -/
def UniformGap (M : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (P : Body 3 M) (k : ℝ), 0 < k →
    C ≤ P.phase k ∨ C ≤ P.aspect →
    P.N k ≤ c 3 * P.phase k - ε * P.phase k / (1 + k * P.inradius)

/-- The inclusive count implies a strict bound for the one-based index. -/
def HighIndex (M : ℕ) : Prop :=
  ∃ J : ℕ, 0 < J ∧ ∀ (P : Body 3 M) (j : ℕ), J ≤ j →
    ((j : ℝ) / (c 3 * vol P.region)) ^ ((2 : ℝ) / 3) < dirichletEig P.region j

/-! ### Passing from the closed count to the variational eigenvalues

The count in Core uses ncard. We must exclude infinite sublevel sets, on which
ncard would be zero. The lower half of Weyl's law suffices for this purpose.
-/

theorem UniformWeyl.positive_count (hw : UniformWeyl d M) (hd : 0 < d)
    (P : Body d M) (b : ℝ) : ∃ k : ℝ, b ≤ k ∧ 0 < k ∧ 0 < P.N k := by
  obtain ⟨K,hK,H⟩ := hw 1 zero_lt_one
  have hr := P.radius_pos
  have hc := mul_pos (c_pos d) P.volume_pos
  obtain ⟨k,hk⟩ := exists_gt (max (max b (K / P.inradius))
    ((1 + c (d-1) / 4) * P.surface / (c d * vol P.region)))
  rcases max_lt_iff.mp hk with ⟨h₁,h₂⟩
  rcases max_lt_iff.mp h₁ with ⟨hb,h₃⟩
  have hp := (div_pos hK hr).trans h₃
  refine ⟨k,hb.le,hp,?_⟩
  have he := (abs_le.mp (H P k hp ((div_lt_iff₀ hr).mp h₃).le)).1
  have hl := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp h₂) (pow_pos hp (d-1))
  unfold Body.remainder Body.phase Body.wall at he
  rw [show k^d = k^(d-1) * k by rw [← pow_succ, Nat.sub_add_cancel hd]] at he
  linarith

theorem UniformWeyl.finite_sublevel (hw : UniformWeyl d M) (hd : 0 < d)
    (P : Body d M) (E : ℝ) : {i | dirichletEig0 P.region i ≤ E}.Finite := by
  obtain ⟨k,hk,_,hh⟩ := hw.positive_count hd P (E+1)
  have he : E ≤ k^2 := by nlinarith [sq_nonneg (k-1)]
  have hf : {i | dirichletEig0 P.region i ≤ k^2}.Finite := by
    by_contra h
    have hinf : {i | dirichletEig0 P.region i ≤ k^2}.Infinite := h
    simp only [Body.N, dirichletCount, ite_eq_right P.nonempty.ne_empty, hinf.ncard,
      Nat.cast_zero, lt_self_iff_false] at hh
  exact hf.subset (fun _ h => le_trans h he)

/-- Dimension reduction inside a trial space, independent of spectral theory. -/
theorem subspace_of_dim {X : Type} [AddCommGroup X] [Module ℝ X] (V : Submodule ℝ X)
    {l : ℕ} (hl : 0 < l) (hle : l ≤ Module.finrank ℝ V) :
    ∃ W : Submodule ℝ X, W ≤ V ∧ Module.finrank ℝ W = l := by
  have : Module.Finite ℝ V := Module.finite_of_finrank_pos (hl.trans_le hle)
  let e := Fin.castLEEmb hle
  let b := Module.finBasis ℝ V
  let U := Submodule.span ℝ (range (b ∘ e))
  refine ⟨U.map V.subtype, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card (b.linearIndependent.comp e e.injective),
    Fintype.card_fin]

def trialBounds (D : Set (Euc d)) (k : ℕ) : Set ℝ :=
  {m | ∃ V : Submodule ℝ (Euc d → ℝ), V ≤ testFunctions D ∧ Module.finrank ℝ V = k+1 ∧
    ∀ u ∈ V, energy u ≤ m * mass u}

theorem trialBounds_anti (D : Set (Euc d)) : Antitone (trialBounds D) := by
  rintro i j hij m ⟨V,hV,hj,H⟩
  obtain ⟨W,hW,hr⟩ := subspace_of_dim V (Nat.succ_pos i) (by omega)
  exact ⟨W,hW.trans hV,hr,fun u hu => H u (hW hu)⟩

theorem trialBounds_nonempty {D : Set (Euc d)} {E : ℝ} (hE : 0 ≤ E)
    (hf : {i | dirichletEig0 D i ≤ E}.Finite) (j : ℕ) : (trialBounds D j).Nonempty := by
  by_contra he
  obtain ⟨l,hl⟩ := hf.bddAbove
  have hbig : j + l + 1 ∈ {i | dirichletEig0 D i ≤ E} := by
    have hem : trialBounds D (j+l+1) = ∅ := Set.not_nonempty_iff_eq_empty.mp
      (fun h => he (h.mono (trialBounds_anti D (by omega))))
    change sInf (trialBounds D (j+l+1)) ≤ E
    rw [hem, Real.sInf_empty]
    exact hE
  have := hl hbig
  omega

/-- At nonnegative energy, a finite sublevel set forces a nonempty trial class
in every dimension and ensures downward closure of that sublevel set. -/
theorem eig_le_of_le_index {D : Set (Euc d)} {E : ℝ} (hE : 0 ≤ E)
    (hf : {i | dirichletEig0 D i ≤ E}.Finite)
    {i j : ℕ} (hij : i ≤ j) (hj : dirichletEig0 D j ≤ E) : dirichletEig0 D i ≤ E := by
  change sInf (trialBounds D i) ≤ E
  by_cases hb : BddBelow (trialBounds D i)
  · have hne := trialBounds_nonempty hE hf j
    exact (csInf_le_csInf hb hne (trialBounds_anti D hij)).trans hj
  rw [Real.sInf_of_not_bddBelow hb]
  exact hE

theorem eig_gt_of_count_lt {D : Set (Euc d)} (hne : D.Nonempty) {E : ℝ} (hE : 0 ≤ E)
    (hf : {i | dirichletEig0 D i ≤ E}.Finite) {j : ℕ} (h : dirichletCount D E < j) :
    E < dirichletEig D j := by
  by_contra! hle
  have hs : Iio j ⊆ {i | dirichletEig0 D i ≤ E} := by
    intro i hi
    exact eig_le_of_le_index hE hf (Nat.le_sub_one_of_lt hi) hle
  rw [dirichletCount, ite_eq_right hne.ne_empty] at h
  exact h.not_ge ((Set.ncard_Iio_nat j) ▸ Set.ncard_le_ncard hs hf)


/-- The explicit index threshold is any positive integer at least c₃ C. -/
theorem highIndex_of_gap (hw : UniformWeyl 3 M) (hg : UniformGap M) : HighIndex M := by
  obtain ⟨C,hC,ε,hε,H⟩ := hg
  obtain ⟨J,hJ⟩ := exists_nat_gt (c 3 * C)
  have hc := c_pos 3
  have hJp : 0 < J := by exact_mod_cast (mul_pos hc hC).trans hJ
  refine ⟨J,hJp,?_⟩
  intro P j hj
  have hjp : 0 < (j : ℝ) := by exact_mod_cast hJp.trans_le hj
  have hv := P.volume_pos
  let x := (j : ℝ) / (c 3 * vol P.region)
  have hx : 0 < x := div_pos hjp (mul_pos hc hv)
  let k := x ^ ((1 : ℝ) / 3)
  have hk : 0 < k := Real.rpow_pos_of_pos hx _
  have hk₃ : k^3 = x := by
    unfold k
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have hk₂ : k^2 = x ^ ((2 : ℝ)/3) := by
    unfold k
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have hp : c 3 * P.phase k = j := by
    unfold Body.phase
    unfold x at hk₃
    rw [hk₃, ← mul_assoc, mul_div_cancel₀ _ (mul_pos hc hv).ne']
  have hlarge : C ≤ P.phase k := by
    apply le_of_mul_le_mul_left _ hc
    rw [hp]
    exact hJ.le.trans (Nat.cast_le.mpr hj)
  have hn := H P k hk (.inl hlarge)
  rw [hp] at hn
  have hlow := P.phase_pos hk
  have hr := P.radius_pos
  have hlt : P.N k < j := hn.trans_lt (sub_lt_self _ (by positivity))
  change x ^ ((2 : ℝ)/3) < _
  rw [← hk₂]
  apply eig_gt_of_count_lt P.nonempty (sq_nonneg _) (hw.finite_sublevel (by decide) P _)
  unfold Body.N at hlt
  exact_mod_cast hlt

end Stacks.Polytope
end
