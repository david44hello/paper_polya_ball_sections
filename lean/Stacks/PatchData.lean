-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PatchStretch
public import Stacks.PatchLayer
public import Stacks.PatchInterior

@[expose] public noncomputable section

open Drum Set Metric

namespace Stacks.Stretch
variable {d : ℕ} {U : Domain d} {L G C σ : ℝ} {x : Test d}

/-- Quantitative data on the unstretched domains. The same three constants
will be used for all members of a sufficiently small neighborhood. -/
structure Geometry (U : Domain d) (L G C : ℝ) where
  f : Euc d → ℝ
  B : Set (Euc d)
  collar : Collar U f B L
  buffer : ∀ a ∈ closure U, Metric.ball a 1 ⊆ B
  height : ∀ a ∈ closure U, f a + ‖fderiv ℝ f a‖^2 ≤ G^2
  layer : ∀ t : ℝ, 0 < t → vol (strip U f t) ≤ C * vol U * t

structure Size (L G C σ : ℝ) : Prop where
  smooth : 0 ≤ L
  bound : 0 < G
  strip : 0 < C
  pos : 0 < σ
  small : 20 * σ * (1 + L) ≤ 1
  room : σ * G ≤ 1

theorem choose_size (hl : 0 ≤ L) (hg : 0 < G) (hc : 0 < C) :
    ∃ σ, Size L G C σ := by
  let σ := min (1 / (20 * (1+L))) (1/G)
  refine ⟨σ,hl,hg,hc,by unfold σ; positivity,?_,?_⟩
  · have h := (le_div_iff₀ (by positivity : 0 < 20 * (1+L))).mp
      (show σ ≤ 1 / (20 * (1+L)) from min_le_left _ _)
    linarith
  · exact (le_div_iff₀ hg).mp (min_le_right _ _)

structure Grid (x : Test d) (L G C σ : ℝ) where
  data : Geometry x.U L G C
  size : Size L G C σ
  frame : PatchGrid x
  radii : frame.g = x.field data.f
  factor : frame.σ = σ

theorem grid_exists (x : Test d) (hu : Smooth x.U) (data : Geometry x.U L G C)
    (size : Size L G C σ) : Nonempty (Grid x L G C σ) := by
  obtain ⟨F,hg,hσ,_⟩ := x.partition_exists hu data.collar size.pos size.small
  exact ⟨⟨data,size,F,hg,hσ⟩⟩

namespace Grid
variable (Q : Grid x L G C σ)

theorem slow : Patch.Slow (closure x.D) (fun z => Q.frame.σ * (x.short * Q.frame.g z)) := by
  rw [Q.radii,Q.factor]
  exact x.field_slow Q.data.collar Q.size.pos Q.size.small

theorem pulled {a : Euc d} (ha : a ∈ closure x.D) : x.A.symm a ∈ closure x.U := by
  have he : x.A '' closure x.U = closure x.D := x.A.toHomeomorph.image_closure _
  rwa [← he,x.A.image_eq_preimage_symm] at ha

theorem radius_eq (i : Fin Q.frame.net.n) :
    Q.frame.radius i = gauge (x.pull Q.data.f) (Q.frame.net.c i) := by
  unfold PatchGrid.radius
  rw [congrFun Q.radii (Q.frame.net.c i), x.field_eq]

theorem radius_bound (i : Fin Q.frame.net.n) : Q.frame.radius i ≤ x.short * G := by
  let a := Q.frame.net.c i
  let f := Q.data.f
  have hm := Q.frame.net.mem i
  have hp := x.short_pos
  have hg := Q.size.bound
  have hd := Q.data.collar.defines
  have hb : ‖fderiv ℝ (x.pull f) a‖ ≤ x.short * ‖fderiv ℝ f (x.A.symm a)‖ := by
    rw [x.d_pull hd.1, norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left x.inverse_bound (norm_nonneg _))) (sq_nonneg x.short)).trans_eq ?_
    field_simp
    rfl
  rw [Q.radius_eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [gauge_sq (x.pull_defines hd) hm,mul_pow]
  change x.short^2 * f (x.A.symm a) + _ ≤ _
  refine (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hb 2)).trans ?_
  rw [mul_pow,← mul_add]
  exact mul_le_mul_of_nonneg_left (Q.data.height _ (pulled hm)) (sq_nonneg _)

theorem scale_bound (i : Fin Q.frame.net.n) : Q.frame.partition.scale i ≤ G :=
  le_of_mul_le_mul_left (Q.radius_bound i) x.short_pos

def inner (i : Fin Q.frame.net.n) :=
  Collar.inward (x.pull Q.data.f) σ (Q.frame.net.c i)

theorem inner_subset (i : Fin Q.frame.net.n) :
    Metric.ball (Q.inner i) (σ / 8 * Q.frame.radius i) ⊆
      Metric.ball (Q.frame.net.c i) (Q.frame.σ * Q.frame.radius i) ∩
      strip x.D (x.pull Q.data.f) (2 * Q.frame.radius i ^ 2) := by
  have hB : Metric.ball (Q.frame.net.c i) (σ * Q.frame.radius i) ⊆ x.A.symm ⁻¹' Q.data.B := by
    intro z hz
    apply Q.data.buffer _ (pulled (Q.frame.net.mem i))
    rw [Metric.mem_ball]
    refine (x.inverse_dist _ _).trans_lt ?_
    rw [inv_mul_lt_iff₀ x.short_pos,mul_one]
    refine (Metric.mem_ball.mp hz).trans_le ?_
    calc
      _ ≤ σ * (x.short * G) := mul_le_mul_of_nonneg_left (Q.radius_bound i) Q.size.pos.le
      _ = x.short * (σ * G) := by ring
      _ ≤ x.short := mul_le_of_le_one_right x.short_pos.le Q.size.room
  rw [Q.radius_eq] at hB
  rw [congrArg (· * Q.frame.radius i) Q.factor, Q.radius_eq]
  exact (x.pull_collar Q.data.collar).interior Q.size.pos Q.size.small (Q.frame.net.mem i) hB

def union (s : Finset (Fin Q.frame.net.n)) :=
  ⋃ i ∈ s, Metric.ball (Q.inner i) (σ/8 * Q.frame.radius i)

theorem subset (s : Finset (Fin Q.frame.net.n)) : Q.union s ⊆ x.D :=
  iUnion₂_subset fun i _ _ hz => (Q.inner_subset i hz).2.1

theorem strip_subset (s : Finset (Fin Q.frame.net.n)) {t : ℝ}
    (h : ∀ i ∈ s, Q.frame.partition.scale i ≤ t) :
    Q.union s ⊆ x.A '' strip x.U Q.data.f (2*t^2) := by
  rw [x.A.image_eq_preimage_symm]
  refine iUnion₂_subset fun i hi z hz => ?_
  have ha := (Q.inner_subset i hz).2
  have he := ha.1
  rw [Test.D,x.A.image_eq_preimage_symm] at he
  refine ⟨he,le_of_mul_le_mul_left ?_ (sq_pos_of_pos x.short_pos)⟩
  refine ha.2.trans ?_
  have hb : Q.frame.radius i ≤ x.short * t :=
    mul_le_mul_of_nonneg_left (h i hi) x.short_pos.le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Q.frame.radius_pos i).le hb 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Grid
end Stacks.Stretch
