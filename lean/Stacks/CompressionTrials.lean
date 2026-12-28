-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Proofs.Axial
public import Stacks.Ball
public import Stacks.Ellipsoid
public import Stacks.CompressionSampling
public import Stacks.CompressionGrid

@[expose] public noncomputable section
open Drum Drum.Axial Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Stacks.Compression

variable {n d m : ℕ}

variable {U : Set (Euc d)} {S B : Set (Plane d)} {k : ℕ}

theorem mesh_price (est : Ball.Estimate (d-1)) {V : TrialSpace d}
    [FiniteDimensional ℝ V] {R : Direction d} (M : Mesh R U V)
    (ho : IsOpen U) (t : Fin M.n → ℝ)
    (ht : ∀ i : Fin M.n, t i ∈ Ioc (tick M.a M.h i) (tick M.a M.h (i.val+1)))
    (hs : ∀ i, Ellipsoid.EmptyOrBall (sectionAt R U (t i)))
    (p : Fin M.n → ℝ)
    (hp : ∀ i, Price d (sectionAt R U (t i)) (3 * Module.finrank ℝ V) (p i)) :
    π * Module.finrank ℝ V ≤ ∑ i, M.h * p i := by
  obtain ⟨L,hL⟩ := test_lift (d-1)
  let S := fun i => sectionAt R U (t i)
  have hS (i) : IsOpen (S i) := open_section R ho _
  let y := fun i : Fin (M.n+1) => (slice R (tick M.a M.h i)).comp V.subtype
  let x := fun i => L.comp (y i)
  have hx (i : Fin M.n) (v : V) :
      y i.castSucc v ∈ testFunctions (S i) ∧ y i.succ v ∈ testFunctions (S i) :=
    M.margin i _ (ht i) v
  have hm (i) {g} (hg : g ∈ testFunctions (S i)) : Fits (hS i) (L g) := by
    rw [hL g (compact_of_mem hg)]
    exact mask_on_test (hS i) hg _
  apply grid_bound M.pos S hS p hp x
  · apply LinearMap.ext
    intro v
    change L (slice R (tick M.a M.h 0) v) = 0
    rw [M.first,map_zero]
  · apply LinearMap.ext
    intro v
    change L (slice R (tick M.a M.h M.n) v) = 0
    rw [M.last,map_zero]
  · exact fun i v => ⟨hm _ (hx i v).1,hm _ (hx i v).2⟩
  · intro v hv
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) (M.strict v hv)
    obtain ⟨ha,hb⟩ := hx i v
    have hc := compact_of_mem ((testFunctions _).sub_mem hb ha)
    have hmid : mean (y i.castSucc v) (y i.succ v) ∈ testFunctions (S i) :=
      (testFunctions _).smul_mem _ ((testFunctions _).add_mem ha hb)
    have he : mid (x i.castSucc v) (x i.succ v) =
        inj _ (compact_of_mem hmid) := by
      rw [← hL]
      simp [x,mean,mid]
    have he' : ‖x i.succ v - x i.castSucc v‖^2 = mass (y i.succ v - y i.castSucc v) := by
      change ‖L _ - L _‖^2 = _
      rw [← map_sub,hL _ hc]
      exact inj_mass hc
    rw [he,he']
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (section_bound est (hS i) (hs i) hmid _) M.pos.le) _

theorem trial (hd : 2 ≤ d) (est : Ball.Estimate (d-1)) (R : Direction d)
    (hu : IsFiniteVolOpen U) (hs : ∀ᵐ t, Ellipsoid.EmptyOrBall (sectionAt R U t))
    {I : Set ℝ} (hi : MeasurableSet I) (hf : volume I < ⊤)
    (hin : ∀ t ∈ I, B ⊆ sectionAt R U t)
    {V : TrialSpace d} (hV : V ≤ testFunctions U) (hk : 0 < Module.finrank ℝ V)
    (hne : Strict V) {δ : ℝ} (hδ : Reserved B (3 * Module.finrank ℝ V) δ) :
    π * Module.finrank ℝ V ≤ π * weylConst 0 d * vol U - (volume I).toReal * δ := by
  have hfd := Module.finite_of_finrank_pos hk
  obtain ⟨K,hK,hKU,hVK⟩ := compact_trials hV hk
  obtain ⟨r,hr⟩ := hK.isBounded.subset_ball (0 : Euc d)
  let D := U ∩ Metric.ball 0 r
  have hD : IsOpen D := hu.1.inter Metric.isOpen_ball
  have hV' : V ≤ testFunctions D := fun v hv =>
    ⟨(hV hv).1,(hV hv).2.1,(hVK hv).2.2.trans (subset_inter hKU hr)⟩
  obtain ⟨M⟩ := mesh hd R D hD (Metric.isBounded_ball.subset inter_subset_right) V hk hV' hne
  have hDU (t) : sectionAt R D t ⊆ sectionAt R U t := fun _ hx => hx.1
  let M' : Mesh R U V := {
    n := M.n
    a := M.a
    h := M.h
    pos := M.pos
    first := M.first
    last := M.last
    strict := M.strict
    margin := by
      intro i t ht v
      obtain ⟨ha,hb⟩ := M.margin i t ht v
      exact ⟨⟨ha.1,ha.2.1,ha.2.2.trans (hDU t)⟩,⟨hb.1,hb.2.1,hb.2.2.trans (hDU t)⟩⟩
  }
  obtain ⟨hp,he⟩ := price_int R hu.1 hu.2.2 hi hf δ
  have hprice := price_bound hd R hin hδ
  obtain ⟨t,ht,hb,hc⟩ := sample_good hp hs
    (fun s h => (hprice s h).nonneg (open_section R hu.1 s)) M'.a M'.pos M'.n
  rw [he] at hc
  exact le_trans (mesh_price est M' hu.1 t ht hb (fun i => price R U I δ (t i))
    (fun i => hprice _ (hb i))) hc

theorem strict_trial (hd : 2 ≤ d) (est : Ball.Estimate (d-1)) (R : Direction d)
    (hu : IsFiniteVolOpen U) (hs : ∀ᵐ t, Ellipsoid.EmptyOrBall (sectionAt R U t))
    {I : Set ℝ} (hi : MeasurableSet I) (hf : volume I < ⊤)
    (hin : ∀ t ∈ I, B ⊆ sectionAt R U t)
    (hk : dirichletEig0 U k < 1) {δ : ℝ} (hδ : Reserved B (3 * (k+1)) δ) :
    π * ((k+1 : ℕ) : ℝ) ≤ π * weylConst 0 d * vol U - (volume I).toReal * δ := by
  obtain ⟨b,⟨V,hV,hf',hb⟩,hm⟩ := exists_lt_of_csInf_lt (competitors hd hu k) hk
  rw [← hf'] at hδ ⊢
  refine trial hd est R hu hs hi hf hin hV (by omega) ?_ hδ
  intro u hu' hn
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have hsup : HasCompactSupport (fun x => (u x) ^ 2) :=
    (hV hu').2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hp : 0 < mass u :=
    ((hV hu').1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hsup (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)
  exact (hb u hu').trans_lt (mul_lt_of_lt_one_left hp hm)

end Stacks.Compression
