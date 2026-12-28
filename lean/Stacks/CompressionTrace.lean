-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Proofs.Axial
public import Stacks.Ball
public import Stacks.Ellipsoid

@[expose] public noncomputable section
open Drum Drum.Axial Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Stacks.Compression

variable {n d m : ℕ}

/-! We use the trace only on a finite space of section values.
A unit vector orthogonal to that space accounts for some of the trace
on every section containing a common open set. -/

theorem half_bound (hd : 2 ≤ d) (R : Direction d) {S : Set (Plane d)}
    (ho : IsOpen S) (hb : Bornology.IsBounded S) :
    SquareBound ((sectionMask S ho.measurableSet).M.comp (half (d-1)).op)
      (π * weylConst 0 d * vol S) := by
  obtain ⟨hs,he⟩ := plane_cost ho hb
  rw [norm_constant hd R, mul_div_cancel_right₀ _ (by positivity)] at he
  rw [← he]
  intro k f hf
  let g := fun i => (sectionMask S ho.measurableSet).M ((half (d-1)).op (f i))
  have hnorm (u : RealSpace (d-1)) : ‖hat (d-1) u‖^2 = ‖u‖^2 :=
    (pow_eq _).symm.trans (hat_mass u)
  change ∑ i, ‖g i‖^2 ≤ _
  simp_rw [← hnorm]
  refine kernel_bound (hat (d-1)) hat_inner (SpectrumData.short_of_orth hf) hs
    (fun i => hat (d-1) (g i)) ?_
  intro i
  filter_upwards [mask_fourier ho hb ((half (d-1)).op (f i))] with q hq
  dsimp only [g]
  rw [hq]
  refine integral_congr_ae ?_
  filter_upwards [(half (d-1)).formula (f i)] with p hp
  rw [hp,planeK]
  change _ * ((low p : ℂ) * _) = _
  ring

def Fits {S : Set (Euc n)} (ho : IsOpen S) (v : RealSpace n) :=
  (sectionMask S ho.measurableSet).M v = v

theorem trace_le (hd : 2 ≤ d) (R : Direction d) {S : Set (Plane d)}
    (ho : IsOpen S) (hb : Bornology.IsBounded S)
    {f : Fin m → RealSpace (d-1)} (hf : Orthonormal ℝ f) (hs : ∀ i, Fits ho (f i)) :
    ∑ i, ‖(half (d-1)).op (f i)‖^2 ≤ π * weylConst 0 d * vol S := by
  apply transpose_sum hf (half_bound hd R ho hb)
  intro i z
  rw [(half (d-1)).symmetric, LinearMap.comp_apply,
    ← (sectionMask S ho.measurableSet).symm, hs i]

def Reserved (B : Set (Euc n)) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ m : ℕ, m ≤ k → ∀ f : Fin m → RealSpace n,
    ∃ u : RealSpace n, ‖u‖ = 1 ∧ (∀ j, ⟪f j,u⟫ = 0) ∧ δ ≤ ‖(half n).op u‖^2 ∧
      ∀ S : Set (Euc n), ∀ hs : IsOpen S, B ⊆ S → Fits hs u

def Price (d : ℕ) (S : Set (Plane d)) (k : ℕ) (p : ℝ) : Prop :=
  ∀ ho : IsOpen S, ∀ m : ℕ, m ≤ k → ∀ f : Fin m → RealSpace (d-1),
    Orthonormal ℝ f → (∀ j, Fits ho (f j)) → ∑ j, ‖(half (d-1)).op (f j)‖^2 ≤ p

theorem cheaper (hd : 2 ≤ d) (R : Direction d) {S B : Set (Plane d)}
    (hb : Bornology.IsBounded S) {k : ℕ} {δ : ℝ} (hδ : Reserved B k δ) (hi : B ⊆ S) :
    Price d S k (π * weylConst 0 d * vol S - δ) := by
  intro ho m hm f hf hs
  obtain ⟨u,hu,hfu,hd₁,hfit⟩ := hδ m hm f
  let g : Fin (m+1) → RealSpace (d-1) := Fin.cons u f
  have hg : Orthonormal ℝ g := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [g,hu]
    · simp only [g,Fin.cons_zero,Fin.cons_succ,real_inner_comm (f b) u,hfu,
        ite_eq_right (Ne.symm (Fin.succ_ne_zero b))]
    · simp [g,hfu]
    · simp [g,orthonormal_iff_ite.mp hf]
  have hsg : ∀ i, Fits ho (g i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [g] using hfit S ho hi
    · simpa [g] using hs j
  have h := trace_le hd R ho hb hg hsg
  rw [Fin.sum_univ_succ] at h
  simp only [g,Fin.cons_zero,Fin.cons_succ] at h
  linarith

end Stacks.Compression
