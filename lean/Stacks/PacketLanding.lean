-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.PacketMixed

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Stacks.FreeWave Stacks.Polytope Metric
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Packets
variable {d M : ℕ} {D : Set (Euc d)} {v : Euc d → ℝ} {δ : ℝ}

variable {P : Body d M} {c w : Euc d} {t : ℝ} {F G : Place d} {i : Fin P.n}

theorem Branch.distance (hc : F.c ∈ P.region) (hg : G.c ∈ P.region) (hw : ‖w‖ = 1)
    (hb : Branch P i (F.drift w t) G) : dist G.c F.c ≤ |t| := by
  have he : dist (F.drift w t).c F.c = |t| := by
    simp [Place.drift,dist_eq_norm,norm_smul,hw]
  rcases hb with rfl|rfl
  · exact he.le
  have hd := P.nearer i (subset_closure hg) (subset_closure hc)
  change dist _ _ ≤ dist (P.image i (P.image i (F.drift w t).c)) _ at hd
  rwa [P.involution,he] at hd

/-- Extra clearance allows for the last step even if its endpoint lies on a face. -/
structure Landing (P : Body d M) (δ : ℝ) (c w : Euc d) (t : ℝ) (N : ℕ)
    (A : ℤ → Place d) : Prop extends Grid P δ c w t (N+1) A where
  clear : ∀ k : ℤ, k.natAbs = N+1 → 2*δ + |t| < dist (A k).c c

variable {N : ℕ} {A : ℤ → Place d}

theorem Landing.short (H : Landing P δ c w t N A) (hδ : 0 ≤ δ) (hw : ‖w‖ = 1)
    {k l : ℤ} (hk : k.natAbs ≤ N) (hl : l = k+1 ∨ l = k-1) :
    dist (A l).c (A k).c ≤ |t| := by
  obtain ⟨i,_,_,_,_,_,hp,hn⟩ := H.pass k (by omega)
  have hm (m : ℤ) (hm : m.natAbs ≤ N+1) : (A m).c ∈ P.region :=
    H.fits m hm (mem_closedBall_self hδ)
  rcases hl with rfl|rfl
  · exact hp.distance (hm k (by omega)) (hm _ (by omega)) hw
  simpa only [abs_neg] using hn.distance (hm k (by omega)) (hm _ (by omega)) hw

theorem Landing.separated (H : Landing P δ c w t N A) (hδ : 0 ≤ δ) (hw : ‖w‖ = 1)
    {k l : ℤ} (hk : k.natAbs = N+1) (hl : l.natAbs = 1) :
    2*δ < dist (A k).c (A l).c := by
  have h := H.short hδ hw (k := 0) (l := l) (by simp) (by omega)
  rw [H.origin] at h
  change dist (A l).c c ≤ |t| at h
  linarith [H.clear k hk,dist_triangle (A k).c (A l).c c]

theorem Landing.previous (H : Landing P δ c w t N A) (hδ : 0 ≤ δ) (hw : ‖w‖ = 1)
    {k : ℤ} (hk : k.natAbs = N) : 2*δ < dist (A k).c (A 0).c := by
  obtain ⟨l,hl,he⟩ : ∃ l : ℤ, l.natAbs = N+1 ∧ (l = k+1 ∨ l = k-1) := by
    by_cases h : 0 ≤ k
    · exact ⟨k+1,by omega,Or.inl rfl⟩
    exact ⟨k-1,by omega,Or.inr rfl⟩
  rw [H.origin]
  change 2*δ < dist (A k).c c
  linarith [H.short hδ hw hk.le he,H.clear l hl,dist_triangle (A l).c (A k).c c]

end Stacks.Packets
