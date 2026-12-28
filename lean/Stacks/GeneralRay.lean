-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.ModelRays

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Metric
open scoped RealInnerProductSpace ContDiff
namespace Stacks.Billiard
variable {d : ℕ} {D : Set (Euc d)} {x v w : Euc d} {t : ℝ}

/-- A conormal specified by a regular defining function. Either sign
is allowed by taking the equation to be negative in the interior. -/
def Conormal (D : Set (Euc d)) (x n : Euc d) :=
  ∃ f : Euc d → ℝ, f x = 0 ∧ HasFDerivAt f (innerSL ℝ n) x ∧
    n ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ D ↔ f y < 0

/-- Properties of generalized bicharacteristics in physical time.
At a gliding point only the normal component of velocity can accelerate.
At a transverse hit the two traces have the same tangential component. -/
structure Track (D : Set (Euc d)) (X V : ℝ → Euc d) : Prop where
  continuous : Continuous X
  straight : ∀ t, X t ∈ D → ∀ᶠ s in 𝓝 t,
    X s = X t + (s-t) • V t ∧ V s = V t
  reflect : ∀ t v n, Conormal D (X t) n → ⟪n,v⟫ ≠ 0 →
    (∀ᶠ s in 𝓝[<] t, X s = X t + (s-t) • v ∧ V s = v) →
    ∀ᶠ s in 𝓝[>] t, X s = X t + (s-t) • reflected n v ∧ V s = reflected n v
  motion : ∀ t, (∃ u, HasDerivAt X (V t) t ∧ HasDerivAt V u t ∧
      (u = 0 ∨ ∃ n : Euc d, Conormal D (X t) n ∧ ∃ k : ℝ, u = k • n)) ∨
    ∃ n : Euc d, Conormal D (X t) n ∧ ∀ᶠ s in 𝓝 t, ∃ k : ℝ,
      V s = V t + k • n ∧ X s = X t + (s-t) • V s

def Linked (D : Set (Euc d)) (x y v : Euc d) (t : ℝ) :=
  ∃ X V : ℝ → Euc d, Track D X V ∧ X 0 = x ∧ V 0 = v ∧ X t = y ∧ V t = v

theorem Conormal.orthogonal {n : Euc d} (hn : Conormal D x n)
    (hw : ∀ y, y ∉ D → ∀ s : ℝ, y + s • w ∉ D) : ⟪n,w⟫ = 0 := by
  obtain ⟨f,hf,hd,_,he⟩ := hn
  have hx : x ∉ D := fun h => (lt_irrefl 0) (hf ▸ (he.self_of_nhds.mp h))
  have ht : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have hm : IsLocalMin (fun s : ℝ => f (x + s • w)) 0 := by
    filter_upwards [ht.continuousAt.tendsto.eventually (by simpa using he :
      ∀ᶠ y in 𝓝 (x + (0:ℝ) • w), y ∈ D ↔ f y < 0)] with s hs
    simp only [zero_smul,add_zero,hf]
    exact le_of_not_gt fun h => hw x hx s (hs.mpr h)
  have hd' : HasFDerivAt f (innerSL ℝ n) ((fun s : ℝ => x + s • w) 0) := by
    simpa using hd
  have hz := hd'.comp_hasDerivAt 0 ht
  exact hm.hasDerivAt_eq_zero hz

variable {X V : ℝ → Euc d}

theorem Track.axial_deriv (h : Track D X V)
    (t : ℝ) (hw : ∀ n, Conormal D (X t) n → ⟪n,w⟫ = 0) :
    HasDerivAt (fun s => ⟪V s,w⟫) 0 t ∧ HasDerivAt (fun s => ⟪X s,w⟫) ⟪V t,w⟫ t := by
  rcases h.motion t with ⟨u,hx,hv,hu⟩|⟨n,hn,he⟩
  · have hz : ⟪u,w⟫ = 0 := by
      rcases hu with rfl|⟨n,hn,k,rfl⟩
      · exact inner_zero_left _
      rw [real_inner_smul_left,hw n hn,mul_zero]
    exact ⟨by simpa [hz] using hv.inner ℝ (hasDerivAt_const t w),
      by simpa using hx.inner ℝ (hasDerivAt_const t w)⟩
  have hp : ∀ᶠ s in 𝓝 t, ⟪V s,w⟫ = ⟪V t,w⟫ ∧
      ⟪X s,w⟫ = ⟪X t,w⟫ + (s-t) * ⟪V t,w⟫ := by
    filter_upwards [he] with s hs
    obtain ⟨k,hv,hx⟩ := hs
    simp [hx,hv,inner_add_left,real_inner_smul_left,hw n hn]
  have hd : HasDerivAt (fun s : ℝ => ⟪X t,w⟫ + (s-t)*⟪V t,w⟫) ⟪V t,w⟫ t := by
    simpa using (((hasDerivAt_id' t).sub_const t).mul_const ⟪V t,w⟫).const_add ⟪X t,w⟫
  exact ⟨(hasDerivAt_const t _).congr_of_eventuallyEq (hp.mono fun _ => And.left),
    hd.congr_of_eventuallyEq (hp.mono fun _ => And.right)⟩

theorem Linked.axial {y : Euc d} (h : Linked D x y v t)
    (hw : ∀ z, z ∉ D → ∀ s : ℝ, z + s • w ∉ D) :
    ⟪y,w⟫ = ⟪x,w⟫ + t * ⟪v,w⟫ := by
  obtain ⟨X,V,h,hx,hv,hy,_⟩ := h
  have ha s := h.axial_deriv (w := w) s (fun _ hn => hn.orthogonal hw)
  have he (s) : ⟪V s,w⟫ = ⟪v,w⟫ := by
    rw [← hv]
    exact is_const_of_deriv_eq_zero (fun s => (ha s).1.differentiableAt)
      (fun s => (ha s).1.deriv) s 0
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => ⟪X u,w⟫ - u*⟪v,w⟫) 0 s := by
    simpa only [he,one_mul,sub_self] using (ha s).2.fun_sub ((hasDerivAt_id' s).mul_const ⟪v,w⟫)
  have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [hy,hx,sub_eq_iff_eq_add] using hh

end Stacks.Billiard
