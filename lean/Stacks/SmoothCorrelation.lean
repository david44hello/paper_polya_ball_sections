-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stacks.SmoothEcho

@[expose] public noncomputable section
open Set MeasureTheory Filter Topology

open Drum Real Stacks.FreeWave Stacks.Edges Stacks.Patch.Spectrum
open scoped RealInnerProductSpace FourierTransform
namespace Stacks.Packets
variable {d : ℕ} {D : Set (Euc d)} {k : ℝ} (S : Patch.Spectrum D k)
    {v : Euc d → ℝ} {f : ℝ → ℝ} {a : ℝ}
open Band
variable {w : Euc d} {q s : ℝ}
open Stacks.Polytope Metric
variable {ω : Direction d} {g : ℝ → ℝ} {b : ℝ}

variable {U : ℕ → Set (Euc d)} {Q : ℕ → ℝ}
    (T : ∀ j, Patch.Spectrum (U j) (Q j)) {c : Euc d} {δ A : ℝ}

variable {V : ℕ → Euc d → ℝ} {r : ℕ → ℝ}

theorem scatter_integral (hv : v ∈ testFunctions univ) (hf : Profile f a)
    (hs : tsupport v ⊆ closedBall c δ) (hw : ‖w‖ = 1)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (ha : 2*δ < A)
    (hd : ∀ᶠ j in atTop, closedBall c (δ+Real.sqrt d*A) ⊆ U j)
    (he : ∀ᵐ t : ℝ, |t| ≤ a → A ≤ |2*π*t| →
      Tendsto (fun j => together (T j) v (R j • w) t) atTop (𝓝 0)) :
    Tendsto (fun j => response (T j) v (edges f (Q j)) (R j • w) -
      freeResponse v (edges f (Q j)) (R j • w)) atTop (𝓝 0) := by
  have hi j := scattering_int (T j) hv hf (R j • w) (Q j)
  simp_rw [← fun j => (hi j).2]
  rw [← integral_zero ℝ ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence _ (fun j => (hi j).1.1)
    ((int_majorant f a (∫ x, v x ^ 2)).const_mul 2)
    (fun j => .of_forall fun t => scattering_bound (T j) hv hf _ _ _) ?_
  filter_upwards [he] with t ht
  rcases le_or_gt |t| a with h|h
  · rcases lt_or_ge |2*π*t| A with hl|hl
    · exact tendsto_const_nhds.congr' (hd.mono fun j hj => (scattering_zero (T j) hv hs hj _ _ hl).symm)
    exact scatter_limit T hv hf hs hw hR (ha.trans_le hl) (ht h hl)
  exact tendsto_const_nhds.congr' (.of_forall fun j => by
    simp only [scattering,delta,(time_data (hf.test _) (hf.edge_rapid _)).2.2 t h,zero_mul,add_zero])

theorem scatter_subseq (hv : v ∈ testFunctions univ) (hf : Profile f a)
    (hs : tsupport v ⊆ closedBall c δ) (hw : ‖w‖ = 1)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (ha : 2*δ < A)
    (hd : ∀ᶠ j in atTop, closedBall c (δ+Real.sqrt d*A) ⊆ U j)
    (he : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ t : ℝ, |t| ≤ a → A ≤ |2*π*t| →
        Tendsto (fun j => together (T (φ (ψ j))) v (R (φ (ψ j)) • w) t) atTop (𝓝 0)) :
    Tendsto (fun j => response (T j) v (edges f (Q j)) (R j • w) -
      freeResponse v (edges f (Q j)) (R j • w)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨ψ,hψ,hh⟩ := he φ hφ
  have ht := (hφ.comp hψ).tendsto_atTop
  have he' := scatter_integral (fun j => T (φ (ψ j))) hv hf hs hw
    (hR.comp ht) ha (ht.eventually hd) hh
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp he' ε hε).exists
  exact hbad (ψ i) hi

theorem Escapes.limit (H : Escapes T c ω.val a) (hg : Guard f a g b)
    (hV : Focus r V) (hQ : Tendsto Q atTop atTop) (hA : 0 < A)
    (ha : 2*π*b < A) (hd : ∀ᶠ j in atTop, closedBall c (A+Real.sqrt d*A) ⊆ U j) :
    ∀ᶠ n in atTop, Tendsto (fun j => bundle (T j) (spot c (V n)) f (Q j) ω)
      atTop (𝓝 (∫ s, f s)) := by
  obtain ⟨ρ,hρ,h⟩ := H A hA
  filter_upwards [hV.small.eventually_lt_const hρ,hV.small.eventually_lt_const (half_pos hA)] with n hn hn'
  have hx := spot_support c (hV.support n)
  have hu := spot_test c (hV.test n)
  have hi : ∀ᶠ j in atTop, closedBall c (r n + Real.sqrt d*A) ⊆ U j :=
    hd.mono fun j hj => (closedBall_subset_closedBall (by linarith)).trans hj
  have he (s : ℝ) := h _ hu (hx.trans (closedBall_subset_closedBall hn.le)) _
    (center_limit hQ s)
  have hl := radial_dct hu hg.test hg.bound hQ ω
    (fun j => response (T j) (spot c (V n)) (edges f (Q j)))
    (fun j => response_meas _ hu _) (hi.mono fun j hj =>
      hg.dominates (T j) hu hx hj ha _) (fun s =>
        scatter_subseq T hu hg.test hx (unit ω) (center_limit hQ s) (by linarith) hi (he s))
  rw [hV.mass,one_mul] at hl
  exact hl

structure WindowRays (T : ∀ j, Patch.Spectrum (U j) (Q j)) (c : Euc d) (a : ℝ) : Prop where
  openBall : ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop,
    closedBall c (A+Real.sqrt d*A) ⊆ U j
  paths : ∀ᵐ ω : Direction d ∂(volume : Measure (Euc d)).toSphere, Escapes T c ω.val a

end Stacks.Packets
