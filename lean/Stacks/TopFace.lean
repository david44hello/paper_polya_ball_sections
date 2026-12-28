-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.StretchFaces
public import Drum.Analysis

@[expose] public noncomputable section

open Drum MeasureTheory Filter Set Topology Stacks.Stretch

namespace Stacks.TopFace

/-! Theorem A1.4. We use a real height coordinate
and take the supporting face in the closure of the open body. -/

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set (X × ℝ)} {b : ℝ}

/-- At a point in the closure, any direction with positive differential
of the defining function gives a step into the open body. -/
private theorem inward_step {z : X × ℝ} {f : X × ℝ → ℝ} {L : (X × ℝ) →L[ℝ] ℝ}
    (hz : z ∈ closure D) (hf : ∀ u, u ∈ D ↔ 0 < f u) (hL : HasFDerivAt f L z)
    {w : X × ℝ} (hw : 0 < L w) : ∃ t : ℝ, 0 < t ∧ z + t • w ∈ D := by
  have hzero : 0 ≤ f z := by
    have hsub : f '' D ⊆ Ici 0 := by
      rintro _ ⟨u, hu, rfl⟩
      exact ((hf u).mp hu).le
    exact closure_minimal hsub isClosed_Ici (mem_closure_image hL.continuousAt hz)
  have hpos := (hL.hasLineDerivAt w).tendsto_slope_zero_right.eventually_const_lt hw
  obtain ⟨t, ht, hdiff⟩ := (eventually_mem_nhdsWithin.and hpos).exists
  have ht' : 0 < t := ht
  refine ⟨t, ht', (hf _).mpr (hzero.trans_lt ?_)⟩
  exact sub_pos.mp ((smul_pos_iff_of_pos_left (inv_pos.mpr ht')).mp hdiff)

/-- At the top, the differential is nonpositive in every horizontal direction.
Removing the horizontal component from an inward vector leaves an inward vector. -/
private theorem vertical_step {x : X} {f : X × ℝ → ℝ} {L : (X × ℝ) →L[ℝ] ℝ}
    (hx : (x, b) ∈ closure D) (htop : ∀ z ∈ D, z.2 < b)
    (hf : ∀ u, u ∈ D ↔ 0 < f u) (hL : HasFDerivAt f L (x, b)) (hne : L ≠ 0) :
    ∃ a < b, (x, a) ∈ D := by
  obtain ⟨w, hw⟩ : ∃ w, 0 < L w := by
    by_contra! h
    apply hne
    apply ContinuousLinearMap.ext
    intro w
    exact le_antisymm (h w) (by simpa using h (-w))
  have hhor : L (w.1, 0) ≤ 0 := by
    by_contra! h
    obtain ⟨t, _, ht⟩ := inward_step hx hf hL h
    simpa using htop _ ht
  have hver : 0 < L (0, w.2) := by
    have he : (0, w.2) = w - (w.1, (0 : ℝ)) := by ext <;> simp
    rw [he, map_sub]
    exact sub_pos.mpr (hhor.trans_lt hw)
  obtain ⟨t, _, ht⟩ := inward_step hx hf hL hver
  have hm : (x, b + t • w.2) ∈ D := by simpa using ht
  exact ⟨_, htop _ hm, hm⟩

/-- Each lower interior point works for a relative neighborhood in the
face. Convexity fills the vertical intervals and compactness makes the
lower bound on heights uniform. -/
private theorem high_sections (ho : IsOpen D) (hc : Convex ℝ D)
    {K : Set X} (hk : IsCompact K) (hface : ∀ x ∈ K, (x, b) ∈ closure D)
    (hstep : ∀ x ∈ K, ∃ a < b, (x, a) ∈ D) :
    ∀ᶠ t in 𝓝[<] b, ∀ x ∈ K, (x, t) ∈ D := by
  refine hk.induction_on (p := fun S => ∀ᶠ t in 𝓝[<] b, ∀ x ∈ S, (x, t) ∈ D)
    (by simp) ?_ ?_ ?_
  · intro S T hST hT
    exact hT.mono fun _ ht x hx => ht x (hST hx)
  · intro S T hS hT
    filter_upwards [hS, hT] with t hs ht x hx
    exact hx.elim (hs x) (ht x)
  · intro x hx
    obtain ⟨a, hab, ha⟩ := hstep x hx
    have hu : IsOpen {u : X | (u, a) ∈ D} :=
      ho.preimage (continuous_id.prodMk continuous_const)
    refine ⟨K ∩ {u : X | (u, a) ∈ D},
      inter_mem_nhdsWithin _ (hu.mem_nhds ha), ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht u hu
    obtain ⟨r, s, hr, hs, hrs, rfl⟩ := Ioo_subset_openSegment ht
    have hi : (u, a) ∈ interior D := ho.interior_eq.symm ▸ hu.2
    have hm := interior_subset (hc.combo_interior_closure_mem_interior hi
      (hface u hu.1) hr hs.le hrs)
    change (r • u + s • u, r • a + s • b) ∈ D at hm
    rwa [← add_smul, hrs, one_smul] at hm

/-- Pull the derivative back through the chart. Surjectivity ensures
that the resulting linear functional is still nonzero. -/
private theorem step_in_chart {d : ℕ} {V : Stacks.Stretch.Domain d} (hv : Smooth V)
    (T : (X × ℝ) ≃L[ℝ] Euc d) (htop : ∀ z ∈ T ⁻¹' V, z.2 < b)
    (x : X) (hx : (x, b) ∈ closure (T ⁻¹' V)) :
    ∃ a < b, (x, a) ∈ T ⁻¹' V := by
  obtain ⟨_, _, f, hf, hV, hreg⟩ := hv
  have hfront : T (x, b) ∈ frontier V :=
    ⟨T.continuous.closure_preimage_subset V hx,
      fun hi => lt_irrefl b (htop (x, b) (show T (x, b) ∈ V from interior_subset hi))⟩
  have hd := (hf.differentiable (by simp) (T (x, b))).hasFDerivAt.comp (x, b) T.hasFDerivAt
  refine vertical_step hx htop ?_ hd ?_
  · intro u
    rw [hV]
    rfl
  · intro he
    apply hreg _ hfront
    apply ContinuousLinearMap.ext
    intro u
    simpa using DFunLike.congr_fun he (T.symm u)

end

section

variable {X : Type*} [TopologicalSpace X] {D : Set (X × ℝ)} {b : ℝ}

/-- A compact set cannot have points outside the open cylinder at
heights accumulating at its supporting face. -/
private theorem outer_sections (hcompact : IsCompact (closure D))
    {S : Set X} (hs : IsOpen S) (hsub : ∀ x, (x, b) ∈ closure D → x ∈ S) :
    ∀ᶠ t in 𝓝 b, ∀ x, (x, t) ∈ D → x ∈ S := by
  let A := closure D ∩ Prod.fst ⁻¹' Sᶜ
  have ha : IsCompact A := hcompact.inter_right (hs.isClosed_compl.preimage continuous_fst)
  have hb : b ∉ Prod.snd '' A := by
    rintro ⟨⟨x, t⟩, ⟨hx, hn⟩, ht⟩
    change t = b at ht
    subst t
    exact hn (hsub x hx)
  filter_upwards [(ha.image continuous_snd).isClosed.isOpen_compl.mem_nhds hb]
    with t ht x hx
  by_contra hn
  exact ht ⟨(x, t), ⟨subset_closure hx, hn⟩, rfl⟩

private theorem strict_height (ho : IsOpen D) (hmax : ∀ z ∈ closure D, z.2 ≤ b) :
    ∀ z ∈ D, z.2 < b := by
  intro z hz
  have hu : Prod.snd '' D ∈ 𝓝 z.2 := (isOpenMap_snd D ho).mem_nhds (mem_image_of_mem _ hz)
  obtain ⟨_, ht, w, hw, rfl⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin (Ioi z.2) hu)
  exact lt_of_lt_of_le ht (hmax w (subset_closure hw))

end

/-- From any conull set of heights we can sample sections that contain the
whole compact supporting face and eventually lie in each of its open neighborhoods. -/
theorem sections {d : ℕ} (V : Stacks.Stretch.Domain d) (F : Frame d)
    (hv : Smooth V) (hc : Convex ℝ V) (hp : F.p = 1)
    (G : Set (Euc F.p)) (hg : ∀ᵐ y, y ∈ G) :
    ∃ (y : ℕ → Euc F.p) (K : Set (Euc F.m)),
      IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧ (∀ j, y j ∈ G) ∧
      (∀ j, K ⊆ F.fiber V (y j)) ∧
      (∀ S : Set (Euc F.m), IsOpen S → K ⊆ S → ∀ᶠ j in atTop, F.fiber V (y j) ⊆ S) := by
  let e : ℝ ≃L[ℝ] Euc F.p := ContinuousLinearEquiv.ofFinrankEq
    (by rw [Module.finrank_self, finrank_euclideanSpace_fin, hp])
  let T := ((ContinuousLinearEquiv.refl ℝ (Euc F.m)).prodCongr e).trans F.chart
  let D := T ⁻¹' V
  have ho : IsOpen D := hv.1.1.preimage T.continuous
  have hcD : Convex ℝ D := hc.linear_preimage T.toLinearEquiv.toLinearMap
  have hkD : IsCompact (closure D) := by
    change IsCompact (closure (T.toHomeomorph ⁻¹' V))
    rw [← T.toHomeomorph.preimage_closure]
    exact T.toHomeomorph.isCompact_preimage.mpr hv.1.2.1.isCompact_closure
  have hn : (closure D).Nonempty := by
    obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hv.1.2.2.ne'
    exact ⟨T.symm z, subset_closure (by simpa [D])⟩
  obtain ⟨⟨x₀, b⟩, hx₀, hmax⟩ := hkD.exists_isMaxOn hn continuous_snd.continuousOn
  let K := {x | (x, b) ∈ closure D}
  have hk : IsCompact K := by
    apply (hkD.image continuous_fst).of_isClosed_subset
    · exact isClosed_closure.preimage (continuous_id.prodMk continuous_const)
    · exact fun x hx => ⟨(x, b), hx, rfl⟩
  have hconv : Convex ℝ K := by
    intro x hx y hy r s hr hs hrs
    have hm := hcD.closure (show (x, b) ∈ closure D from hx)
      (show (y, b) ∈ closure D from hy) hr hs hrs
    change (r • x + s • y, r • b + s • b) ∈ closure D at hm
    rw [← add_smul, hrs, one_smul] at hm
    exact hm
  have htop : ∀ z ∈ D, z.2 < b := strict_height ho (isMaxOn_iff.mp hmax)
  have hhigh : ∀ᶠ t in 𝓝[<] b, ∀ x ∈ K, (x, t) ∈ D :=
    high_sections ho hcD hk (fun _ h => h) (step_in_chart hv T htop)
  obtain ⟨a, ha, ha'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hhigh
  have hdense : Dense (e ⁻¹' G) := (show Dense G from Measure.dense_of_ae hg).preimage e.isOpenMap
  obtain ⟨t, _, ht, hlim⟩ := hdense.exists_seq_strictMono_tendsto_of_lt (show a < b from ha)
  refine ⟨fun j => e (t j), K, hk, hconv, ⟨x₀, hx₀⟩, fun j => (ht j).2,
    fun j x hx => ha' (ht j).1 x hx, ?_⟩
  intro S hs hsub
  exact hlim.eventually (outer_sections hkD hs (b := b) (fun _ hx => hsub hx)) |>.mono
    fun _ hj _ hx => hj _ hx

end Stacks.TopFace
