-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Analysis
public import Stacks.Core
public import Stacks.StationaryMultiplier

@[expose] public section

open MeasureTheory Set Filter Topology Drum
open scoped ENNReal ContDiff BigOperators InnerProductSpace

noncomputable section

namespace Stacks.Stationary

/-! ## 1. Faithful Hilbert-space variational model of radial `H¹₀(S) ⊂ L²(S) ⊂ L²(ℝ^m)` -/

/-- A faithful real Hilbert-space model of the radial ball multiplier variational problem:
* `V` models the real radial Dirichlet space `H¹₀(S)` equipped with the gradient inner product
  `⟪u, v⟫_V = ∫_S ∇u · ∇v` (so `‖v‖² = ‖∇v‖₂²`);
* `Z` models the real radial space `L²(S)`;
* `H` models the real radial whole-space `L²(ℝ^m)`;
* `ι : V →L[ℝ] Z` is the injective Rellich–Kondrachov compact embedding `H¹₀(S) ↪ L²(S)`;
* `ext : Z →ₗᵢ[ℝ] H` is isometric zero-extension `L²(S) ↪ L²(ℝ^m)` with orthogonal restriction
  adjoint `proj : H →L[ℝ] Z` (`w ↦ 𝟏_S w`);
* `B : ℝ → (H →L[ℝ] H)` is the family of radial Fourier multipliers `B_a`, satisfying `B 0 = 0`
  and `‖B a - B b‖ ≤ |a² - b²|^{1/2}` for `a, b ≥ 0`. -/
structure RadialVariationalModel where
  V : Type*
  Z : Type*
  H : Type*
  [normV : NormedAddCommGroup V]
  [innerV : InnerProductSpace ℝ V]
  [completeV : CompleteSpace V]
  [nontrivialV : Nontrivial V]
  [normZ : NormedAddCommGroup Z]
  [innerZ : InnerProductSpace ℝ Z]
  [completeZ : CompleteSpace Z]
  [normH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℝ H]
  [completeH : CompleteSpace H]
  ι : V →L[ℝ] Z
  ι_injective : Function.Injective ι
  ι_compact : IsCompactOperator ι
  ext : Z →ₗᵢ[ℝ] H
  proj : H →L[ℝ] Z
  proj_adjoint : ∀ (w : H) (z : Z), ⟪proj w, z⟫_ℝ = ⟪w, ext z⟫_ℝ
  proj_ext : ∀ z : Z, proj (ext z) = z
  B : ℝ → (H →L[ℝ] H)
  B_zero : B 0 = 0
  B_lip : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → ‖B a - B b‖ ≤ Real.sqrt |a ^ 2 - b ^ 2|

attribute [instance]
  RadialVariationalModel.normV RadialVariationalModel.innerV
  RadialVariationalModel.completeV RadialVariationalModel.nontrivialV
  RadialVariationalModel.normZ RadialVariationalModel.innerZ RadialVariationalModel.completeZ
  RadialVariationalModel.normH RadialVariationalModel.innerH RadialVariationalModel.completeH

namespace RadialVariationalModel

variable (M : RadialVariationalModel)

/-- The `L²(S)` unit sphere `{v ∈ H¹₀(S) : ‖v‖_{L²(S)} = 1}`. -/
def unitSphere : Set M.V :=
  {v : M.V | ‖M.ι v‖ = 1}

/-- Compressed multiplier `v ↦ 𝟏_S B_a v ∈ L²(S)`. -/
def truncMultiplier (a : ℝ) : M.V →L[ℝ] M.Z :=
  M.proj ∘L M.B a ∘L M.ext.toContinuousLinearMap ∘L M.ι

theorem truncMultiplier_apply (a : ℝ) (v : M.V) :
    M.truncMultiplier a v = M.proj (M.B a (M.ext (M.ι v))) :=
  rfl

/-- The Fourier multiplier energy `ℰ_a(v) = ‖∇v‖₂² - a² ‖v‖₂² + ‖𝟏_S B_a v‖₂²`. -/
def energy (a : ℝ) (v : M.V) : ℝ :=
  ‖v‖ ^ 2 - a ^ 2 * ‖M.ι v‖ ^ 2 + ‖M.truncMultiplier a v‖ ^ 2

/-- Infimum of `ℰ_a` on the `L²(S)` unit sphere. -/
def minEnergy (a : ℝ) : ℝ :=
  sInf (M.energy a '' M.unitSphere)

/-- The unconstrained two-variable Lagrangian
`ℒ_a(v, z) = ‖∇v‖₂² - a² ‖v‖₂² + 2 ⟪B_a v, z⟫ - ‖z‖₂²` on `H¹₀(S) × L²(S)`. -/
def lagrangian (a : ℝ) (v : M.V) (z : M.Z) : ℝ :=
  ‖v‖ ^ 2 - a ^ 2 * ‖M.ι v‖ ^ 2 + 2 * ⟪M.B a (M.ext (M.ι v)), M.ext z⟫_ℝ - ‖z‖ ^ 2

/-- Polarized symmetric bilinear variation of `ℒ_a` on `(H¹₀(S) × L²(S))²`. -/
def variation (a : ℝ) (p q : M.V × M.Z) : ℝ :=
  ⟪p.1, q.1⟫_ℝ - a ^ 2 * ⟪M.ι p.1, M.ι q.1⟫_ℝ +
    ⟪M.B a (M.ext (M.ι p.1)), M.ext q.2⟫_ℝ +
    ⟪M.B a (M.ext (M.ι q.1)), M.ext p.2⟫_ℝ -
    ⟪p.2, q.2⟫_ℝ

/-- Stationarity of `(v, z)` in the full product space `H¹₀(S) × L²(S)` for `ℒ_a`. -/
def IsStationary (a : ℝ) (v : M.V) (z : M.Z) : Prop :=
  ∀ (δv : M.V) (δz : M.Z),
    HasDerivAt (fun t : ℝ => M.lagrangian a (v + t • δv) (z + t • δz)) 0 0

/-! ## 2. Basic operator and sphere bounds -/

theorem norm_proj_le (w : M.H) : ‖M.proj w‖ ≤ ‖w‖ := by
  by_cases hw : ‖M.proj w‖ = 0
  · rw [hw]
    exact norm_nonneg w
  · have hpos : 0 < ‖M.proj w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    have hsq : ‖M.proj w‖ ^ 2 ≤ ‖w‖ * ‖M.proj w‖ := by
      calc ‖M.proj w‖ ^ 2
          = ⟪M.proj w, M.proj w⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪w, M.ext (M.proj w)⟫_ℝ := M.proj_adjoint w (M.proj w)
        _ ≤ ‖w‖ * ‖M.ext (M.proj w)‖ := real_inner_le_norm _ _
        _ = ‖w‖ * ‖M.proj w‖ := by rw [M.ext.norm_map]
    nlinarith

theorem opNorm_proj_le_one : ‖M.proj‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    simpa only [one_mul] using M.norm_proj_le w

theorem opNorm_B_le {a : ℝ} (ha : 0 ≤ a) : ‖M.B a‖ ≤ a := by
  have h := M.B_lip ha le_rfl
  have h0 := M.B_lip ha (le_refl (0 : ℝ))
  rw [M.B_zero, sub_zero] at h0
  have hsq : |a ^ 2 - (0 : ℝ) ^ 2| = a ^ 2 := by
    simp [abs_of_nonneg (sq_nonneg a)]
  rw [hsq, Real.sqrt_sq ha] at h0
  exact h0

theorem unitSphere_nonempty : M.unitSphere.Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : M.V)
  have hιv : M.ι v ≠ 0 := fun h => hv (M.ι_injective (by simpa using h))
  have hnorm : ‖M.ι v‖ ≠ 0 := norm_ne_zero_iff.mpr hιv
  refine ⟨‖M.ι v‖⁻¹ • v, ?_⟩
  change ‖M.ι (‖M.ι v‖⁻¹ • v)‖ = 1
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]

theorem ne_zero_of_mem_unitSphere {v : M.V} (hv : v ∈ M.unitSphere) : v ≠ 0 := by
  intro h
  have : ‖M.ι v‖ = 1 := hv
  simp [h] at this

theorem energy_smul (a c : ℝ) (v : M.V) :
    M.energy a (c • v) = c ^ 2 * M.energy a v := by
  simp only [energy, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem energy_ge_neg_sq_on_unitSphere (a : ℝ) {v : M.V} (hv : v ∈ M.unitSphere) :
    -a ^ 2 ≤ M.energy a v := by
  have h1 : ‖M.ι v‖ = 1 := hv
  unfold energy
  rw [h1]
  nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖M.truncMultiplier a v‖]

theorem bddBelow_energy_unitSphere (a : ℝ) :
    BddBelow (M.energy a '' M.unitSphere) := by
  refine ⟨-a ^ 2, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact M.energy_ge_neg_sq_on_unitSphere a hv

theorem norm_sq_le_energy_add_sq_on_unitSphere (a : ℝ) {v : M.V} (hv : v ∈ M.unitSphere) :
    ‖v‖ ^ 2 ≤ M.energy a v + a ^ 2 := by
  have h1 : ‖M.ι v‖ = 1 := hv
  unfold energy
  rw [h1]
  nlinarith [sq_nonneg ‖M.truncMultiplier a v‖]

/-! ## 3. Attainment of the minimum by compactness and weak lower semicontinuity -/

/-- On the radial `L²` unit sphere in `H¹₀(S)`, the minimum of `ℰ_a` is attained.
Proof: a minimizing sequence is bounded in `V` since `‖v‖_V² ≤ ℰ_a(v) + a²`; Banach–Alaoglu on `V* ≅ V`
combined with compactness of `ι : V →L[ℝ] Z` along a nonprincipal ultrafilter yields a limit `v_*`
on the unit sphere, and `0 ≤ ‖v_k - v_*‖_V²` gives weak lower semicontinuity of `‖·‖_V²`. -/
theorem exists_minimizer (a : ℝ) :
    ∃ v ∈ M.unitSphere, M.energy a v = M.minEnergy a := by
  have hne : (M.energy a '' M.unitSphere).Nonempty := M.unitSphere_nonempty.image _
  have hbdd : BddBelow (M.energy a '' M.unitSphere) := M.bddBelow_energy_unitSphere a
  have hseq : ∀ k : ℕ, ∃ v ∈ M.unitSphere, M.energy a v < M.minEnergy a + 1 / ((k : ℝ) + 1) := by
    intro k
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    rcases Real.lt_sInf_add_pos hne hpos with ⟨_, ⟨u, hu, rfl⟩, hlt⟩
    exact ⟨u, hu, hlt⟩
  choose v hv_mem hv_lt using hseq
  have hv_tendsto : Tendsto (fun k : ℕ => M.energy a (v k)) atTop (𝓝 (M.minEnergy a)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k => csInf_le hbdd ⟨v k, hv_mem k, rfl⟩) (fun k => (hv_lt k).le)
    have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add hinv
  set R : ℝ := Real.sqrt (max (M.minEnergy a + 1 + a ^ 2) 0)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hv_bound : ∀ k : ℕ, ‖v k‖ ≤ R := by
    intro k
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : ‖v k‖ ^ 2 ≤ M.minEnergy a + 1 + a ^ 2 := by
      have hle := M.norm_sq_le_energy_add_sq_on_unitSphere a (hv_mem k)
      have hlt := hv_lt k
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (v k))]
    exact Real.sqrt_le_sqrt (le_trans h2 (le_max_left _ _))
  set Φ : M.V ≃ₗᵢ[ℝ] StrongDual ℝ M.V := InnerProductSpace.toDual ℝ M.V
  let w : ℕ → WeakDual ℝ M.V := fun k => StrongDual.toWeakDual (Φ (v k))
  let Kw : Set (WeakDual ℝ M.V) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R
  have hKw_compact : IsCompact Kw := WeakDual.isCompact_closedBall (0 : StrongDual ℝ M.V) R
  have hw_mem : ∀ k : ℕ, w k ∈ Kw := by
    intro k
    simp only [Kw, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖Φ (v k)‖ ≤ R
    rw [Φ.norm_map]
    exact hv_bound k
  let Kz : Set M.Z := closure (M.ι '' Metric.closedBall 0 R)
  have hKz_compact : IsCompact Kz := M.ι_compact.isCompact_closure_image_closedBall R
  have hz_mem : ∀ k : ℕ, M.ι (v k) ∈ Kz := by
    intro k
    apply subset_closure
    refine ⟨v k, ?_, rfl⟩
    simp [Metric.mem_closedBall, hv_bound k]
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU_le : (↑U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨w_star, _, hw_lim⟩ :=
    hKw_compact.ultrafilter_le_nhds (Ultrafilter.map w U)
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hw_mem)))
  obtain ⟨z_star, _, hz_lim⟩ :=
    hKz_compact.ultrafilter_le_nhds (Ultrafilter.map (fun k => M.ι (v k)) U)
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hz_mem)))
  have hw_tendsto : Tendsto w (↑U) (𝓝 w_star) := hw_lim
  have hz_tendsto : Tendsto (fun k => M.ι (v k)) (↑U) (𝓝 z_star) := hz_lim
  set v_star : M.V := Φ.symm (WeakDual.toStrongDual w_star)
  have hweak_inner : ∀ u : M.V, Tendsto (fun k => ⟪v k, u⟫_ℝ) (↑U) (𝓝 ⟪v_star, u⟫_ℝ) := by
    intro u
    have heval : Continuous (fun x : WeakDual ℝ M.V => x u) :=
      WeakDual.continuous_eval continuous_id u
    have ht := (heval.tendsto w_star).comp hw_tendsto
    have hfun : (fun x : WeakDual ℝ M.V => x u) ∘ w = fun k => ⟪v k, u⟫_ℝ := by
      ext k
      change (Φ (v k)) u = ⟪v k, u⟫_ℝ
      exact InnerProductSpace.toDual_apply_apply
    have hlim_eq : w_star u = ⟪v_star, u⟫_ℝ := by
      change (WeakDual.toStrongDual w_star) u = ⟪Φ.symm (WeakDual.toStrongDual w_star), u⟫_ℝ
      exact InnerProductSpace.toDual_symm_apply.symm
    rwa [hfun, hlim_eq] at ht
  have hz_eq : z_star = M.ι v_star := by
    apply ext_inner_right ℝ
    intro ζ
    let ℓ : StrongDual ℝ M.V := (InnerProductSpace.toDual ℝ M.Z ζ).comp M.ι
    have hℓ : ∀ u : M.V, ⟪M.ι u, ζ⟫_ℝ = ⟪u, Φ.symm ℓ⟫_ℝ := by
      intro u
      have h1 : ℓ u = ⟪ζ, M.ι u⟫_ℝ := rfl
      calc ⟪M.ι u, ζ⟫_ℝ = ⟪ζ, M.ι u⟫_ℝ := real_inner_comm _ _
        _ = ℓ u := h1.symm
        _ = ⟪Φ.symm ℓ, u⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
        _ = ⟪u, Φ.symm ℓ⟫_ℝ := real_inner_comm _ _
    have ht1 : Tendsto (fun k => ⟪M.ι (v k), ζ⟫_ℝ) (↑U) (𝓝 ⟪z_star, ζ⟫_ℝ) :=
      ((continuous_inner.comp ( Continuous.prodMk_left ζ )).tendsto z_star).comp hz_tendsto
    have ht2 : Tendsto (fun k => ⟪M.ι (v k), ζ⟫_ℝ) (↑U) (𝓝 ⟪M.ι v_star, ζ⟫_ℝ) := by
      simp_rw [hℓ]
      exact hweak_inner (Φ.symm ℓ)
    exact tendsto_nhds_unique ht1 ht2
  rw [hz_eq] at hz_tendsto
  have hv_star_mem : v_star ∈ M.unitSphere := by
    change ‖M.ι v_star‖ = 1
    have hnorm_lim : Tendsto (fun k => ‖M.ι (v k)‖) (↑U) (𝓝 ‖M.ι v_star‖) :=
      hz_tendsto.norm
    have hconst : (fun k => ‖M.ι (v k)‖) = fun _ => (1 : ℝ) := by
      ext k
      exact hv_mem k
    rw [hconst] at hnorm_lim
    exact (tendsto_nhds_unique hnorm_lim tendsto_const_nhds)
  refine ⟨v_star, hv_star_mem, ?_⟩
  apply le_antisymm _ (csInf_le hbdd ⟨v_star, hv_star_mem, rfl⟩)
  let T : M.Z →L[ℝ] M.Z := M.proj ∘L M.B a ∘L M.ext.toContinuousLinearMap
  have hT_eq : ∀ u : M.V, M.truncMultiplier a u = T (M.ι u) := fun _ => rfl
  have hT_tendsto : Tendsto (fun k => ‖M.truncMultiplier a (v k)‖ ^ 2) (↑U)
      (𝓝 (‖M.truncMultiplier a v_star‖ ^ 2)) := by
    simp_rw [hT_eq]
    exact (((T.continuous.tendsto (M.ι v_star)).comp hz_tendsto).norm.pow 2)
  have hE_U : Tendsto (fun k => M.energy a (v k)) (↑U) (𝓝 (M.minEnergy a)) :=
    hv_tendsto.mono_left hU_le
  have hlhs_tendsto :
      Tendsto (fun k => 2 * ⟪v k, v_star⟫_ℝ - ‖v_star‖ ^ 2) (↑U) (𝓝 (‖v_star‖ ^ 2)) := by
    have h1 := ((hweak_inner v_star).const_mul 2).sub (tendsto_const_nhds (x := ‖v_star‖ ^ 2))
    have heq : 2 * ⟪v_star, v_star⟫_ℝ - ‖v_star‖ ^ 2 = ‖v_star‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      ring
    rwa [heq] at h1
  have hrhs_tendsto :
      Tendsto (fun k => M.energy a (v k) + a ^ 2 * ‖M.ι (v k)‖ ^ 2 -
        ‖M.truncMultiplier a (v k)‖ ^ 2) (↑U)
        (𝓝 (M.minEnergy a + a ^ 2 - ‖M.truncMultiplier a v_star‖ ^ 2)) := by
    have hfn : (fun k => M.energy a (v k) + a ^ 2 * ‖M.ι (v k)‖ ^ 2 -
        ‖M.truncMultiplier a (v k)‖ ^ 2) =
        fun k => M.energy a (v k) + a ^ 2 - ‖M.truncMultiplier a (v k)‖ ^ 2 := by
      ext k
      have hk : ‖M.ι (v k)‖ = 1 := hv_mem k
      simp [hk]
    rw [hfn]
    exact (hE_U.add tendsto_const_nhds).sub hT_tendsto
  have hineq : ∀ k : ℕ, 2 * ⟪v k, v_star⟫_ℝ - ‖v_star‖ ^ 2 ≤
      M.energy a (v k) + a ^ 2 * ‖M.ι (v k)‖ ^ 2 - ‖M.truncMultiplier a (v k)‖ ^ 2 := by
    intro k
    have h0 : 0 ≤ ‖v k - v_star‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h0
    have hE_def : M.energy a (v k) + a ^ 2 * ‖M.ι (v k)‖ ^ 2 - ‖M.truncMultiplier a (v k)‖ ^ 2 =
        ‖v k‖ ^ 2 := by
      unfold energy
      ring
    linarith
  have hlim_le : ‖v_star‖ ^ 2 ≤ M.minEnergy a + a ^ 2 - ‖M.truncMultiplier a v_star‖ ^ 2 :=
    le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Filter.Eventually.of_forall hineq)
  have h1 : ‖M.ι v_star‖ = 1 := hv_star_mem
  have hEst : M.energy a v_star = ‖v_star‖ ^ 2 - a ^ 2 + ‖M.truncMultiplier a v_star‖ ^ 2 := by
    unfold energy
    rw [h1]
    ring
  change M.energy a v_star ≤ M.minEnergy a
  linarith

/-! ## 4. Dirichlet Poincaré positivity at `a = 0`, uniform continuity in `a`, and zero crossing -/

/-- At `a = 0`, the minimum on the `L²` unit sphere is strictly positive (Dirichlet Poincaré inequality). -/
theorem minEnergy_zero_pos : 0 < M.minEnergy 0 := by
  obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := M.exists_minimizer 0
  rw [← hv₀_eq]
  have hv₀_ne : v₀ ≠ 0 := M.ne_zero_of_mem_unitSphere hv₀_mem
  have hB0 : M.truncMultiplier 0 v₀ = 0 := by
    simp [truncMultiplier, M.B_zero]
  unfold energy
  rw [hB0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
    norm_zero, add_zero]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)

/-- Explicit Dirichlet Poincaré inequality `minEnergy 0 * ‖v‖_{L²}² ≤ ‖∇v‖_{L²}²` for all `v ∈ V`. -/
theorem poincare_inequality (v : M.V) :
    M.minEnergy 0 * ‖M.ι v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  · have hιv : ‖M.ι v‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (fun h => hv (M.ι_injective (by simpa using h)))
    have hmem : ‖M.ι v‖⁻¹ • v ∈ M.unitSphere := by
      simp [unitSphere, norm_smul, inv_mul_cancel₀ hιv]
    have hle : M.minEnergy 0 ≤ M.energy 0 (‖M.ι v‖⁻¹ • v) :=
      csInf_le (M.bddBelow_energy_unitSphere 0) ⟨_, hmem, rfl⟩
    have hE0 : M.energy 0 (‖M.ι v‖⁻¹ • v) = (‖M.ι v‖⁻¹) ^ 2 * ‖v‖ ^ 2 := by
      rw [M.energy_smul]
      have hB0 : M.truncMultiplier 0 v = 0 := by simp [truncMultiplier, M.B_zero]
      simp [energy, hB0]
    rw [hE0] at hle
    have hpos : 0 < ‖M.ι v‖ ^ 2 := sq_pos_of_ne_zero hιv
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    have hcancel : (‖M.ι v‖⁻¹) ^ 2 * ‖v‖ ^ 2 * ‖M.ι v‖ ^ 2 = ‖v‖ ^ 2 := by
      field_simp [hιv]
    linarith

/-- Uniform energy difference bound on the `L²` unit sphere from `‖B_a - B_b‖ ≤ |a² - b²|^{1/2}`. -/
theorem abs_energy_sub_le_on_unitSphere {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {v : M.V} (hv : v ∈ M.unitSphere) :
    |M.energy a v - M.energy b v| ≤
      |a ^ 2 - b ^ 2| + (a + b) * Real.sqrt |a ^ 2 - b ^ 2| := by
  have hι : ‖M.ι v‖ = 1 := hv
  set za : M.Z := M.truncMultiplier a v
  set zb : M.Z := M.truncMultiplier b v
  have hza : ‖za‖ ≤ a := by
    calc ‖M.proj (M.B a (M.ext (M.ι v)))‖
        ≤ ‖M.B a (M.ext (M.ι v))‖ := M.norm_proj_le _
      _ ≤ ‖M.B a‖ * ‖M.ext (M.ι v)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖M.B a‖ * 1 := by rw [M.ext.norm_map, hι]
      _ ≤ a * 1 := mul_le_mul_of_nonneg_right (M.opNorm_B_le ha) zero_le_one
      _ = a := mul_one a
  have hzb : ‖zb‖ ≤ b := by
    calc ‖M.proj (M.B b (M.ext (M.ι v)))‖
        ≤ ‖M.B b (M.ext (M.ι v))‖ := M.norm_proj_le _
      _ ≤ ‖M.B b‖ * ‖M.ext (M.ι v)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖M.B b‖ * 1 := by rw [M.ext.norm_map, hι]
      _ ≤ b * 1 := mul_le_mul_of_nonneg_right (M.opNorm_B_le hb) zero_le_one
      _ = b := mul_one b
  have hdiff_z : ‖za - zb‖ ≤ Real.sqrt |a ^ 2 - b ^ 2| := by
    have heq : za - zb = M.proj ((M.B a - M.B b) (M.ext (M.ι v))) := by
      simp [za, zb, truncMultiplier, sub_eq_add_neg, map_add, map_neg]
    rw [heq]
    calc ‖M.proj ((M.B a - M.B b) (M.ext (M.ι v)))‖
        ≤ ‖(M.B a - M.B b) (M.ext (M.ι v))‖ := M.norm_proj_le _
      _ ≤ ‖M.B a - M.B b‖ * ‖M.ext (M.ι v)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖M.B a - M.B b‖ * 1 := by rw [M.ext.norm_map, hι]
      _ ≤ Real.sqrt |a ^ 2 - b ^ 2| * 1 :=
          mul_le_mul_of_nonneg_right (M.B_lip ha hb) zero_le_one
      _ = Real.sqrt |a ^ 2 - b ^ 2| := mul_one _
  have hsq_diff : |‖za‖ ^ 2 - ‖zb‖ ^ 2| ≤ (a + b) * Real.sqrt |a ^ 2 - b ^ 2| := by
    have hfac : ‖za‖ ^ 2 - ‖zb‖ ^ 2 = (‖za‖ - ‖zb‖) * (‖za‖ + ‖zb‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc |‖za‖ - ‖zb‖| * (‖za‖ + ‖zb‖)
        ≤ ‖za - zb‖ * (a + b) :=
          mul_le_mul (abs_norm_sub_norm_le za zb) (add_le_add hza hzb)
            (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ Real.sqrt |a ^ 2 - b ^ 2| * (a + b) :=
          mul_le_mul_of_nonneg_right hdiff_z (add_nonneg ha hb)
      _ = (a + b) * Real.sqrt |a ^ 2 - b ^ 2| := mul_comm _ _
  have hE_diff : M.energy a v - M.energy b v = (b ^ 2 - a ^ 2) + (‖za‖ ^ 2 - ‖zb‖ ^ 2) := by
    unfold energy
    rw [hι]
    ring
  rw [hE_diff]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm (b ^ 2) (a ^ 2)]
  linarith

/-- Quantitative modulus of continuity for `a ↦ minEnergy a` on `[0, ∞)`. -/
theorem abs_minEnergy_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |M.minEnergy a - M.minEnergy b| ≤
      |a ^ 2 - b ^ 2| + (a + b) * Real.sqrt |a ^ 2 - b ^ 2| := by
  obtain ⟨va, hva_mem, hva_eq⟩ := M.exists_minimizer a
  obtain ⟨vb, hvb_mem, hvb_eq⟩ := M.exists_minimizer b
  rw [abs_sub_le_iff]
  constructor
  · have h1 : M.minEnergy a ≤ M.energy a vb :=
      csInf_le (M.bddBelow_energy_unitSphere a) ⟨vb, hvb_mem, rfl⟩
    have h2 := (abs_le.mp (M.abs_energy_sub_le_on_unitSphere ha hb hvb_mem)).2
    linarith
  · have h1 : M.minEnergy b ≤ M.energy b va :=
      csInf_le (M.bddBelow_energy_unitSphere b) ⟨va, hva_mem, rfl⟩
    have h2 := (abs_le.mp (M.abs_energy_sub_le_on_unitSphere ha hb hva_mem)).1
    linarith

/-- Continuity of `a ↦ minEnergy a` on `[0, ∞)`. -/
theorem continuousOn_minEnergy : ContinuousOn M.minEnergy (Set.Ici 0) := by
  intro a ha
  have ha0 : 0 ≤ a := ha
  rw [ContinuousWithinAt]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  let bound : ℝ → ℝ := fun b => |b ^ 2 - a ^ 2| + (b + a) * Real.sqrt |b ^ 2 - a ^ 2|
  have hbound_cont : Continuous bound := by
    unfold bound
    fun_prop
  have hbound_zero : bound a = 0 := by
    simp [bound]
  have hbound_lim : Tendsto bound (𝓝[Set.Ici 0] a) (𝓝 0) := by
    rw [← hbound_zero]
    exact (hbound_cont.tendsto a).mono_left inf_le_left
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound_lim
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [Real.norm_eq_abs]
  exact M.abs_minEnergy_sub_le hb ha0

/-- If `ℰ_{a₀}(v₀) ≤ 0` for some `a₀ ≥ 0` and `0 ≠ v₀ ∈ V`, then by Poincaré positivity at `0`,
continuity of `minEnergy`, and the intermediate value theorem there exists `a ∈ (0, a₀]`
with `minEnergy a = 0`. -/
theorem exists_pos_zero_minEnergy_of_not_pos {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {v₀ : M.V}
    (hv₀ : v₀ ≠ 0) (hE₀ : M.energy a₀ v₀ ≤ 0) :
    ∃ a ∈ Set.Ioc 0 a₀, M.minEnergy a = 0 := by
  have hιv₀ : ‖M.ι v₀‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (fun h => hv₀ (M.ι_injective (by simpa using h)))
  have hmem : ‖M.ι v₀‖⁻¹ • v₀ ∈ M.unitSphere := by
    simp [unitSphere, norm_smul, inv_mul_cancel₀ hιv₀]
  have hmin_le : M.minEnergy a₀ ≤ 0 := by
    calc M.minEnergy a₀
        ≤ M.energy a₀ (‖M.ι v₀‖⁻¹ • v₀) :=
          csInf_le (M.bddBelow_energy_unitSphere a₀) ⟨_, hmem, rfl⟩
      _ = (‖M.ι v₀‖⁻¹) ^ 2 * M.energy a₀ v₀ := M.energy_smul a₀ _ v₀
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hE₀
  have h0_pos : 0 < M.minEnergy 0 := M.minEnergy_zero_pos
  have ha₀_pos : 0 < a₀ := by
    by_contra hnot
    have heq : a₀ = 0 := le_antisymm (not_lt.mp hnot) ha₀
    rw [heq] at hmin_le
    linarith
  have hcont : ContinuousOn M.minEnergy (Set.Icc 0 a₀) :=
    M.continuousOn_minEnergy.mono (fun x hx => hx.1)
  have hmem_ivt : (0 : ℝ) ∈ Set.Icc (M.minEnergy a₀) (M.minEnergy 0) :=
    ⟨hmin_le, h0_pos.le⟩
  obtain ⟨a, ha_Icc, ha_zero⟩ := intermediate_value_Icc' ha₀_pos.le hcont hmem_ivt
  have ha_ne_zero : a ≠ 0 := by
    intro h
    rw [h] at ha_zero
    linarith
  exact ⟨a, ⟨lt_of_le_of_ne ha_Icc.1 (Ne.symm ha_ne_zero), ha_Icc.2⟩, ha_zero⟩

/-! ## 5. Lagrangian square completion, stationarity, and vanishing bilinear variation -/

/-- Completing the square in `z`: `ℒ_a(v, z) = ℰ_a(v) - ‖z - 𝟏_S B_a v‖₂²`.
In particular, maximizing `ℒ_a(v, z)` in `z ∈ L²(S)` yields `ℰ_a(v)` at `z = 𝟏_S B_a v`. -/
theorem lagrangian_eq_energy_sub_norm_sq (a : ℝ) (v : M.V) (z : M.Z) :
    M.lagrangian a v z = M.energy a v - ‖z - M.truncMultiplier a v‖ ^ 2 := by
  unfold lagrangian energy
  rw [M.truncMultiplier_apply, ← M.proj_adjoint (M.B a (M.ext (M.ι v))) z, norm_sub_sq_real,
    real_inner_comm z (M.proj (M.B a (M.ext (M.ι v))))]
  ring

@[simp]
theorem lagrangian_self (a : ℝ) (v : M.V) :
    M.lagrangian a v (M.truncMultiplier a v) = M.energy a v := by
  rw [M.lagrangian_eq_energy_sub_norm_sq, sub_self, norm_zero]
  ring

theorem lagrangian_le_energy (a : ℝ) (v : M.V) (z : M.Z) :
    M.lagrangian a v z ≤ M.energy a v := by
  rw [M.lagrangian_eq_energy_sub_norm_sq]
  linarith [sq_nonneg ‖z - M.truncMultiplier a v‖]

theorem variation_symm (a : ℝ) (p q : M.V × M.Z) :
    M.variation a p q = M.variation a q p := by
  unfold variation
  rw [real_inner_comm p.1 q.1, real_inner_comm (M.ι p.1) (M.ι q.1), real_inner_comm p.2 q.2]
  ring

theorem variation_self (a : ℝ) (p : M.V × M.Z) :
    M.variation a p p = M.lagrangian a p.1 p.2 := by
  unfold variation lagrangian
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- Exact quadratic Taylor expansion of `ℒ_a` along `(v + t • δv, z + t • δz)`. -/
theorem lagrangian_line_expansion (a : ℝ) (v δv : M.V) (z δz : M.Z) (t : ℝ) :
    M.lagrangian a (v + t • δv) (z + t • δz) =
      M.lagrangian a v z + 2 * t * M.variation a (v, z) (δv, δz) +
        t ^ 2 * M.lagrangian a δv δz := by
  unfold lagrangian variation
  simp only [map_add, map_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
  ring

theorem hasDerivAt_lagrangian (a : ℝ) (v δv : M.V) (z δz : M.Z) :
    HasDerivAt (fun t : ℝ => M.lagrangian a (v + t • δv) (z + t • δz))
      (2 * M.variation a (v, z) (δv, δz)) 0 := by
  have hexp : (fun t : ℝ => M.lagrangian a (v + t • δv) (z + t • δz)) =
      fun t : ℝ => M.lagrangian a v z + (2 * M.variation a (v, z) (δv, δz)) * t +
        t ^ 2 * M.lagrangian a δv δz := by
    ext t
    rw [M.lagrangian_line_expansion]
    ring
  rw [hexp]
  have h1 : HasDerivAt (fun t : ℝ => M.lagrangian a v z + (2 * M.variation a (v, z) (δv, δz)) * t)
      (2 * M.variation a (v, z) (δv, δz)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * M.variation a (v, z) (δv, δz)) |>.const_add
      (M.lagrangian a v z)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * M.lagrangian a δv δz) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (M.lagrangian a δv δz))
  have h3 := h1.fun_add h2
  rw [add_zero] at h3
  exact h3

/-- Stationarity of `(v, z)` for `ℒ_a` is equivalent to vanishing of the polarized bilinear variation. -/
theorem isStationary_iff_variation_eq_zero (a : ℝ) (v : M.V) (z : M.Z) :
    M.IsStationary a v z ↔ ∀ (δv : M.V) (δz : M.Z), M.variation a (v, z) (δv, δz) = 0 := by
  constructor
  · intro h δv δz
    have hd := (M.hasDerivAt_lagrangian a v δv z δz).unique (h δv δz)
    linarith
  · intro h δv δz
    have hd := M.hasDerivAt_lagrangian a v δv z δz
    rw [h δv δz, mul_zero] at hd
    exact hd

theorem energy_nonneg_of_minEnergy_eq_zero {a : ℝ} (hmin : M.minEnergy a = 0) (v : M.V) :
    0 ≤ M.energy a v := by
  by_cases hv : v = 0
  · simp [hv, energy]
  · have hιv : ‖M.ι v‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (fun h => hv (M.ι_injective (by simpa using h)))
    have hmem : ‖M.ι v‖⁻¹ • v ∈ M.unitSphere := by
      simp [unitSphere, norm_smul, inv_mul_cancel₀ hιv]
    have hle : 0 ≤ M.energy a (‖M.ι v‖⁻¹ • v) := by
      rw [← hmin]
      exact csInf_le (M.bddBelow_energy_unitSphere a) ⟨_, hmem, rfl⟩
    rw [M.energy_smul] at hle
    have hpos : 0 < (‖M.ι v‖⁻¹) ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hιv)
    nlinarith

/-- If `minEnergy a = 0` and `v` is a minimizer on the unit sphere, then `(v, 𝟏_S B_a v)` has
zero Lagrange multiplier and is stationary in the full unconstrained space `V × Z`, with
identically vanishing bilinear variation. -/
theorem variation_eq_zero_of_zero_minimizer {a : ℝ} (hmin : M.minEnergy a = 0)
    {v : M.V} (hv_E : M.energy a v = 0) (δv : M.V) (δz : M.Z) :
    M.variation a (v, M.truncMultiplier a v) (δv, δz) = 0 := by
  set z : M.Z := M.truncMultiplier a v
  set ζ : M.Z := M.truncMultiplier a δv
  have h_snd : ∀ w : M.Z, M.variation a (v, z) (0, w) = 0 := by
    intro w
    unfold variation
    simp only [map_zero, inner_zero_left, inner_zero_right]
    rw [← M.proj_adjoint (M.B a (M.ext (M.ι v))) w, ← M.truncMultiplier_apply]
    change 0 - a ^ 2 * 0 + ⟪z, w⟫_ℝ + 0 - ⟪z, w⟫_ℝ = 0
    ring
  have h_lin : M.variation a (v, z) (δv, δz) =
      M.variation a (v, z) (δv, ζ) + M.variation a (v, z) (0, δz - ζ) := by
    unfold variation
    simp only [map_zero, map_sub, inner_zero_left, inner_zero_right, inner_sub_right]
    ring
  rw [h_lin, h_snd (δz - ζ), add_zero]
  set c : ℝ := M.variation a (v, z) (δv, ζ)
  set d : ℝ := M.lagrangian a δv ζ
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * c + t ^ 2 * d := by
    intro t
    have hnonneg : 0 ≤ M.energy a (v + t • δv) := M.energy_nonneg_of_minEnergy_eq_zero hmin _
    have hL : M.energy a (v + t • δv) = M.lagrangian a (v + t • δv) (z + t • ζ) := by
      have hz_add : M.truncMultiplier a (v + t • δv) = z + t • ζ := by
        simp [z, ζ, map_add, map_smul]
      rw [← hz_add, M.lagrangian_self]
    rw [hL, M.lagrangian_line_expansion] at hnonneg
    have hLv : M.lagrangian a v z = 0 := by
      rw [M.lagrangian_self, hv_E]
    rw [hLv, zero_add] at hnonneg
    exact hnonneg
  by_contra hc
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · by_cases hd : d ≤ 0
    · have h1 := hquad 1
      nlinarith
    · have hd_pos : 0 < d := lt_of_not_ge hd
      have ht := hquad (-c / d)
      have hval : 2 * (-c / d) * c + (-c / d) ^ 2 * d = -(c ^ 2 / d) := by
        field_simp [hd_pos.ne']
        ring
      have hpos : 0 < c ^ 2 / d := div_pos (sq_pos_of_ne_zero hc) hd_pos
      linarith
  · by_cases hd : d ≤ 0
    · have h1 := hquad (-1)
      nlinarith
    · have hd_pos : 0 < d := lt_of_not_ge hd
      have ht := hquad (-c / d)
      have hval : 2 * (-c / d) * c + (-c / d) ^ 2 * d = -(c ^ 2 / d) := by
        field_simp [hd_pos.ne']
        ring
      have hpos : 0 < c ^ 2 / d := div_pos (sq_pos_of_ne_zero hc) hd_pos
      linarith

theorem stationary_of_zero_minimizer {a : ℝ} (hmin : M.minEnergy a = 0)
    {v : M.V} (hv_E : M.energy a v = 0) :
    M.IsStationary a v (M.truncMultiplier a v) :=
  (M.isStationary_iff_variation_eq_zero a v _).mpr
    (M.variation_eq_zero_of_zero_minimizer hmin hv_E)

/-- **Initial reduction to a nonzero stationary pair** (§2, lines 183–190):
if strict positivity `ℰ_a(v) > 0` fails for some `a₀ ≥ 0` and `v₀ ≠ 0`, then there exist `a > 0`
and a nonzero pair `(v, z) ∈ V × Z` with `‖v‖_{L²(S)} = 1`, `z = 𝟏_S B_a v`, `ℰ_a(v) = ℒ_a(v, z) = 0`,
stationary in the full space `V × Z` with identically vanishing bilinear variation. -/
theorem exists_nonzero_stationary_pair_of_failure {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {v₀ : M.V}
    (hv₀ : v₀ ≠ 0) (hE₀ : M.energy a₀ v₀ ≤ 0) :
    ∃ (a : ℝ) (v : M.V) (z : M.Z),
      0 < a ∧ a ≤ a₀ ∧ v ≠ 0 ∧ ‖M.ι v‖ = 1 ∧
      z = M.truncMultiplier a v ∧
      M.energy a v = 0 ∧ M.lagrangian a v z = 0 ∧
      M.IsStationary a v z ∧
      ∀ (δv : M.V) (δz : M.Z), M.variation a (v, z) (δv, δz) = 0 := by
  obtain ⟨a, ⟨ha_pos, ha_le⟩, ha_zero⟩ := M.exists_pos_zero_minEnergy_of_not_pos ha₀ hv₀ hE₀
  obtain ⟨v, hv_mem, hv_E⟩ := M.exists_minimizer a
  rw [ha_zero] at hv_E
  refine ⟨a, v, M.truncMultiplier a v, ha_pos, ha_le, M.ne_zero_of_mem_unitSphere hv_mem, hv_mem,
    rfl, hv_E, ?_, M.stationary_of_zero_minimizer ha_zero hv_E,
    M.variation_eq_zero_of_zero_minimizer ha_zero hv_E⟩
  rw [M.lagrangian_self, hv_E]

/-- Contrapositive form: if no `a > 0` admits a nonzero stationary pair `(v, z)` with `‖ι v‖ = 1`,
`z = 𝟏_S B_a v`, `ℒ_a(v, z) = 0`, and vanishing bilinear variation, then `ℰ_a(v) > 0` holds
for all `a ≥ 0` and all `0 ≠ v ∈ V`. -/
theorem energy_pos_of_no_stationary_pair
    (hno : ∀ (a : ℝ) (v : M.V),
      0 < a → ‖M.ι v‖ = 1 → M.lagrangian a v (M.truncMultiplier a v) = 0 →
      (∀ (δv : M.V) (δz : M.Z), M.variation a (v, M.truncMultiplier a v) (δv, δz) = 0) → False)
    {a : ℝ} (ha : 0 ≤ a) {v : M.V} (hv : v ≠ 0) :
    0 < M.energy a v := by
  by_contra hnot
  have hle : M.energy a v ≤ 0 := not_lt.mp hnot
  obtain ⟨a_star, v_star, z_star, ha_pos, _, _, hnorm, rfl, _, hL, _, hvar⟩ :=
    M.exists_nonzero_stationary_pair_of_failure ha hv hle
  exact hno a_star v_star ha_pos hnorm hL hvar

/-! ## 6. Dilation / scale reduction to `a = 1` -/

/-- A spatial dilation family of variational models indexed by ball radius `R > 0`:
dilating space by `a > 0` maps radius `R` at parameter `a` to radius `a * R` at parameter `1`,
rescaling energy by `a⁻²` while preserving the `L²` norm. -/
structure DilationFamily where
  model : ℝ → RadialVariationalModel
  dilate : ∀ {R a : ℝ}, 0 < R → 0 < a → (model R).V → (model (a * R)).V
  dilate_norm_ι : ∀ {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (v : (model R).V),
    ‖(model (a * R)).ι (dilate hR ha v)‖ = ‖(model R).ι v‖
  dilate_surj_unitSphere : ∀ {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (w : (model (a * R)).V),
    w ∈ (model (a * R)).unitSphere →
      ∃ v ∈ (model R).unitSphere, dilate hR ha v = w
  dilate_energy : ∀ {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (v : (model R).V),
    (model (a * R)).energy 1 (dilate hR ha v) = a⁻¹ ^ 2 * (model R).energy a v

/-- **Reduction to `a = 1` by spatial dilation** (§2, lines 183–190):
in any dilation-covariant family of ball models, failure of `ℰ_{a₀}(v₀) > 0` at radius `R > 0`
produces a dilated radius `R' = a * R > 0` and a nonzero stationary pair `(v₁, z₁)` at **`a = 1`**
with `‖ι v₁‖ = 1`, `z₁ = 𝟏_{B_{R'}} B_1 v₁`, `ℰ_1(v₁) = ℒ_1(v₁, z₁) = 0`, and vanishing bilinear variation. -/
theorem DilationFamily.exists_unit_stationary_pair_of_failure (F : DilationFamily)
    {R a₀ : ℝ} (hR : 0 < R) (ha₀ : 0 ≤ a₀) {v₀ : (F.model R).V}
    (hv₀ : v₀ ≠ 0) (hE₀ : (F.model R).energy a₀ v₀ ≤ 0) :
    ∃ (R' : ℝ) (_ : 0 < R') (v₁ : (F.model R').V) (z₁ : (F.model R').Z),
      v₁ ≠ 0 ∧ ‖(F.model R').ι v₁‖ = 1 ∧
      z₁ = (F.model R').truncMultiplier 1 v₁ ∧
      (F.model R').energy 1 v₁ = 0 ∧
      (F.model R').lagrangian 1 v₁ z₁ = 0 ∧
      (F.model R').IsStationary 1 v₁ z₁ ∧
      ∀ (δv : (F.model R').V) (δz : (F.model R').Z),
        (F.model R').variation 1 (v₁, z₁) (δv, δz) = 0 := by
  obtain ⟨a, ⟨ha_pos, _⟩, ha_min⟩ :=
    (F.model R).exists_pos_zero_minEnergy_of_not_pos ha₀ hv₀ hE₀
  obtain ⟨v, hv_mem, hv_E⟩ := (F.model R).exists_minimizer a
  rw [ha_min] at hv_E
  set R' : ℝ := a * R
  have hR' : 0 < R' := mul_pos ha_pos hR
  set v₁ : (F.model R').V := F.dilate hR ha_pos v
  have hv₁_mem : v₁ ∈ (F.model R').unitSphere := by
    change ‖(F.model R').ι v₁‖ = 1
    rw [F.dilate_norm_ι hR ha_pos v]
    exact hv_mem
  have hv₁_E : (F.model R').energy 1 v₁ = 0 := by
    rw [F.dilate_energy hR ha_pos v, hv_E, mul_zero]
  have hmin₁ : (F.model R').minEnergy 1 = 0 := by
    apply le_antisymm
    · calc (F.model R').minEnergy 1
          ≤ (F.model R').energy 1 v₁ :=
            csInf_le ((F.model R').bddBelow_energy_unitSphere 1) ⟨v₁, hv₁_mem, rfl⟩
        _ = 0 := hv₁_E
    · refine le_csInf ((F.model R').unitSphere_nonempty.image _) ?_
      rintro _ ⟨w, hw_mem, rfl⟩
      obtain ⟨u, _, rfl⟩ := F.dilate_surj_unitSphere hR ha_pos w hw_mem
      rw [F.dilate_energy hR ha_pos u]
      exact mul_nonneg (sq_nonneg _)
        ((F.model R).energy_nonneg_of_minEnergy_eq_zero ha_min u)
  refine ⟨R', hR', v₁, (F.model R').truncMultiplier 1 v₁,
    (F.model R').ne_zero_of_mem_unitSphere hv₁_mem, hv₁_mem, rfl, hv₁_E, ?_,
    (F.model R').stationary_of_zero_minimizer hmin₁ hv₁_E,
    (F.model R').variation_eq_zero_of_zero_minimizer hmin₁ hv₁_E⟩
  rw [(F.model R').lagrangian_self, hv₁_E]

end RadialVariationalModel

end Stacks.Stationary
end
