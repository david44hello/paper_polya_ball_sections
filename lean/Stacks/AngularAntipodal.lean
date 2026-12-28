-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Stacks.AngularRealization
public import Stacks.AngularPolar
@[expose] public noncomputable section
open Drum MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal RealInnerProductSpace FourierTransform ComplexConjugate
namespace Stacks.Angular
open Stacks.Stationary
variable {n l j : ℕ} {R a : ℝ} {c : Euc n} {v z : Projection.H n}


open scoped Pointwise

def flip (p : Direction n) : Direction n := ⟨-p.val,by
  rw [mem_sphere_zero_iff_norm,norm_neg]
  exact mem_sphere_zero_iff_norm.mp p.property⟩

theorem flip_flip (p : Direction n) : flip (flip p) = p :=
  Subtype.ext (neg_neg p.val)

theorem flip_cont (n : ℕ) : Continuous (flip (n := n)) :=
  continuous_subtype_val.neg.subtype_mk _

def antipode (n : ℕ) : Direction n ≃ₜ Direction n :=
  ⟨⟨flip,flip,flip_flip,flip_flip⟩,flip_cont n,flip_cont n⟩

theorem symmetric (n : ℕ) : MeasurePreserving (flip (n := n)) (σ n) (σ n) := by
  have hf := (flip_cont n).measurable
  refine ⟨hf,?_⟩
  ext S hs
  let B := Ioo (0:ℝ) 1 • (Subtype.val '' S)
  unfold σ
  rw [Measure.map_apply hf hs,Measure.toSphere_apply' _ (hf hs),Measure.toSphere_apply' _ hs]
  congr 1
  have he : Ioo (0:ℝ) 1 • (Subtype.val '' (flip ⁻¹' S)) =
      (fun y => -y) ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,rfl⟩
      change -(r • θ.val) ∈ B
      exact ⟨r,hr,_,⟨flip θ,hθ,rfl⟩,smul_neg _ _⟩
    · intro hx
      change -x ∈ B at hx
      obtain ⟨r,hr,_,⟨θ,hθ,rfl⟩,he⟩ := hx
      have hθ' : flip θ ∈ flip ⁻¹' S := by rw [mem_preimage,flip_flip];exact hθ
      change r • θ.val = -x at he
      exact ⟨r,hr,_,⟨flip θ,hθ',rfl⟩,by change r • (-θ.val) = x; rw [smul_neg,he,neg_neg]⟩
  rw [he]
  exact (Measure.measurePreserving_neg (volume : Measure (Euc n))).measure_preimage_emb
    (Homeomorph.neg (Euc n)).measurableEmbedding B

theorem antipodal (g : Direction n → ℂ) :
    (∫ θ, g (flip θ) ∂σ n) = ∫ θ, g θ ∂σ n :=
  (symmetric n).integral_comp (antipode n).measurableEmbedding g

end Stacks.Angular
