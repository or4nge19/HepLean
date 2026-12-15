/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.Contraction
public import Mathlib.LinearAlgebra.Coevaluation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The metric contraction of vector-valued bilinear maps

On a finite-dimensional real pseudo-inner product space `V`, of any signature, the inverse metric
is the tensor `g⁻¹ = g^{ab} eₐ ⊗ e_b ∈ V ⊗ V` (`PseudoInnerProductSpace.inverseMetric`): Mathlib's
coevaluation `∑ₐ eₐ ⊗ eᵃ ∈ V ⊗ V*`, with the covector raised by the metric.

## i. Overview

Contracting a bilinear
map `h : V → V → W` with it is the metric contraction `g^{ab} h(eₐ, e_b) ∈ W`
(`PseudoInnerProductSpace.metricContraction`), for every real vector space `W`. Neither object
takes a basis; in a basis `bᵢ` with metric dual basis `bⁱ` they are `∑ᵢ bᵢ ⊗ bⁱ` and
`∑ᵢ h(bᵢ, bⁱ)` (`inverseMetric_eq_sum`, `metricContraction_eq_sum`), and in an orthogonal basis
`∑ᵢ ⟪bᵢ, bᵢ⟫⁻¹ h(bᵢ, bᵢ)` (`metricContraction_eq_sum_of_isOrthoᵢ`). For `W = ℝ` it is the
metric trace (`metricContraction_toLinearMap₁₂`).

* `PseudoInnerProductSpace.inverseMetric`: the inverse metric `g⁻¹ ∈ V ⊗ V`.
* `PseudoInnerProductSpace.metricContraction`: the contraction `h ↦ g^{ab} h(eₐ, e_b)`, a linear
  map `(V →ₗ V →ₗ W) →ₗ W`.
* `PseudoInnerProductSpace.metricContractionCLM`: the same contraction on continuous bilinear
  maps, continuous and linear over any scalars acting on `W`.

**Implementation notes**

The tree's `metricTrace` is scalar and continuous; Mathlib's `LinearMap.trace` is scalar. The
contraction here takes values in an arbitrary module `W` and needs no topology on it, so forms with
values in a Lie algebra, in `ℂ`, or in any normed space contract without a choice of coordinates.
It beats the frame sums of lgt's codifferentials by having no frame argument: a frame enters only
through `metricContraction_eq_sum`.

## ii. Key results

* `PseudoInnerProductSpace.metricContraction_eq_sum`, `metricContraction_eq_sum_dualBasis_left`:
  the contraction in any basis and its metric dual basis, in either order.
* `PseudoInnerProductSpace.metricContraction_eq_sum_of_isOrthoᵢ`,
  `metricContraction_eq_sum_of_isOrthoᵢ_of_abs_eq_one`,
  `metricContraction_eq_sum_orthonormalBasis`: the contraction in an orthogonal, a
  pseudo-orthonormal and a Euclidean orthonormal basis.
* `PseudoInnerProductSpace.dualBasis_map_of_isometry`: isometries map metric dual bases to metric
  dual bases.
* `PseudoInnerProductSpace.map_metricContraction`: contraction commutes with linear maps of `W`.
* `PseudoInnerProductSpace.metricContraction_flip`: contraction does not see the order of the two
  slots.
* `PseudoInnerProductSpace.metricContraction_toLinearMap₁₂`: for `W = ℝ` it is `metricTrace`.
* `PseudoInnerProductSpace.metricContraction_eq_contraction`: it is the contraction
  `LinearMap.BilinForm.contraction` by the inverse of `metricForm`.

## iii. Table of contents

- A. The metric contraction of vector-valued bilinear maps

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 2, pp. 40 and 82–83 (metric contraction).
-/

/-!
## A. The metric contraction of vector-valued bilinear maps
-/

@[expose] public section

open Module TensorProduct

namespace PseudoInnerProductSpace

variable {V W W' : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']

omit [TopologicalSpace V] [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- In `V ⊗ V*`, the sum `∑ᵢ bᵢ ⊗ bᵢ*` of a basis against its dual basis does not depend on the
basis. -/
lemma sum_tmul_coord_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Basis ι ℝ V)
    (c : Basis κ ℝ V) :
    ∑ i, b i ⊗ₜ[ℝ] b.coord i = ∑ j, c j ⊗ₜ[ℝ] c.coord j := by
  have hb (i : ι) : b i ⊗ₜ[ℝ] b.coord i = ∑ j, c j ⊗ₜ[ℝ] (c.coord j (b i) • b.coord i) := by
    conv_lhs => rw [← c.sum_repr (b i)]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.smul_tmul, Basis.coord_apply]
  simp only [hb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TensorProduct.tmul_sum, b.sum_dual_apply_smul_coord]

variable (V) in
/-- The inverse metric `g⁻¹ = g^{ab} eₐ ⊗ e_b ∈ V ⊗ V`: Mathlib's coevaluation with the covector
raised by the metric. -/
noncomputable def inverseMetric : V ⊗[ℝ] V :=
  TensorProduct.map LinearMap.id (metricForm.toDual toBilinForm_nondegenerate).symm.toLinearMap
    (coevaluation ℝ V 1)

/-- The inverse metric in a basis `bᵢ` and its metric dual basis `bⁱ`: `g⁻¹ = ∑ᵢ bᵢ ⊗ bⁱ`. -/
lemma inverseMetric_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) :
    inverseMetric V = ∑ i, b i ⊗ₜ[ℝ] metricForm.dualBasis toBilinForm_nondegenerate b i := by
  rw [inverseMetric, coevaluation_apply_one]
  simp only
  rw [sum_tmul_coord_eq _ b, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  simp only [LinearMap.BilinForm.dualBasis, Basis.map_apply, Basis.coe_dualBasis]
  rfl

/-- The inverse metric is symmetric. -/
lemma comm_inverseMetric : TensorProduct.comm ℝ V V (inverseMetric V) = inverseMetric V := by
  set b := Module.finBasis ℝ V
  set d := metricForm.dualBasis (V := V) toBilinForm_nondegenerate b
  have hdd : metricForm.dualBasis toBilinForm_nondegenerate d = b :=
    LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm b
  conv_rhs => rw [inverseMetric_eq_sum d, hdd]
  rw [inverseMetric_eq_sum b, map_sum]
  rfl

/-- The metric contraction `h ↦ g^{ab} h(eₐ, e_b)` of a bilinear map with values in any real
vector space: `h` applied to the inverse metric. -/
noncomputable def metricContraction : (V →ₗ[ℝ] V →ₗ[ℝ] W) →ₗ[ℝ] W :=
  LinearMap.applyₗ (inverseMetric V) ∘ₗ TensorProduct.uncurry (.id ℝ) V V W

lemma metricContraction_apply (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = TensorProduct.lift h (inverseMetric V) :=
  rfl

/-- The metric contraction in a basis `bᵢ` and its metric dual basis `bⁱ`:
`g^{ab} h(eₐ, e_b) = ∑ᵢ h(bᵢ, bⁱ)`. -/
lemma metricContraction_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = ∑ i, h (b i) (metricForm.dualBasis toBilinForm_nondegenerate b i) := by
  rw [metricContraction_apply, inverseMetric_eq_sum b, map_sum]
  simp only [TensorProduct.lift.tmul]

/-- The metric contraction in a basis with the metric dual basis in the first slot:
`g^{ab} h(eₐ, e_b) = ∑ᵢ h(bⁱ, bᵢ)`. -/
lemma metricContraction_eq_sum_dualBasis_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = ∑ i, h (metricForm.dualBasis toBilinForm_nondegenerate b i) (b i) := by
  have hdd : metricForm.dualBasis toBilinForm_nondegenerate
      (metricForm.dualBasis (V := V) toBilinForm_nondegenerate b) = b :=
    LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm b
  rw [metricContraction_eq_sum (metricForm.dualBasis toBilinForm_nondegenerate b), hdd]

/-- The metric contraction does not see the order of the two slots. -/
@[simp]
lemma metricContraction_flip (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h.flip = metricContraction h := by
  rw [metricContraction_eq_sum (Module.finBasis ℝ V),
    metricContraction_eq_sum_dualBasis_left (Module.finBasis ℝ V)]
  rfl

/-- The metric contraction commutes with every linear map of the values. -/
lemma map_metricContraction (f : W →ₗ[ℝ] W') (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    f (metricContraction h) = metricContraction (h.compr₂ f) := by
  rw [metricContraction_apply, metricContraction_apply, TensorProduct.lift_compr₂,
    LinearMap.comp_apply]

/-- The metric contraction commutes with scalars acting on the values. -/
lemma metricContraction_compr₂_smul {S : Type*} [Monoid S] [DistribMulAction S W]
    [SMulCommClass S ℝ W] (c : S) (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction (h.compr₂ (DistribSMul.toLinearMap ℝ W c)) =
      c • metricContraction h :=
  (map_metricContraction (DistribSMul.toLinearMap ℝ W c) h).symm

/-- The metric contraction in an orthogonal basis: `g^{ab} h(eₐ, e_b) = ∑ᵢ ⟪bᵢ, bᵢ⟫⁻¹ h(bᵢ, bᵢ)`.
-/
lemma metricContraction_eq_sum_of_isOrthoᵢ {ι : Type*} [Fintype ι] {b : Basis ι ℝ V}
    (hb : metricForm.IsOrthoᵢ b) (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = ∑ i, (pseudoInner ℝ (b i) (b i))⁻¹ • h (b i) (b i) := by
  classical
  rw [metricContraction_eq_sum b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualBasis_of_inner_eq_zero b (fun i j hij ↦ (metricForm_apply _ _).symm.trans (hb hij)),
    map_smul]

/-- The metric contraction in a pseudo-orthonormal basis, `⟪bᵢ, bⱼ⟫ = εᵢ δᵢⱼ` with `εᵢ = ±1`:
`g^{ab} h(eₐ, e_b) = ∑ᵢ εᵢ h(bᵢ, bᵢ)`. -/
lemma metricContraction_eq_sum_of_isOrthoᵢ_of_abs_eq_one {ι : Type*} [Fintype ι]
    {b : Basis ι ℝ V} (hb : metricForm.IsOrthoᵢ b) (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1)
    (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = ∑ i, pseudoInner ℝ (b i) (b i) • h (b i) (b i) := by
  rw [metricContraction_eq_sum_of_isOrthoᵢ hb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inv_eq_of_mul_eq_one_left (by rw [← sq, ← sq_abs, hn i, one_pow])]

omit [FiniteDimensional ℝ V] in
/-- A linear isometry maps the metric dual basis of `b` to the metric dual basis of its image. -/
lemma dualBasis_map_of_isometry {V' : Type*} [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']
    [PseudoInnerProductSpace ℝ V'] {ι : Type*} [Fintype ι] [DecidableEq ι] (L : V ≃ₗ[ℝ] V')
    (hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v) (b : Basis ι ℝ V) :
    metricForm.dualBasis toBilinForm_nondegenerate (b.map L) =
      (metricForm.dualBasis toBilinForm_nondegenerate b).map L := by
  refine Basis.eq_of_apply_eq fun i ↦
    (metricForm.dualBasis toBilinForm_nondegenerate (b.map L)).ext_elem fun j ↦ ?_
  rw [LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    LinearMap.BilinForm.apply_dualBasis_left, Basis.map_apply, Basis.map_apply, metricForm_apply,
    hL, ← metricForm_apply, LinearMap.BilinForm.apply_dualBasis_left]

@[simp]
lemma metricContraction_zero : metricContraction (0 : V →ₗ[ℝ] V →ₗ[ℝ] W) = 0 :=
  map_zero _

/-- The metric contraction of the metric is the dimension: `g^{ab} g_{ab} = n`. -/
@[simp]
lemma metricContraction_metricForm : metricContraction (metricForm (V := V)) = finrank ℝ V := by
  rw [metricContraction_eq_sum (Module.finBasis ℝ V)]
  simp only [LinearMap.BilinForm.apply_dualBasis_right toBilinForm_nondegenerate toBilinForm_isSymm,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The metric contraction is the contraction by the inverse of `metricForm`, defined over any
field and for any nondegenerate form (`LinearMap.BilinForm.contraction`). -/
lemma metricContraction_eq_contraction (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = metricForm.contraction toBilinForm_nondegenerate h := by
  classical
  rw [metricContraction_eq_sum (Module.finBasis ℝ V),
    LinearMap.BilinForm.contraction_eq_sum _ _ (Module.finBasis ℝ V)]

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The metric dual basis of an orthonormal basis is the basis itself. -/
lemma dualBasis_toBasis_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ V) :
    metricForm.dualBasis toBilinForm_nondegenerate b.toBasis = b.toBasis := by
  have hb (i j : ι) (hij : i ≠ j) : pseudoInner ℝ (b.toBasis i) (b.toBasis j) = 0 := by
    rw [pseudoInner_eq_inner, OrthonormalBasis.coe_toBasis, b.orthonormal.inner_eq_zero hij]
  refine Basis.eq_of_apply_eq fun i ↦ ?_
  rw [dualBasis_of_inner_eq_zero _ hb, pseudoInner_eq_inner, OrthonormalBasis.coe_toBasis,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, inv_one, one_smul]

/-- On a Euclidean space the metric contraction is the sum over any orthonormal basis:
`g^{ab} h(eₐ, e_b) = ∑ᵢ h(bᵢ, bᵢ)`. -/
lemma metricContraction_eq_sum_orthonormalBasis [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (h : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    metricContraction h = ∑ i, h (b i) (b i) := by
  classical
  rw [metricContraction_eq_sum b.toBasis, dualBasis_toBasis_orthonormalBasis,
    OrthonormalBasis.coe_toBasis]

end InnerProductSpace

section Topological

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- For real values the metric contraction is the metric trace. -/
@[simp]
lemma metricContraction_toLinearMap₁₂ (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricContraction h.toLinearMap₁₂ = metricTrace h := by
  classical
  rw [metricContraction_eq_sum (Module.finBasis ℝ V), metricTrace_eq_sum (Module.finBasis ℝ V)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sharpL_coord_eq_dualBasis, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

end Topological

section Continuous

variable {𝕜 E G : Type*} [Semiring 𝕜] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousSMul ℝ E] [PseudoInnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul ℝ G]
  [Module 𝕜 G] [SMulCommClass ℝ 𝕜 G] [SMulCommClass 𝕜 ℝ G] [ContinuousConstSMul 𝕜 G]

variable (𝕜 E G) in
/-- The metric contraction of continuous bilinear maps, `h ↦ g^{ab} h(eₐ, e_b)`, as a continuous
map linear over any scalars `𝕜` acting on the values. -/
noncomputable def metricContractionCLM : (E →L[ℝ] E →L[ℝ] G) →L[𝕜] G where
  toFun h := metricContraction h.toLinearMap₁₂
  map_add' h k := by rw [map_add, map_add]
  map_smul' c h := by
    rw [RingHom.id_apply, ← metricContraction_compr₂_smul]
    rfl
  cont := by
    have hfun : (fun h : E →L[ℝ] E →L[ℝ] G ↦ metricContraction h.toLinearMap₁₂) = fun h ↦
        ∑ i, h (Module.finBasis ℝ E i)
          (metricForm.dualBasis toBilinForm_nondegenerate (Module.finBasis ℝ E) i) := by
      funext h
      rw [metricContraction_eq_sum (Module.finBasis ℝ E)]
      rfl
    rw [hfun]
    exact continuous_finsetSum _ fun i _ ↦
      (continuous_eval_const (metricForm.dualBasis toBilinForm_nondegenerate
        (Module.finBasis ℝ E) i) (F := E →L[ℝ] G)).comp (continuous_eval_const _)

/-- The continuous contraction agrees with algebraic contraction after forgetting continuity. -/
@[simp] lemma metricContractionCLM_apply (h : E →L[ℝ] E →L[ℝ] G) :
    metricContractionCLM 𝕜 E G h = metricContraction h.toLinearMap₁₂ :=
  rfl

/-- The continuous metric contraction in a basis `bᵢ` and its metric dual basis `bⁱ`. -/
lemma metricContractionCLM_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (h : E →L[ℝ] E →L[ℝ] G) :
    metricContractionCLM 𝕜 E G h =
      ∑ i, h (b i) (metricForm.dualBasis toBilinForm_nondegenerate b i) :=
  metricContraction_eq_sum b h.toLinearMap₁₂

/-- Postcomposition with a continuous linear map commutes with contraction. -/
lemma map_metricContractionCLM {H : Type*} [AddCommGroup H] [Module ℝ H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]
    (f : G →L[ℝ] H) (h : E →L[ℝ] E →L[ℝ] G) :
    f (metricContractionCLM ℝ E G h) =
      metricContractionCLM ℝ E H ((f.postcomp E).comp h) :=
  map_metricContraction f.toLinearMap h.toLinearMap₁₂

end Continuous

end PseudoInnerProductSpace
