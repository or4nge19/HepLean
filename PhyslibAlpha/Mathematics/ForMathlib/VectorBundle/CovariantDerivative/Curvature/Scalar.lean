/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Ricci
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Sectional
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Defs

/-!
# Scalar curvature in arbitrary signature

Raising one index of Ricci curvature with the nondegenerate metric gives an endomorphism of the
tangent space; its trace is the scalar curvature `scal = g^{ij} R_{ij}`.

## i. Overview

The pointwise contraction
needs no regularity or positivity of the metric. The curvature of constant curvature `K`,
`R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)`, contracts to `Ric = (n - 1) K g` and `scal = n (n - 1) K` in
dimension `n`, for every connection and every signature.

**Conventions**

Scalar curvature is O'Neill's `S` (Definition 3.53), with his sign, since Ricci curvature is his
(see `CovariantDerivative.curvature` for the conventions).

## ii. Key results

* `CovariantDerivative.scalarCurvature_eq_mul_finrank`: `Ric = c g` gives `scal = c n`.
* `CovariantDerivative.ricci_eq_of_curvatureTensor_eq`,
  `CovariantDerivative.scalarCurvature_eq_of_curvatureTensor_eq`: the curvature of constant
  curvature `K` has `Ric = (n - 1) K g` and `scal = n (n - 1) K`.
* `CovariantDerivative.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero`: flat connections.
* `CovariantDerivative.scalarCurvature_congr`: scalar curvature depends on the connection only
  through its curvature.

## iii. Table of contents

- A. Scalar curvature in arbitrary signature

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Definition 3.53, Corollary 3.43).
-/

/-!
## A. Scalar curvature in arbitrary signature
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]


/-- The Einstein coefficient determines scalar curvature in every signature. -/
lemma scalarCurvature_eq_mul_finrank {x : M} {c : ℝ}
    (hRic : cov.ricci x = c • PseudoInnerProductSpace.pseudoInnerSL) :
    cov.scalarCurvature x = c * Module.finrank ℝ E := by
  have heq : ((PseudoInnerProductSpace.sharpL (TangentSpace I x)) ∘L cov.ricci x).toLinearMap =
      c • LinearMap.id := by
    ext v
    change PseudoInnerProductSpace.sharpL (TangentSpace I x) (cov.ricci x v) = c • v
    rw [hRic]
    change PseudoInnerProductSpace.sharpL (TangentSpace I x)
      (c • PseudoInnerProductSpace.pseudoInnerSL v) = c • v
    rw [map_smul]
    exact congrArg (c • ·) (PseudoInnerProductSpace.sharpL_pseudoInnerSL v)
  rw [scalarCurvature, heq, map_smul, LinearMap.trace_id]
  rfl

variable {cov}

/-- The curvature `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` contracts to `Ric = (n - 1) K g`, for every
connection and every signature. -/
lemma ricci_eq_of_curvatureTensor_eq {x : M} {K : ℝ}
    (h : ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = K • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v)) :
    cov.ricci x = (K * ((Module.finrank ℝ E : ℝ) - 1)) • PseudoInnerProductSpace.pseudoInnerSL := by
  ext u v
  have heq : (show TangentSpace I x →ₗ[ℝ] TangentSpace I x from
      { toFun := fun w ↦ cov.curvatureTensor x w u v
        map_add' := fun a b ↦ by simp
        map_smul' := fun a b ↦ by simp }) =
      (K * pseudoInner ℝ u v) • LinearMap.id -
        K • (PseudoInnerProductSpace.pseudoInnerSL v).toLinearMap.smulRight u := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      PseudoInnerProductSpace.pseudoInnerSL_apply, h w u v, real_pseudoInner_comm v w,
      smul_sub, smul_smul]
  calc
    _ = LinearMap.trace ℝ (TangentSpace I x)
        ((K * pseudoInner ℝ u v) • LinearMap.id -
          K • (PseudoInnerProductSpace.pseudoInnerSL v).toLinearMap.smulRight u) := by
      simpa only [ricci_apply] using!
        congrArg (LinearMap.trace ℝ (TangentSpace I x)) heq
    _ = _ := by
      rw [map_sub, map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight]
      simp only [smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
      simp only [PseudoInnerProductSpace.pseudoInnerSL_apply, real_pseudoInner_comm u v]
      rw [PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) u v]
      rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]
      ring

/-- The curvature `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` has scalar curvature `n (n - 1) K` in
dimension `n`. -/
lemma scalarCurvature_eq_of_curvatureTensor_eq {x : M} {K : ℝ}
    (h : ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = K • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v)) :
    cov.scalarCurvature x = K * Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) := by
  rw [cov.scalarCurvature_eq_mul_finrank (ricci_eq_of_curvatureTensor_eq h)]
  ring

variable (cov)

/-- Flat curvature has zero scalar curvature, including indefinite metrics. -/
lemma scalarCurvature_eq_zero_of_curvatureTensor_eq_zero {x : M}
    (hR : cov.curvatureTensor x = 0) : cov.scalarCurvature x = 0 := by
  simp [scalarCurvature, cov.ricci_eq_zero_of_curvatureTensor_eq_zero hR]

variable {cov} in
/-- Scalar curvature depends on the connection only through its curvature tensor. -/
lemma scalarCurvature_congr {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' 1] (hR : cov.curvatureTensor = cov'.curvatureTensor) :
    cov.scalarCurvature = cov'.scalarCurvature := by
  funext x
  rw [scalarCurvature, scalarCurvature, ricci_congr hR]

end CovariantDerivative
