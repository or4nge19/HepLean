/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.AlgebraicCurvature
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricContraction
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Symmetries
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# The Weyl decomposition of the curvature of a metric connection

At each point the curvature tensor of a connection on `TM`, read as the `(1, 3)`-tensor
`u v w ↦ R(u, v)w` of linear maps, has the connection's Ricci curvature as its Ricci form, and for
a pseudo-Riemannian metric its scalar curvature as its scalar curvature against `metricForm`.

## i. Overview

So the
algebra of `LinearMap.BilinForm.weyl` applies: away from dimension two the Weyl part of the
curvature of every connection is Ricci-flat; for a torsion-free metric connection the curvature
is an algebraic curvature tensor; and in dimension three, for every metric connection, the Ricci
curvature determines the curvature tensor,
`⟪R(u, v)w, z⟫ = P(v, w)⟪u, z⟫ + P(u, z)⟪v, w⟫ - P(v, z)⟪u, w⟫ - P(u, w)⟪v, z⟫` with
`P = Ric - (scal / 4) g`. The Levi-Civita connection `pseudoLeviCivitaConnection` of a metric, and
every other Levi-Civita connection, is a torsion-free metric connection.

**Implementation notes**

The `(1, 3)`-tensor is `(cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)`,
the curvature tensor with its continuous maps forgotten; no second curvature encoding is
introduced. Every signature is allowed; the connection is `C¹` on a `C²` manifold with corners,
with a `C²` metric where skewness is used and a `C³` manifold where symmetry by pairs is. Besse's
dimension-three reconstruction (Riemannian, smooth, Levi-Civita) is beaten in signature,
regularity and torsion: it holds for every metric connection.

## ii. Key results

* `CovariantDerivative.toLinearMap₁₂_ricci`: the Ricci curvature is the Ricci form of the
  curvature tensor, for every connection.
* `CovariantDerivative.scalarCurvature_eq`: the scalar curvature is the scalar curvature of the
  curvature tensor against the metric.
* `CovariantDerivative.IsPseudoMetricCompatible.isAlgebraicCurvature_curvatureTensor`: the
  curvature of a torsion-free metric connection is an algebraic curvature tensor.
* `CovariantDerivative.ricci_weyl_curvatureTensor`: the Weyl part of the curvature of every
  connection is Ricci-flat in every dimension but two.
* `CovariantDerivative.IsPseudoMetricCompatible.inner_curvatureTensor_eq_of_finrank_eq_three`: in
  dimension three the Ricci curvature of a metric connection determines its curvature tensor.

## iii. Table of contents

- A. The Weyl decomposition of the curvature of a metric connection

## iv. References

* Arthur L. Besse, *Einstein Manifolds*, Springer (1987), Chapter 1, §G.
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 3.36, Definition 3.51 and Lemma 3.52.
-/

/-!
## A. The Weyl decomposition of the curvature of a metric connection
-/

public section

open Bundle Module PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace CovariantDerivative

section Ricci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The Ricci curvature is the Ricci form `LinearMap.ricci` of the curvature tensor, for every
connection. -/
lemma toLinearMap₁₂_ricci (x : M) :
    (cov.ricci x).toLinearMap₁₂ =
      LinearMap.ricci
        ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) :=
  rfl

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The scalar curvature is the scalar curvature of the curvature tensor against the metric. -/
lemma scalarCurvature_eq (x : M) :
    cov.scalarCurvature x = metricForm.scalarCurvature toBilinForm_nondegenerate
      ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) := by
  rw [LinearMap.BilinForm.scalarCurvature_apply, ← toLinearMap₁₂_ricci,
    ← metricContraction_eq_contraction, metricContraction_toLinearMap₁₂]
  rfl

/-- **The Weyl part of the curvature is Ricci-flat**, for every connection on `TM`, in every
signature and every dimension other than two. -/
lemma ricci_weyl_curvatureTensor (hn : finrank ℝ E ≠ 2) (x : M) :
    LinearMap.ricci (metricForm.weyl toBilinForm_nondegenerate
      ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ))) = 0 := by
  rcases le_or_gt (finrank ℝ E) 1 with h1 | h1
  · rw [LinearMap.BilinForm.eq_zero_of_apply_self_of_finrank_le_one
      (T := (cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ))
      (fun u ↦ by ext w; simp [cov.curvatureTensor_self]) h1, map_zero, map_zero]
  · refine LinearMap.BilinForm.ricci_weyl _ toBilinForm_isSymm ?_ ?_ _
    · exact sub_ne_zero.mpr (by exact_mod_cast hn)
    · have h1' : (1 : ℝ) < finrank ℝ E := by exact_mod_cast h1
      exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr h1'.ne')

end Ricci

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- **In dimension three the Ricci curvature determines the curvature tensor**: for a metric
connection, torsion-free or not, in every signature,
`⟪R(u, v)w, z⟫ = P(v, w)⟪u, z⟫ + P(u, z)⟪v, w⟫ - P(v, z)⟪u, w⟫ - P(u, w)⟪v, z⟫` with
`P = Ric - (scal / 4) g`, its Schouten form; the Weyl part vanishes. -/
lemma IsPseudoMetricCompatible.inner_curvatureTensor_eq_of_finrank_eq_three
    (hcov : cov.IsPseudoMetricCompatible) (hn : finrank ℝ E = 3) (x : M)
    (u v w z : TangentSpace I x) :
    pseudoInner ℝ (cov.curvatureTensor x u v w) z =
      (cov.ricci x v w - cov.scalarCurvature x / 4 * pseudoInner ℝ v w) * pseudoInner ℝ u z +
        (cov.ricci x u z - cov.scalarCurvature x / 4 * pseudoInner ℝ u z) * pseudoInner ℝ v w -
        (cov.ricci x v z - cov.scalarCurvature x / 4 * pseudoInner ℝ v z) * pseudoInner ℝ u w -
        (cov.ricci x u w - cov.scalarCurvature x / 4 * pseudoInner ℝ u w) * pseudoInner ℝ v z := by
  have hT := LinearMap.BilinForm.eq_kulkarniNomizu_schouten_of_finrank_eq_three
    (toBilinForm_nondegenerate (E := TangentSpace I x)) (toBilinForm_isSymm (E := TangentSpace I x))
    two_ne_zero hn
    (T := (cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ))
    (fun a ↦ by ext b; simp [cov.curvatureTensor_self])
    (fun a b c d ↦ by
      rw [metricForm_apply, metricForm_apply, real_pseudoInner_comm d]
      exact hcov.inner_curvatureTensor x a b d c)
  have hfin : (finrank ℝ (TangentSpace I x) : ℝ) = 3 := by exact_mod_cast hn
  have hR (a b c : TangentSpace I x) : ((cov.curvatureTensor x).toLinearMap₁₂.compr₂
      (ContinuousLinearMap.coeLM ℝ)) a b c = cov.curvatureTensor x a b c := rfl
  have hr (a b : TangentSpace I x) : (cov.ricci x).toLinearMap₁₂ a b = cov.ricci x a b := rfl
  have h := congrArg (fun T ↦ metricForm (V := TangentSpace I x) (T u v w) z) hT
  simp only [LinearMap.BilinForm.apply_kulkarniNomizu_apply, LinearMap.BilinForm.schouten_apply,
    ← scalarCurvature_eq, ← toLinearMap₁₂_ricci, hfin, hR, hr, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul, metricForm_apply] at h
  rw [h]
  ring

end Metric

section LeviCivita

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The curvature of a torsion-free metric connection is an algebraic curvature tensor for the
metric (O'Neill, Proposition 3.36). -/
lemma IsPseudoMetricCompatible.isAlgebraicCurvature_curvatureTensor
    (hcov : cov.IsPseudoMetricCompatible) (ht : cov.torsion = 0) (x : M) :
    metricForm.IsAlgebraicCurvature
      ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) where
  apply_self u := by
    ext w
    simp [cov.curvatureTensor_self]
  pair_swap u v w z := hcov.inner_curvatureTensor_pair_swap ht x u v w z
  bianchi u v w := by
    simpa using cov.curvatureTensor_firstBianchi ht x u v w

end LeviCivita

end CovariantDerivative
