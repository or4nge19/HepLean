/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Defs

/-!
# Sectional curvature and constant curvature

For a connection on the tangent bundle of a manifold whose tangent spaces carry nondegenerate
metrics of any signature, the sectional curvature of two tangent vectors is
`K(v, w) = ⟪R(v, w)w, v⟫ / Q(v, w)`, with `Q(v, w) = ⟪v, v⟫⟪w, w⟫ - ⟪v, w⟫²`.

## i. Overview

The denominator is
nonzero exactly when `v, w` span a nondegenerate plane (O'Neill, Lemma 2.19); on a degenerate
pair `K(v, w)` takes the junk value `0`. For a metric connection it depends only on the plane.

Constant curvature `K` (`CovariantDerivative.HasConstantCurvatureAt`) means that every
nondegenerate plane has sectional curvature `K`. Every connection whose curvature has the form
`R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` has it; for a torsion-free metric connection that formula is
equivalent to it
(`CovariantDerivative.IsPseudoMetricCompatible.hasConstantCurvatureAt_iff_curvatureTensor_eq`).

**Conventions**

With `R = -R^{O'Neill}` (see `CovariantDerivative.curvature`),
`⟪R(v, w)w, v⟫ = ⟪R^{O'Neill}_{vw} v, w⟫`: this is O'Neill's sectional curvature (Lemma 3.39),
with his sign, and the formula above is his Corollary 3.43 with the sign of `R` changed.

## ii. Key results

* `CovariantDerivative.hasConstantCurvatureAt_of_curvatureTensor_eq`: the curvature formula of
  constant curvature `K` gives sectional curvature `K` on every nondegenerate plane, for any
  connection.
* `CovariantDerivative.IsPseudoMetricCompatible.inner_curvatureTensor_smul_add_smul`,
  `CovariantDerivative.IsPseudoMetricCompatible.sectionalCurvature_smul_add_smul`: sectional
  curvature depends only on the plane (O'Neill, Lemma 3.39).

## iii. Table of contents

- A. Sectional curvature and constant curvature

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Lemma 3.39, Corollary 3.43).
-/

/-!
## A. Sectional curvature and constant curvature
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
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {K : ℝ} {x : M}

lemma sectionalCurvature_def (v w : TangentSpace I x) :
    cov.sectionalCurvature x v w = pseudoInner ℝ (cov.curvatureTensor x v w w) v /
      (pseudoInner ℝ v v * pseudoInner ℝ w w - pseudoInner ℝ v w ^ 2) :=
  rfl

lemma hasConstantCurvatureAt_iff :
    cov.HasConstantCurvatureAt K x ↔ ∀ v w : TangentSpace I x,
      pseudoInner ℝ v v * pseudoInner ℝ w w - pseudoInner ℝ v w ^ 2 ≠ 0 →
        cov.sectionalCurvature x v w = K :=
  Iff.rfl

lemma hasConstantCurvature_iff :
    cov.HasConstantCurvature K ↔ ∀ x, cov.HasConstantCurvatureAt K x :=
  Iff.rfl

lemma HasConstantCurvature.hasConstantCurvatureAt (h : cov.HasConstantCurvature K) (x : M) :
    cov.HasConstantCurvatureAt K x :=
  h x

/-- The numerator of the sectional curvature of the curvature `K (⟪v, w⟫ u - ⟪u, w⟫ v)` is
`K Q(v, w)`. -/
lemma inner_curvatureTensor_apply_self_of_curvatureTensor_eq
    (hR : ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = K • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v))
    (v w : TangentSpace I x) :
    pseudoInner ℝ (cov.curvatureTensor x v w w) v =
      K * (pseudoInner ℝ v v * pseudoInner ℝ w w - pseudoInner ℝ v w ^ 2) := by
  rw [hR v w w]
  simp only [pseudoInner_sub_left,
    real_pseudoInner_smul_left]
  rw [real_pseudoInner_comm v w]
  ring

/-- The curvature `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` has constant curvature `K`: sectional
curvature `K` on every nondegenerate plane, for any connection. -/
lemma hasConstantCurvatureAt_of_curvatureTensor_eq
    (hR : ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = K • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v)) :
    cov.HasConstantCurvatureAt K x := fun v w hvw ↦ by
  rw [sectionalCurvature, inner_curvatureTensor_apply_self_of_curvatureTensor_eq hR,
    mul_div_cancel_right₀ K hvw]

section Metric

variable [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- The sectional numerator scales by the square of the determinant under a change of basis of
the plane: `⟪R(a v + b w, c v + d w)(c v + d w), a v + b w⟫ = (a d - b c)² ⟪R(v, w)w, v⟫`. Only
alternation and the skew-adjointness of a metric connection's curvature are used. -/
lemma IsPseudoMetricCompatible.inner_curvatureTensor_smul_add_smul
    (hcov : cov.IsPseudoMetricCompatible)
    (x : M) (a b c d : ℝ) (v w : TangentSpace I x) :
    pseudoInner ℝ (cov.curvatureTensor x (a • v + b • w) (c • v + d • w) (c • v + d • w))
        (a • v + b • w) =
      (a * d - b * c) ^ 2 * pseudoInner ℝ (cov.curvatureTensor x v w w) v := by
  have hwv : cov.curvatureTensor x w v = -cov.curvatureTensor x v w :=
    cov.curvatureTensor_swap x w v
  have hR : cov.curvatureTensor x (a • v + b • w) (c • v + d • w) =
      (a * d - b * c) • cov.curvatureTensor x v w := by
    simp only [map_add, map_smul, add_apply, smul_apply, cov.curvatureTensor_self, hwv,
      smul_zero, zero_add, add_zero, smul_neg]
    module
  have s1 : pseudoInner ℝ (cov.curvatureTensor x v w v) v = 0 := by
    have h := hcov.inner_curvatureTensor x v w v v
    rw [real_pseudoInner_comm (cov.curvatureTensor x v w v) v] at h
    linarith
  have s2 : pseudoInner ℝ (cov.curvatureTensor x v w w) w = 0 := by
    have h := hcov.inner_curvatureTensor x v w w w
    rw [real_pseudoInner_comm (cov.curvatureTensor x v w w) w] at h
    linarith
  have s3 : pseudoInner ℝ (cov.curvatureTensor x v w v) w =
      -pseudoInner ℝ (cov.curvatureTensor x v w w) v := by
    rw [hcov.inner_curvatureTensor x v w v w, real_pseudoInner_comm _ v]
  rw [hR]
  simp only [smul_apply, map_add, map_smul, pseudoInner_add_left,
    pseudoInner_add_right, pseudoInner_smul_right,
    real_pseudoInner_smul_left, s1, s2, s3]
  ring

/-- Sectional curvature depends only on the plane (O'Neill, Lemma 3.39): replacing `v, w` by
`a v + b w, c v + d w` with `a d - b c ≠ 0` does not change it, for a metric connection in every
signature. Numerator and `Q` both scale by `(a d - b c)²`, so this holds on degenerate planes as
well, where both sides are the junk value `0`. -/
lemma IsPseudoMetricCompatible.sectionalCurvature_smul_add_smul
    (hcov : cov.IsPseudoMetricCompatible)
    (x : M) {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) (v w : TangentSpace I x) :
    cov.sectionalCurvature x (a • v + b • w) (c • v + d • w) = cov.sectionalCurvature x v w := by
  have hQ : pseudoInner ℝ (a • v + b • w) (a • v + b • w) *
    pseudoInner ℝ (c • v + d • w) (c • v + d • w) -
        pseudoInner ℝ (a • v + b • w) (c • v + d • w) ^ 2 =
      (a * d - b * c) ^ 2 * (pseudoInner ℝ v v * pseudoInner ℝ w w - pseudoInner ℝ v w ^ 2) := by
    simp only [pseudoInner_add_left, pseudoInner_add_right,
      pseudoInner_smul_right, real_pseudoInner_smul_left]
    rw [real_pseudoInner_comm v w]
    ring
  rw [sectionalCurvature, sectionalCurvature, hcov.inner_curvatureTensor_smul_add_smul, hQ,
    mul_div_mul_left _ _ (pow_ne_zero 2 hdet)]

end Metric

end CovariantDerivative
