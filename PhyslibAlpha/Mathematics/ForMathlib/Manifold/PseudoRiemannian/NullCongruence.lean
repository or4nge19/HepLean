/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Raychaudhuri
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.VectorValued
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Matrix.Optical

/-!
# The null Raychaudhuri equation

Let `X` be an affinely parametrized null geodesic field (`∇_X X = 0` and `⟪X, X⟫ = 0` near `x`)
of a metric connection whose torsion vanishes at `x`.

## i. Overview

In a frame adapted to `X`, the matrix of
`∇X` has a zero generator column (`∇_X X = 0`) and a zero transverse row (`∇X` takes values in
`Xᗮ`), so the expansion `θ = div X` and the trace of `(∇X)²` are those of its screen block. This
gives the null Raychaudhuri equation `X θ = -θ² / n - tr σ² - Ric(X, X)`, with `σ` the trace-free
screen block and `n` the screen dimension. In an orthonormal screen frame the symmetric part of
`σ` is the shear and its antisymmetric part the twist.

**Implementation notes**

An adapted frame is a basis indexed by `Option (Option ι)`: `none` is the generator `X x`,
`some none` the transverse direction, whose coordinate is `-⟪X x, ·⟫`, and `some (some i)` the
screen. The frame-free form, on the quotient `Xᗮ / ℝ X`, is
`CovariantDerivative.raychaudhuri_nullScreen`. Hawking and Ellis state the equation for a
Lorentzian metric of dimension four; here the metric is `C¹`, the signature and the screen
dimension are arbitrary, and the torsion is asked to vanish only at the point.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.inner_cov_eq_zero_of_null`: the covariant derivative
  of a null field lies in its orthogonal hyperplane.
* `CovariantDerivative.raychaudhuri_null`: the **null Raychaudhuri equation**.
* `CovariantDerivative.raychaudhuri_null_shear_twist`: the same equation with the symmetric and
  antisymmetric parts of the trace-free optical matrix.

## iii. Table of contents

- A. The null Raychaudhuri equation

## iv. References

* S. W. Hawking, G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University
  Press (1973).
-/

/-!
## A. The null Raychaudhuri equation
-/

public section

open Bundle FiberBundle Filter Module
open scoped Manifold ContDiff Topology Matrix

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
  {X : Π x : M, TangentSpace I x} {x : M}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative cov 1] in
/-- A null field has covariant derivative in its orthogonal hyperplane. -/
lemma IsPseudoMetricCompatible.inner_cov_eq_zero_of_null (hm : cov.IsPseudoMetricCompatible)
    (hX : MDiffAt (T% X) x) (hnull : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (X y) (X y) = 0)
    (v : TangentSpace I x) : pseudoInner ℝ (X x) (cov X x v) = 0 := by
  have h := hm.mvfderiv_inner_eq (extend E v) hX hX
  change mvfderiv I (fun y ↦ pseudoInner ℝ (X y) (X y)) x _ =
    pseudoInner ℝ _ (X x) + pseudoInner ℝ (X x) _ at h
  have he : (fun y ↦ pseudoInner ℝ (X y) (X y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := hnull
  simp only [he.mvfderiv_eq, mvfderiv_const, zero_apply, extend_apply_self] at h
  rw [real_pseudoInner_comm (X x) _] at h
  linarith

/-- **Null Raychaudhuri equation** in a screen of any finite dimension. The inner product
with the generator reads the negative transverse null coordinate. The quotient matrix acts
on the screen in the remaining coordinates. The identity also retains twist when the optical
matrix is asymmetric, in which case its trace-free quadratic trace may be negative. For an
empty screen (`card ι = 0`) the term `θ² / card ι` is Lean's junk value `θ² / 0 = 0`; the identity
then holds because `θ` is the trace of an empty matrix. -/
lemma raychaudhuri_null (hm : cov.IsPseudoMetricCompatible) (ht : cov.torsion x = 0)
    (hX : CMDiffAt 2 (T% X) x) (hgeo : ∀ᶠ y in 𝓝 x, cov X y (X y) = 0)
    (hnull : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (X y) (X y) = 0)
    (b : Basis (Option (Option ι)) ℝ (TangentSpace I x)) (hℓ : b none = X x)
    (hn : ∀ v, b.repr v (some none) = -pseudoInner ℝ (X x) v) :
    let B := (LinearMap.toMatrix b b (cov X x).toLinearMap).screenBlock
    cov.divergence X x = B.trace ∧
      mvfderiv I (cov.divergence X) x (X x) =
        -(cov.divergence X x ^ 2) / Fintype.card ι -
          (B.traceFreePart ^ 2).trace - cov.ricci x (X x) (X x) := by
  let A := LinearMap.toMatrix b b (cov X x).toLinearMap
  have hc (i) : A i none = 0 := by
    simp [A, LinearMap.toMatrix_apply, hℓ, hgeo.self_of_nhds]
  have hr (j) : A (some none) j = 0 := by
    simp [A, LinearMap.toMatrix_apply, hn,
      hm.inner_cov_eq_zero_of_null (hX.mdifferentiableAt two_ne_zero) hnull]
  have hθ : cov.divergence X x = A.screenBlock.trace := by
    rw [divergence_apply, LinearMap.trace_eq_matrix_trace ℝ b]
    exact A.trace_eq_trace_screenBlock (hc _) (hr _)
  refine ⟨hθ, ?_⟩
  rw [cov.mvfderiv_divergence_self_of_geodesic ht hX hgeo,
    LinearMap.trace_eq_matrix_trace ℝ b, sq ((cov X x).toLinearMap), LinearMap.toMatrix_mul,
    ← sq, A.trace_sq_eq_trace_screenBlock_sq hc hr, A.screenBlock.trace_sq_eq_trace_sq_div_add, hθ]
  ring

/-- Raychaudhuri with the separate squared norms of the symmetric and antisymmetric parts of
the trace-free optical matrix. These are the geometric shear and twist only when the screen
vectors `b (some (some i))` are orthonormal; in a general screen basis they are just the two parts
of the matrix, and only their difference, the quadratic trace, is frame-independent. -/
lemma raychaudhuri_null_shear_twist (hm : cov.IsPseudoMetricCompatible) (ht : cov.torsion x = 0)
    (hX : CMDiffAt 2 (T% X) x) (hgeo : ∀ᶠ y in 𝓝 x, cov X y (X y) = 0)
    (hnull : ∀ᶠ y in 𝓝 x, pseudoInner ℝ (X y) (X y) = 0)
    (b : Basis (Option (Option ι)) ℝ (TangentSpace I x)) (hℓ : b none = X x)
    (hn : ∀ v, b.repr v (some none) = -pseudoInner ℝ (X x) v) :
    let B := (LinearMap.toMatrix b b (cov X x).toLinearMap).screenBlock.traceFreePart
    let σ : Matrix ι ι ℝ := selfAdjointPart ℝ B
    let twist : Matrix ι ι ℝ := skewAdjointPart ℝ B
    mvfderiv I (cov.divergence X) x (X x) =
      -(cov.divergence X x ^ 2) / Fintype.card ι - (σᵀ * σ).trace +
        (twistᵀ * twist).trace - cov.ricci x (X x) (X x) := by
  intro B σ twist
  rw [(cov.raychaudhuri_null hm ht hX hgeo hnull b hℓ hn).2,
    Matrix.trace_sq_eq_selfAdjointPart_sub_skewAdjointPart]
  dsimp only [B, σ, twist]
  ring

end CovariantDerivative
