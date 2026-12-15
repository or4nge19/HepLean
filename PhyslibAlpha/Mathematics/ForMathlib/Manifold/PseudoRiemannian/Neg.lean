/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Einstein
public import PhyslibAlpha.Mathematics.Geometry.Lorentzian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Rescale

/-!
# Rescaled and negated metrics

A nonzero constant multiple `c g` of a pseudo-Riemannian metric has the same Levi-Civita
connection, by uniqueness: metric compatibility is invariant and torsion does not involve the
metric.

## i. Overview

Ricci depends only on the connection, scalar curvature is divided by `c`, and so the
Einstein tensor is invariant. The cosmological term `Λ (c g)` is `(c Λ) g`.

For `c = -1` this is the bridge between the `(+, -, …, -)` convention of `IsLorentzian`
(coindex one) and O'Neill's `(-, +, …, +)` convention (index one): negation exchanges index and
coindex, `G(-g) = G(g)`, and `G + Λ (-g) = κ T` is `G - Λ g = κ T`. The same definitions serve
both conventions.

The fibrewise linear algebra, `PseudoInnerProductSpace.rescale c` and
`PseudoInnerProductSpace.neg` with their pairings, musical maps, traces and inertia indices, is in
`InnerProductSpace/Pseudo/Rescale.lean`.

* `PseudoRiemannian.rescaleMetric`, `PseudoRiemannian.negMetric`: the metrics `c g` and `-g`.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`.

## ii. Key results

* `PseudoRiemannian.index_negMetric`, `coindex_negMetric`, `isLorentzian_negMetric_iff`: the two
  Lorentzian conventions.
* `PseudoRiemannian.isContMDiffPseudoRiemannianBundle_rescaleMetric`: `c g` is as smooth as `g`
  (an instance).
* `CovariantDerivative.isPseudoMetricCompatible_rescaleMetric_iff`,
  `isPseudoLeviCivitaConnection_rescaleMetric_iff`,
  `pseudoLeviCivitaConnection_rescaleMetric_apply`, `pseudoLeviCivitaConnection_negMetric_apply`,
  `isPseudoLeviCivitaConnection_negMetric_iff`: one Levi-Civita connection.
* `CovariantDerivative.scalarCurvature_rescaleMetric`, `scalarCurvature_negMetric`:
  `scal ↦ scal / c`.
* `CovariantDerivative.einsteinTensor_rescaleMetric`, `einsteinTensor_negMetric`: `G` is
  invariant.
* `CovariantDerivative.smul_pseudoInnerSL_rescaleMetric`: `Λ (c g) = (c Λ) g`.

The transformation of Einstein's equation of the metric,
`PseudoRiemannian.satisfiesEinstein_rescaleMetric_iff` and
`PseudoRiemannian.satisfiesEinstein_negMetric_iff`, is in
`PseudoRiemannian/EinsteinLeviCivita.lean`.

## iii. Table of contents

- A. Rescaled and negated metrics

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 3.63, Lemma 3.64 and Remark 3.65 (homotheties).
-/

/-!
## A. Rescaled and negated metrics
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

@[expose] public section

variable (I M) in
/-- The rescaled metric `c g`, `c ≠ 0`, as a family of fibrewise pseudo-inner products. -/
@[reducible] noncomputable def rescaleMetric (c : ℝ) [NeZero c] :
    ∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x) :=
  fun _ ↦ PseudoInnerProductSpace.rescale c

variable (I M) in
/-- The negated metric `-g`, which exchanges the `(-, +, …, +)` and `(+, -, …, -)`
conventions. -/
@[reducible] noncomputable def negMetric : ∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x) :=
  rescaleMetric I M (-1)

end

/-- The negated metric has index the coindex of the metric. -/
lemma index_negMetric (x : M) :
    (letI := negMetric I M; index I x) = coindex I x := by
  have h := PseudoInnerProductSpace.toQuadraticForm_rescale (V := TangentSpace I x) (-1)
  have hneg : ((-1 : ℝ) • PseudoInnerProductSpace.toQuadraticForm (TangentSpace I x)) =
      -PseudoInnerProductSpace.toQuadraticForm (TangentSpace I x) :=
    QuadraticMap.ext fun v ↦ by simp
  exact (congrArg sigNeg (h.trans hneg)).trans sigNeg_neg

/-- The negated metric has coindex the index of the metric. -/
lemma coindex_negMetric (x : M) :
    (letI := negMetric I M; coindex I x) = index I x := by
  have h := PseudoInnerProductSpace.toQuadraticForm_rescale (V := TangentSpace I x) (-1)
  have hneg : ((-1 : ℝ) • PseudoInnerProductSpace.toQuadraticForm (TangentSpace I x)) =
      -PseudoInnerProductSpace.toQuadraticForm (TangentSpace I x) :=
    QuadraticMap.ext fun v ↦ by simp
  exact (congrArg sigPos (h.trans hneg)).trans sigPos_neg

/-- The two Lorentzian conventions agree: `-g` is Lorentzian, of coindex one, exactly when `g`
has index one, the `(-, +, …, +)` convention of O'Neill. -/
lemma isLorentzian_negMetric_iff :
    (letI := negMetric I M; IsLorentzian I M) ↔ ∀ x : M, index I x = 1 := by
  constructor
  · intro h x
    rw [← coindex_negMetric]
    exact h.1 x
  · intro h
    have h' : ∀ x : M, (letI := negMetric I M; coindex I x) = 1 :=
      fun x ↦ (coindex_negMetric x).trans (h x)
    let _ := negMetric I M
    exact ⟨h'⟩

/-- Rescaling a `C^n` metric by a nonzero constant gives a `C^n` metric. -/
instance isContMDiffPseudoRiemannianBundle_rescaleMetric [IsManifold I 1 M] {n : ℕ∞ω}
    [h : IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)]
    (c : ℝ) [NeZero c] :
    letI := rescaleMetric I M c
    IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _) := by
  obtain ⟨g, hg, hgi⟩ := h.exists_contMDiff
  have hgi' : ∀ (x : M) (v w : TangentSpace I x),
      (letI := rescaleMetric I M c; pseudoInner ℝ v w) = (c • g) x v w :=
    fun x v w ↦ congrArg (c * ·) (hgi x v w)
  let _ := rescaleMetric I M c
  exact ⟨c • g, hg.const_smul_section, hgi'⟩

end PseudoRiemannian

namespace CovariantDerivative

open PseudoRiemannian

section Compatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (c : ℝ) [NeZero c]

/-- Metric compatibility is invariant under constant rescaling of the metric. -/
lemma isPseudoMetricCompatible_rescaleMetric_iff :
    (letI := rescaleMetric I M c; cov.IsPseudoMetricCompatible) ↔ cov.IsPseudoMetricCompatible := by
  have h₁ := (letI := rescaleMetric I M c; isPseudoMetricCompatible_iff (I := I) cov)
  rw [h₁, isPseudoMetricCompatible_iff]
  have key : ∀ {x : M} {X σ τ : Π y : M, TangentSpace I y},
      MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      mvfderiv I (fun y ↦ (letI := rescaleMetric I M c; pseudoInner ℝ (σ y) (τ y))) x (X x) =
        c * mvfderiv I (fun y ↦ pseudoInner ℝ (σ y) (τ y)) x (X x) := by
    intro x X σ τ hσ hτ
    have h := const_smul_mfderiv (hσ.pseudoInner_bundle hτ) c
    exact congrArg (fun L ↦ L (X x)) h
  constructor
  · intro h x X σ τ hX hσ hτ
    have e := h hX hσ hτ
    rw [key hσ hτ] at e
    change c * _ = c * _ + c * _ at e
    rw [← mul_add] at e
    exact mul_left_cancel₀ (NeZero.ne c) e
  · intro h x X σ τ hX hσ hτ
    rw [key hσ hτ]
    change c * _ = c * _ + c * _
    rw [← mul_add, h hX hσ hτ]
    rfl

/-- The Levi-Civita property is invariant under constant rescaling, since torsion does not
involve the metric (O'Neill, Lemma 3.64). -/
@[simp]
lemma isPseudoLeviCivitaConnection_rescaleMetric_iff :
    (letI := rescaleMetric I M c; cov.IsPseudoLeviCivitaConnection) ↔
      cov.IsPseudoLeviCivitaConnection := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(cov.isPseudoMetricCompatible_rescaleMetric_iff c).1 h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    have h₃ := (cov.isPseudoMetricCompatible_rescaleMetric_iff c).2 h₁
    let _ := rescaleMetric I M c
    exact ⟨h₃, h₂⟩

/-- The Levi-Civita connection of `c g` is that of `g`, on differentiable fields. -/
lemma pseudoLeviCivitaConnection_rescaleMetric_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (letI := rescaleMetric I M c; pseudoLeviCivitaConnection I M) Y x v =
      pseudoLeviCivitaConnection I M Y x v := by
  have h₁ : (letI := rescaleMetric I M c;
    (pseudoLeviCivitaConnection I M).IsPseudoLeviCivitaConnection) :=
    (letI := rescaleMetric I M c; isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I)
  exact ((isPseudoLeviCivitaConnection_rescaleMetric_iff _ c).1 h₁).uniqueness I
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) hY v

/-- The Levi-Civita connection of `-g` is that of `g`, on differentiable fields: the two
signature conventions have the same connection. -/
lemma pseudoLeviCivitaConnection_negMetric_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (letI := negMetric I M; pseudoLeviCivitaConnection I M) Y x v =
      pseudoLeviCivitaConnection I M Y x v :=
  pseudoLeviCivitaConnection_rescaleMetric_apply (-1) hY v

/-- A connection is Levi-Civita for `-g` exactly when it is Levi-Civita for `g`. -/
lemma isPseudoLeviCivitaConnection_negMetric_iff :
    (letI := negMetric I M; cov.IsPseudoLeviCivitaConnection) ↔ cov.IsPseudoLeviCivitaConnection :=
  cov.isPseudoLeviCivitaConnection_rescaleMetric_iff (-1)

end Compatibility

section Einstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1] (c : ℝ) [NeZero c]

/-- Ricci does not see the metric, so the scalar curvature of `c g` is `c⁻¹` times that of `g`
(O'Neill, Remark 3.65). -/
lemma scalarCurvature_rescaleMetric (x : M) :
    (letI := rescaleMetric I M c; cov.scalarCurvature x) = c⁻¹ * cov.scalarCurvature x :=
  PseudoInnerProductSpace.metricTrace_rescale c (cov.ricci x)

/-- The Einstein tensor is invariant under constant rescaling of the metric. -/
lemma einsteinTensor_rescaleMetric (x : M) :
    (letI := rescaleMetric I M c; cov.einsteinTensor x) = cov.einsteinTensor x := by
  ext u v
  have h₁ := (letI := rescaleMetric I M c; einsteinTensor_apply (cov := cov) x u v)
  rw [h₁, scalarCurvature_rescaleMetric, PseudoInnerProductSpace.pseudoInner_rescale,
    einsteinTensor_apply]
  have hc : c ≠ 0 := NeZero.ne c
  field_simp

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I] in
/-- The term `Λ (c g)` is `(c Λ) g`. -/
lemma smul_pseudoInnerSL_rescaleMetric (Λ : ℝ) (x : M) :
    (letI := rescaleMetric I M c;
      (Λ • PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        ℝ)) =
      ((c * Λ) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  ext u v
  have h₁ := (letI := rescaleMetric I M c;
    PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) u v)
  have h₂ := PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) u v
  simp only [smul_apply, smul_eq_mul]
  rw [h₁, h₂, PseudoInnerProductSpace.pseudoInner_rescale]
  ring

/-- Negating the metric negates the scalar curvature: `scal(-g) = -scal(g)`. -/
lemma scalarCurvature_negMetric (x : M) :
    (letI := negMetric I M; cov.scalarCurvature x) = -cov.scalarCurvature x := by
  rw [negMetric, scalarCurvature_rescaleMetric, inv_neg, inv_one, neg_one_mul]

/-- The Einstein tensor of `-g` is that of `g`. This relates the
`(-, +, …, +)` and `(+, -, …, -)` conventions on the same connection. -/
lemma einsteinTensor_negMetric (x : M) :
    (letI := negMetric I M; cov.einsteinTensor x) = cov.einsteinTensor x :=
  einsteinTensor_rescaleMetric cov (-1) x

end Einstein

end CovariantDerivative
