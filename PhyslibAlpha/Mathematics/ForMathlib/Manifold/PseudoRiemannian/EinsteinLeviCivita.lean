/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Einstein
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Defs
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Sharp
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Flat
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Neg

/-!
# Einstein's equation of a metric

Every metric-compatible torsion-free connection has the curvature, Ricci, scalar and Einstein
tensors of `pseudoLeviCivitaConnection`
(`CovariantDerivative.IsPseudoLeviCivitaConnection.curvatureTensor_eq`, in
`PseudoRiemannian/Einstein.lean`).

## i. Overview

Constant rescalings of the
metric rescale `Λ`; and pseudo-Euclidean spaces, Minkowski spacetime among them, solve the vacuum
equation in both signature conventions.

**Implementation notes**

`PseudoRiemannian.SatisfiesEinstein` asks for a `C¹` Levi-Civita connection, the weakest binder
that names its curvature; instances supply it for a `C²` metric on a `C³` manifold and for smooth
data, and `PseudoRiemannian.instContMDiffCovariantDerivativeRescaleMetric` transports it to `c g`.
The equation is a statement about the metric: on the conformally flat metric `e^{2a} η`, `a ≠ 0`,
in dimension `≥ 3`, a flat torsion-free connection and a flat metric connection have zero Einstein
tensor while the metric does not solve the vacuum equation
(`EinsteinCountermodelsTest.einsteinTensor_trivialTangent_and_not_satisfiesEinstein`,
`EinsteinCountermodelsTest.einsteinTensor_weitzenboeck_and_not_satisfiesEinstein`).

## ii. Key results

* `CovariantDerivative.mvfderiv_scalarCurvature_pseudoLeviCivitaConnection`: `d scal = 2 div Ric`
  (O'Neill, Corollary 3.54).
* `CovariantDerivative.divergenceBilin_einsteinTensor_pseudoLeviCivitaConnection`: `div G = 0`.
* `PseudoRiemannian.satisfiesEinstein_rescaleMetric_iff`, `satisfiesEinstein_negMetric_iff`:
  `G + Λ (c g) = κ T` is `G + (c Λ) g = κ T`; in the opposite convention `Λ` changes sign.
* `PseudoRiemannian.satisfiesEinstein_vectorSpace`, `satisfiesEinstein_minkowski`:
  pseudo-Euclidean spaces and Minkowski spacetime `F × ℝ` solve the vacuum equation;
  `not_satisfiesEinstein_vectorSpace`: a nonzero one does so with no `Λ ≠ 0`.
* `PseudoRiemannian.satisfiesEinstein_minkowski_negMetric`,
  `PseudoRiemannian.coindex_negMetric_minkowski`: Minkowski spacetime is vacuum in the
  `(+, -, …, -)` convention, where it has coindex one.

## iii. Table of contents

- A. Einstein's equation of a metric

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapters 3 and 12.
-/

/-!
## A. Einstein's equation of a metric
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

section LeviCivita

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 3 E (TangentSpace I : M → Type _)]

/-- `d scal = 2 div Ric` for the Levi-Civita connection of a `C³` metric of any signature on a
`C⁴` manifold with corners; smooth metrics are the special case. -/
lemma mvfderiv_scalarCurvature_pseudoLeviCivitaConnection (x : M) :
    mvfderiv I (pseudoLeviCivitaConnection I M).scalarCurvature x =
      (2 : ℝ) • (pseudoLeviCivitaConnection I M).divergenceBilin
        (pseudoLeviCivitaConnection I M).ricci x :=
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).mvfderiv_scalarCurvature
    (torsion_pseudoLeviCivitaConnection_eq_zero I) x

/-- The Einstein tensor of a `C³` metric on a `C⁴` manifold is divergence-free, in every
signature. -/
lemma divergenceBilin_einsteinTensor_pseudoLeviCivitaConnection (x : M) :
    (pseudoLeviCivitaConnection I M).divergenceBilin
    (pseudoLeviCivitaConnection I M).einsteinTensor x = 0 :=
  divergenceBilin_einsteinTensor (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
    (torsion_pseudoLeviCivitaConnection_eq_zero I) x

end LeviCivita

end CovariantDerivative

namespace PseudoRiemannian

open CovariantDerivative

section Rescale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  (c : ℝ) [NeZero c]

/-- The Levi-Civita connection of `c g` is as regular as that of `g`: the two are Levi-Civita
for `g` and agree on differentiable sections. -/
instance instContMDiffCovariantDerivativeRescaleMetric {n : ℕ∞ω}
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) n] :
    ContMDiffCovariantDerivative (letI := rescaleMetric I M c; pseudoLeviCivitaConnection I M) n :=
  IsPseudoLeviCivitaConnection.contMDiffCovariantDerivative_of
    ((isPseudoLeviCivitaConnection_rescaleMetric_iff _ c).1
      (letI := rescaleMetric I M c; isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I))
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I)

variable [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]

/-- The Einstein tensor of `c g` is that of `g`: the two metrics have one Levi-Civita connection,
and `G` is invariant under rescaling (`CovariantDerivative.einsteinTensor_rescaleMetric`). -/
lemma einsteinTensor_pseudoLeviCivitaConnection_rescaleMetric (x : M) :
    (letI := rescaleMetric I M c; (pseudoLeviCivitaConnection I M).einsteinTensor x) =
      (pseudoLeviCivitaConnection I M).einsteinTensor x := by
  have hLC :
      (letI := rescaleMetric I M c; pseudoLeviCivitaConnection I M).IsPseudoLeviCivitaConnection :=
    (isPseudoLeviCivitaConnection_rescaleMetric_iff _ c).1
      (letI := rescaleMetric I M c; isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I)
  rw [einsteinTensor_rescaleMetric, einsteinTensor_congr
    (hLC.curvatureTensor_eq (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I))]

/-- Einstein's equation under rescaling: `G + Λ (c g) = κ T` is `G + (c Λ) g = κ T`, for the
same stress-energy form `T`. -/
lemma satisfiesEinstein_rescaleMetric_iff (Λ κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (letI := rescaleMetric I M c; SatisfiesEinstein I M Λ κ T) ↔
      SatisfiesEinstein I M (c * Λ) κ T :=
  forall_congr' fun x ↦ by
    rw [einsteinTensor_pseudoLeviCivitaConnection_rescaleMetric, smul_pseudoInnerSL_rescaleMetric]

/-- Einstein's equation in the opposite convention: `G + Λ (-g) = κ T` is `G - Λ g = κ T`, with
the same Einstein tensor and stress-energy form. -/
lemma satisfiesEinstein_negMetric_iff (Λ κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (letI := negMetric I M; SatisfiesEinstein I M Λ κ T) ↔ SatisfiesEinstein I M (-Λ) κ T :=
  (satisfiesEinstein_rescaleMetric_iff (-1) Λ κ T).trans (by rw [neg_one_mul])

end Rescale

section VectorSpace

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

/-- A pseudo-Euclidean space solves the vacuum Einstein equation, in every signature: its flat
connection is Levi-Civita (`PseudoRiemannian.isPseudoLeviCivitaConnection_trivialTangent`), so the
Levi-Civita connection is flat. -/
lemma satisfiesEinstein_vectorSpace (κ : ℝ) : SatisfiesEinstein 𝓘(ℝ, V) V 0 κ 0 :=
  satisfiesEinstein_zero_of_curvatureTensor_eq_zero fun x ↦ by
    rw [← (isPseudoLeviCivitaConnection_trivialTangent).curvatureTensor_eq
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)]
    exact CovariantDerivative.curvatureTensor_trivialTangent x

/-- A nonzero pseudo-Euclidean space solves the vacuum Einstein equation with no `Λ ≠ 0`: its
flat Levi-Civita connection pins `Λ = 0`. -/
lemma not_satisfiesEinstein_vectorSpace [Nontrivial V] {Λ κ : ℝ} (hΛ : Λ ≠ 0) :
    ¬ SatisfiesEinstein 𝓘(ℝ, V) V Λ κ 0 := fun h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine hΛ (h.eq_zero_of_curvatureTensor_eq_zero (x := 0) (v := v) ?_ hv)
  rw [← (isPseudoLeviCivitaConnection_trivialTangent).curvatureTensor_eq
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)]
  exact CovariantDerivative.curvatureTensor_trivialTangent 0

end VectorSpace

section Minkowski

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- Minkowski spacetime solves the vacuum Einstein equation, in every dimension: `F × ℝ` with
`⟪x, x'⟫ - t t'`, for any finite-dimensional inner product space `F`. -/
lemma satisfiesEinstein_minkowski (κ : ℝ) : SatisfiesEinstein 𝓘(ℝ, F × ℝ) (F × ℝ) 0 κ 0 :=
  satisfiesEinstein_vectorSpace (F × ℝ) κ

/-- Minkowski spacetime in the `(+, -, …, -)` convention solves the vacuum equation: the sign
bridge maps the vacuum constant `0` to `0`. -/
lemma satisfiesEinstein_minkowski_negMetric (κ : ℝ) :
    (letI := negMetric 𝓘(ℝ, F × ℝ) (F × ℝ); SatisfiesEinstein 𝓘(ℝ, F × ℝ) (F × ℝ) 0 κ 0) := by
  rw [satisfiesEinstein_negMetric_iff, neg_zero]
  exact satisfiesEinstein_minkowski F κ

/-- Negated Minkowski spacetime has coindex one: it is Lorentzian in the `(+, -, …, -)` sense. -/
lemma coindex_negMetric_minkowski (x : F × ℝ) :
    (letI := negMetric 𝓘(ℝ, F × ℝ) (F × ℝ); coindex 𝓘(ℝ, F × ℝ) x) = 1 := by
  rw [coindex_negMetric, index_vectorSpace, PseudoInnerProductSpace.index_prodDiff,
    Module.finrank_self]

end Minkowski

end PseudoRiemannian
