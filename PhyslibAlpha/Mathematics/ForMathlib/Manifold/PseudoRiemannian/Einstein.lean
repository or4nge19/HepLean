/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.ConstantCurvature
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Surface
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.TrivialTangent
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.RicciSymmetry
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# The Einstein tensor and Einstein's equation

The Einstein tensor `G = Ric - (scal / 2) g` of a connection `∇` on the tangent bundle of a
pseudo-Riemannian manifold is a field of bilinear forms of the same type as `ricci`; its algebraic
identities are pointwise and hold for every connection unless they say otherwise, and so do the
pointwise forms of Einstein's equation. Einstein's equation
`PseudoRiemannian.SatisfiesEinstein I M Λ κ T`, `G + Λ g = κ T`, and the Einstein condition
`PseudoRiemannian.IsEinstein I M c`, `Ric = c g`, are statements about the metric, read on its
Levi-Civita connection.

## i. Overview

In every signature, `G` is symmetric and divergence-free for a torsion-free metric connection;
outside dimension two `G` and `Ric` determine each other by trace reversal, for every connection;
in dimension two `G` vanishes for a metric connection; and Einstein metrics and metrics of
constant curvature `K` solve the vacuum equation, the latter with `Λ = (n - 1)(n - 2)K / 2`.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`.

The curvature tensor is `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X,Y]`, the negative of O'Neill's
(O'Neill, Lemma 3.35); Ricci and scalar curvature equal O'Neill's (Definitions 3.51 and 3.53,
Remark 3.55). So `G` is O'Neill's Einstein gravitational tensor (Definition 12.1), and `G = κ T`
with `Λ = 0` and `κ = 8π`, in geometrized units, is his Einstein equation (12.3). A Lorentzian
metric has coindex one, signature `(+, -, …, -)` (`PseudoRiemannian.IsLorentzian`);
`PseudoRiemannian.negMetric` transports the equation to O'Neill's `(-, +, …, +)`
(`PseudoRiemannian.satisfiesEinstein_negMetric_iff`).

**Implementation notes**

The equation is a statement about the metric: the Einstein tensor of an arbitrary connection
solves `G + Λ g = 0` for metrics that do not. For the metric `e^{2a} η` on a vector space of
dimension `≥ 3`, `a ≠ 0`, which solves the vacuum equation for no `Λ`, the flat coordinate
connection (torsion-free) and the flat Weitzenböck connection `d + a ⊗ id` (metric) both have
`G = 0` (`EinsteinCountermodelsTest.einsteinTensor_trivialTangent_and_not_satisfiesEinstein`,
`EinsteinCountermodelsTest.einsteinTensor_weitzenboeck_and_not_satisfiesEinstein`).

## ii. Key results

* `CovariantDerivative.scalarCurvature_eq_metricTrace`, `metricTrace_einsteinTensor`:
  `scal = tr_g Ric` and `tr_g G = (1 - n / 2) scal`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.curvatureTensor_eq`: all Levi-Civita
  connections of a metric have the same curvature tensor, the one bridge from a statement about
  the metric to any of its Levi-Civita connections;
  `IsPseudoLeviCivitaConnection.einsteinTensor_eq`: each has the Einstein tensor of the metric.
* `CovariantDerivative.IsPseudoMetricCompatible.einsteinTensor_comm`: `G` is symmetric for a
  torsion-free metric connection (O'Neill, Lemma 12.2(1)).
* `CovariantDerivative.divergenceBilin_einsteinTensor`: `div G = 0`, the twice-contracted
  **Bianchi identity** (O'Neill, Lemma 12.2(1)).
* `CovariantDerivative.ricci_eq_einsteinTensor_sub`: trace reversal,
  `Ric = G - (tr_g G / (n - 2)) g` for `n ≠ 2` (O'Neill, Lemma 12.2(2), for `n = 4`).
* `CovariantDerivative.einsteinTensor_add_smul_eq_iff_ricci_eq`: the trace-reversed field equation
  at a point, for every connection.
* `CovariantDerivative.einsteinTensor_add_smul_eq_iff_apply`,
  `CovariantDerivative.einsteinTensor_add_smul_eq_smul_smul_iff`: the equation at a point on pairs
  of vectors, and a source `c g` shifting `Λ`, for every connection.
* `PseudoRiemannian.satisfiesEinstein_iff_ricci_eq`: the trace-reversed field equation of the
  metric.
* `PseudoRiemannian.SatisfiesEinstein.divergenceBilin_eq_zero`: a solution with `κ ≠ 0` has
  `div T = 0`.
* `PseudoRiemannian.satisfiesEinstein_zero_iff_isEinstein`: for `n ≠ 2` the vacuum equation is the
  Einstein condition `Ric = (2Λ / (n - 2)) g`.
* `PseudoRiemannian.satisfiesEinstein_zero_coupling_iff`: at `κ = 0` the equation is the vacuum
  equation, for every `T`.
* `PseudoRiemannian.satisfiesEinstein_smul_pseudoInnerSL_iff`: a source `c g` shifts `Λ` to
  `Λ - κ c`.
* `PseudoRiemannian.isEinstein_of_hasConstantCurvature`,
  `PseudoRiemannian.satisfiesEinstein_of_hasConstantCurvature`: constant curvature `K` gives
  `Ric = (n - 1) K g` and `G + ((n - 1)(n - 2)K / 2) g = 0`.
* `PseudoRiemannian.IsEinstein.satisfiesEinstein`: Einstein metrics solve the vacuum equation with
  `Λ = (n - 2) c / 2`.
* `PseudoRiemannian.satisfiesEinstein_zero_of_finrank_eq_two`: every surface solves the vacuum
  equation with `Λ = 0`.

## iii. Table of contents

- A. The Einstein tensor and Einstein's equation

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapters 3 and 12.
* Arthur L. Besse, *Einstein Manifolds*, Springer (1987).
-/

/-!
## A. The Einstein tensor and Einstein's equation
-/

public section

open Bundle (TotalSpace)
open FiberBundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

@[simp]
lemma einsteinTensor_apply (x : M) (u v : TangentSpace I x) :
    cov.einsteinTensor x u v = cov.ricci x u v - cov.scalarCurvature x / 2 * pseudoInner ℝ u v := by
  have h := PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) u v
  simp only [einsteinTensor, sub_apply, smul_apply, smul_eq_mul]
  rw [← h]

/-- Scalar curvature is the metric trace of Ricci. -/
lemma scalarCurvature_eq_metricTrace (x : M) :
    cov.scalarCurvature x = PseudoInnerProductSpace.metricTrace (cov.ricci x) :=
  rfl

/-- The metric trace of the Einstein tensor is `(1 - n / 2) scal`. -/
lemma metricTrace_einsteinTensor (x : M) :
    PseudoInnerProductSpace.metricTrace (cov.einsteinTensor x) =
      (1 - (Module.finrank ℝ E : ℝ) / 2) * cov.scalarCurvature x := by
  rw [einsteinTensor, PseudoInnerProductSpace.metricTrace_sub,
    PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_pseudoInnerSL,
    ← scalarCurvature_eq_metricTrace]
  change _ - _ * (Module.finrank ℝ E : ℝ) = _
  ring

/-- The Einstein tensor depends on the connection only through its curvature tensor. -/
lemma einsteinTensor_congr {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' 1] (hR : cov.curvatureTensor = cov'.curvatureTensor) :
    cov.einsteinTensor = cov'.einsteinTensor := by
  funext x
  rw [einsteinTensor, einsteinTensor, ricci_congr hR, scalarCurvature_congr hR]

/-- A metric form of Ricci gives the Einstein tensor pointwise. -/
lemma einsteinTensor_eq_smul_of_ricci_eq_smul {x : M} {c : ℝ}
    (hRic : cov.ricci x = c • PseudoInnerProductSpace.pseudoInnerSL) :
    cov.einsteinTensor x = ((c - c * Module.finrank ℝ E / 2) •
      PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  have hs := cov.scalarCurvature_eq_mul_finrank hRic
  ext u v
  have hr := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L u v) hRic
  beta_reduce at hr
  rw [einsteinTensor_apply, hr, hs]
  simp only [smul_apply, smul_eq_mul]
  rw [← PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) u v]
  ring

/-- The curvature `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` at a point gives
`G + ((n - 1)(n - 2)K / 2) g = 0` there, for every connection and every signature. -/
lemma einsteinTensor_add_smul_eq_zero_of_curvatureTensor_eq {x : M} {K : ℝ}
    (h : ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = K • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v)) :
    cov.einsteinTensor x + ((((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) *
      K / 2) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 := by
  rw [einsteinTensor_eq_smul_of_ricci_eq_smul (ricci_eq_of_curvatureTensor_eq h)]
  ext u v
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply]
  ring

/-- Flat connections have zero Einstein tensor, for every metric. -/
lemma einsteinTensor_eq_zero_of_curvatureTensor_eq_zero {x : M}
    (hR : cov.curvatureTensor x = 0) : cov.einsteinTensor x = 0 := by
  ext u v
  rw [einsteinTensor_apply, cov.ricci_eq_zero_of_curvatureTensor_eq_zero hR,
    cov.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero hR]
  simp

/-- `G + Λ g = 0` with `G = 0` forces `Λ = 0` at a point with a nonzero tangent vector, since
`Λ g ≠ 0` for `Λ ≠ 0`. -/
lemma eq_zero_of_einsteinTensor_add_smul_eq_zero {Λ : ℝ} {x : M}
    (h : cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0) (hG : cov.einsteinTensor x = 0)
    {v : TangentSpace I x} (hv : v ≠ 0) : Λ = 0 := by
  rw [hG] at h
  by_contra hΛ
  refine hv (PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have hvw := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L v w) h
  beta_reduce at hvw
  rw [add_apply, add_apply] at hvw
  simp only [smul_apply, smul_eq_mul, zero_apply] at hvw
  rw [PseudoInnerProductSpace.pseudoInnerSL_apply, zero_add] at hvw
  exact (mul_eq_zero.1 hvw).resolve_left hΛ

/-- The vacuum equation is the Einstein condition outside dimension two, at a point:
`G + Λ g = 0` if and only if `Ric = (2Λ / (n - 2)) g`. -/
lemma einsteinTensor_add_smul_eq_zero_iff {Λ : ℝ} (hn : Module.finrank ℝ E ≠ 2) {x : M} :
    cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 ↔
      cov.ricci x = (2 * Λ / ((Module.finrank ℝ E : ℝ) - 2)) •
        PseudoInnerProductSpace.pseudoInnerSL := by
  have hn' : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hn
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hRic : cov.ricci x = (cov.scalarCurvature x / 2 - Λ) •
        (PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
          ℝ) := by
      ext u v
      have h' := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L u v) h
      beta_reduce at h'
      rw [add_apply, add_apply, einsteinTensor_apply] at h'
      simp only [smul_apply, smul_eq_mul, zero_apply] at h' ⊢
      rw [← PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) u v] at h'
      linear_combination h'
    have hs := cov.scalarCurvature_eq_mul_finrank hRic
    have hc : cov.scalarCurvature x / 2 - Λ = 2 * Λ / ((Module.finrank ℝ E : ℝ) - 2) := by
      field_simp
      linear_combination (-2 : ℝ) * hs
    rw [hRic, hc]
  · rw [einsteinTensor_eq_smul_of_ricci_eq_smul h]
    ext u v
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply]
    field_simp
    ring

/-- Trace reversal (O'Neill, Lemma 12.2(2) for `n = 4`): outside dimension two the Einstein
tensor determines Ricci, `Ric = G - (tr_g G / (n - 2)) g`, since `tr_g G = (1 - n / 2) scal`. -/
lemma ricci_eq_einsteinTensor_sub (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    cov.ricci x = cov.einsteinTensor x -
      ((PseudoInnerProductSpace.metricTrace (cov.einsteinTensor x) /
        ((Module.finrank ℝ E : ℝ) - 2)) • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  have hn' : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hn
  rw [metricTrace_einsteinTensor]
  ext u v
  simp only [sub_apply, smul_apply, smul_eq_mul, einsteinTensor_apply]
  rw [← PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) u v]
  field_simp
  ring

/-- The trace-reversed field equation at a point, for every connection: outside dimension two,
`G + Λ g = κ T` holds exactly when `Ric = κ (T - (tr_g T / (n - 2)) g) + (2Λ / (n - 2)) g`; in
dimension four, `Ric = κ (T - (tr_g T / 2) g) + Λ g`. -/
lemma einsteinTensor_add_smul_eq_iff_ricci_eq {Λ κ : ℝ} {x : M}
    {T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hn : Module.finrank ℝ E ≠ 2) :
    cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T ↔ cov.ricci x =
      κ • (T - ((PseudoInnerProductSpace.metricTrace T /
          ((Module.finrank ℝ E : ℝ) - 2)) • PseudoInnerProductSpace.pseudoInnerSL :
            TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) +
        ((2 * Λ / ((Module.finrank ℝ E : ℝ) - 2)) • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  have hn' : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hn
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = Module.finrank ℝ E := rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- the trace of the equation determines scalar curvature
    have htr := congrArg PseudoInnerProductSpace.metricTrace h
    rw [PseudoInnerProductSpace.metricTrace_add, PseudoInnerProductSpace.metricTrace_smul,
      PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_pseudoInnerSL,
      metricTrace_einsteinTensor, hdim] at htr
    have hS : cov.scalarCurvature x = 2 * (Module.finrank ℝ E * Λ -
        κ * PseudoInnerProductSpace.metricTrace T) / ((Module.finrank ℝ E : ℝ) - 2) := by
      field_simp
      linarith
    ext u v
    have h' := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L u v) h
    simp only [add_apply, smul_apply, smul_eq_mul, einsteinTensor_apply] at h'
    rw [PseudoInnerProductSpace.pseudoInnerSL_apply] at h'
    have hR : cov.ricci x u v = κ * T u v + cov.scalarCurvature x / 2 * pseudoInner ℝ u v -
        Λ * pseudoInner ℝ u v := by
      linarith
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    rw [PseudoInnerProductSpace.pseudoInnerSL_apply, hR, hS]
    field_simp
    ring
  · -- the trace of the trace-reversed equation determines scalar curvature
    have hS : cov.scalarCurvature x = 2 * (Module.finrank ℝ E * Λ -
        κ * PseudoInnerProductSpace.metricTrace T) / ((Module.finrank ℝ E : ℝ) - 2) := by
      rw [scalarCurvature_eq_metricTrace, h, PseudoInnerProductSpace.metricTrace_add,
        PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_sub,
        PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_smul,
        PseudoInnerProductSpace.metricTrace_pseudoInnerSL, hdim]
      field_simp
      ring
    ext u v
    have h' := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L u v) h
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul] at h'
    rw [PseudoInnerProductSpace.pseudoInnerSL_apply] at h'
    simp only [add_apply, smul_apply, smul_eq_mul, einsteinTensor_apply]
    rw [PseudoInnerProductSpace.pseudoInnerSL_apply, h', hS]
    field_simp
    ring

/-- Einstein's equation at a point on pairs of vectors, for every connection: `G + Λ g = κ T`
exactly when `G(u, v) + Λ ⟪u, v⟫ = κ T(u, v)` for all `u` and `v`. -/
lemma einsteinTensor_add_smul_eq_iff_apply {Λ κ : ℝ} {x : M}
    {T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} :
    cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T ↔
      ∀ u v, cov.einsteinTensor x u v + Λ * pseudoInner ℝ u v = κ * T u v := by
  refine ⟨fun h u v ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (fun F : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ F u v) h
    simp only [add_apply, smul_apply, smul_eq_mul] at h'
    rw [← PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) u v]
    exact h'
  · ext u v
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) u v]
    exact h u v

/-- A source proportional to the metric shifts `Λ`, at a point and for every connection:
`G + Λ g = κ (c g)` is `G + (Λ - κ c) g = 0`. -/
lemma einsteinTensor_add_smul_eq_smul_smul_iff {Λ κ c : ℝ} {x : M} :
    cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
      κ • (c • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) ↔
      cov.einsteinTensor x + ((Λ - κ * c) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext a b <;>
    have h' := congrArg (fun L ↦ L a b) h <;>
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at h' ⊢ <;>
    linear_combination h'

end Pointwise

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The Einstein tensor vanishes in dimension two, for every metric connection and every
signature: Ricci is `(scal / 2) g`. -/
lemma IsPseudoMetricCompatible.einsteinTensor_eq_zero_of_finrank_eq_two
    (hcov : cov.IsPseudoMetricCompatible) (hdim : Module.finrank ℝ E = 2) (x : M) :
    cov.einsteinTensor x = 0 := by
  rw [einsteinTensor_eq_smul_of_ricci_eq_smul (hcov.ricci_eq_smul_of_finrank_eq_two hdim x),
    hdim]
  ext u v
  simp

end Surface

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The Einstein tensor is symmetric for a torsion-free metric connection, in every signature
(O'Neill, Lemma 12.2(1)): Ricci and the metric are. -/
lemma IsPseudoMetricCompatible.einsteinTensor_comm (hcov : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    cov.einsteinTensor x u v = cov.einsteinTensor x v u := by
  rw [einsteinTensor_apply, einsteinTensor_apply, hcov.ricci_symm ht x u v,
    real_pseudoInner_comm v u]

end Symmetry

section Divergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 2]

/-- The Einstein tensor is divergence-free for a torsion-free metric connection, in every
signature: the twice-contracted second Bianchi identity. -/
lemma divergenceBilin_einsteinTensor (hcov : cov.IsPseudoMetricCompatible) (ht : cov.torsion = 0)
    (x : M) : cov.divergenceBilin cov.einsteinTensor x = 0 :=
  hcov.divergenceBilin_ricci_sub_scalarCurvature_smul ht x

/-- The Einstein tensor of a `C²` connection is a differentiable field of bilinear forms. -/
lemma mdifferentiableAt_einsteinTensor (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y
      (cov.einsteinTensor y)) x := by
  have hRic := (cov.contMDiff_ricci x).mdifferentiableAt one_ne_zero
  have he : (fun y ↦ cov.scalarCurvature y / 2) = (2 : ℝ)⁻¹ • cov.scalarCurvature := by
    funext y
    simp [div_eq_inv_mul]
  have hs : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ cov.scalarCurvature y / 2) x := by
    rw [he]
    exact (cov.mdifferentiableAt_scalarCurvature x).const_smul _
  exact mdifferentiableAt_sub_section hRic (hs.smul_section (mdifferentiableAt_pseudoInnerSL x))

end Divergence

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative cov' 1]

/-- All Levi-Civita connections of a metric have the same curvature tensor: they agree on
sections differentiable at the point, which is all that curvature reads. With `cov'` the
metric's `pseudoLeviCivitaConnection`, this carries every curvature statement about the metric to
any of its Levi-Civita connections, through `ricci_congr`, `scalarCurvature_congr` and
`einsteinTensor_congr`. -/
lemma IsPseudoLeviCivitaConnection.curvatureTensor_eq (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcov' : cov'.IsPseudoLeviCivitaConnection) : cov.curvatureTensor = cov'.curvatureTensor :=
  curvatureTensor_congr fun hσ ↦ eq_of_isPseudoMetricCompatible_of_torsion_eq_zero
    hcov.isPseudoMetricCompatible hcov'.isPseudoMetricCompatible hcov.torsion hcov'.torsion hσ

/-- Every Levi-Civita connection has the Einstein tensor of the metric, so Einstein's equation of
the metric (`PseudoRiemannian.SatisfiesEinstein`) reads on any of them. -/
lemma IsPseudoLeviCivitaConnection.einsteinTensor_eq
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]
    (hcov : cov.IsPseudoLeviCivitaConnection) :
    cov.einsteinTensor = (pseudoLeviCivitaConnection I M).einsteinTensor :=
  einsteinTensor_congr
    (hcov.curvatureTensor_eq (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I))

end Uniqueness

end CovariantDerivative

namespace PseudoRiemannian

open CovariantDerivative

section Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]
  {Λ κ : ℝ} {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

lemma satisfiesEinstein_iff :
    SatisfiesEinstein I M Λ κ T ↔ ∀ x : M, (pseudoLeviCivitaConnection I M).einsteinTensor x +
      (Λ • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T x :=
  Iff.rfl

lemma isEinstein_iff {c : ℝ} :
    IsEinstein I M c ↔ ∀ x : M,
      (pseudoLeviCivitaConnection I M).ricci x = c • PseudoInnerProductSpace.pseudoInnerSL :=
  Iff.rfl

/-- Einstein's equation on a pair of vectors: `G(u, v) + Λ ⟪u, v⟫ = κ T(u, v)`. -/
lemma SatisfiesEinstein.apply (hE : SatisfiesEinstein I M Λ κ T) (x : M)
    (u v : TangentSpace I x) :
    (pseudoLeviCivitaConnection I M).einsteinTensor x u v + Λ * pseudoInner ℝ u v =
      κ * T x u v :=
  einsteinTensor_add_smul_eq_iff_apply.1 (hE x) u v

/-- Einstein's equation holds exactly when it holds on all pairs of vectors. -/
lemma satisfiesEinstein_iff_apply :
    SatisfiesEinstein I M Λ κ T ↔ ∀ (x : M) (u v : TangentSpace I x),
      (pseudoLeviCivitaConnection I M).einsteinTensor x u v + Λ * pseudoInner ℝ u v =
        κ * T x u v :=
  forall_congr' fun _ ↦ einsteinTensor_add_smul_eq_iff_apply

/-- Einstein's equation without matter is `G + Λ g = 0`, for every coupling. -/
lemma satisfiesEinstein_zero_iff :
    SatisfiesEinstein I M Λ κ 0 ↔ ∀ x : M, (pseudoLeviCivitaConnection I M).einsteinTensor x +
      (Λ • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 :=
  forall_congr' fun x ↦ by
    have h0 : (κ • 0 : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 := by
      ext a b
      simp
    rw [Pi.zero_apply, h0]

/-- The coupling plays no role in the vacuum equation. -/
lemma satisfiesEinstein_zero_congr (κ' : ℝ) :
    SatisfiesEinstein I M Λ κ 0 ↔ SatisfiesEinstein I M Λ κ' 0 := by
  rw [satisfiesEinstein_zero_iff, satisfiesEinstein_zero_iff]

/-- At `κ = 0` the equation is the vacuum equation, whatever the field `T`: no conservation
law follows from it (`PseudoRiemannian.SatisfiesEinstein.divergenceBilin_eq_zero` takes
`κ ≠ 0`). -/
lemma satisfiesEinstein_zero_coupling_iff :
    SatisfiesEinstein I M Λ 0 T ↔ SatisfiesEinstein I M Λ κ 0 := by
  rw [satisfiesEinstein_zero_iff]
  refine forall_congr' fun x ↦ ?_
  have h0 : ((0 : ℝ) • T x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 := by
    ext a b
    simp
  rw [h0]

/-- A source proportional to the metric shifts `Λ`: `G + Λ g = κ (c g)` is the vacuum equation
`G + (Λ - κ c) g = 0`. With `c = -ρ` it is vacuum energy of density `ρ` for unit observers of
negative square, `T(ν, ν) = ρ` when `⟪ν, ν⟫ = -1`; for unit timelike observers in the
`(+, -, …, -)` convention, `⟪ν, ν⟫ = 1`, vacuum energy of density `ρ` is `c = ρ`. -/
lemma satisfiesEinstein_smul_pseudoInnerSL_iff {c κ' : ℝ} :
    SatisfiesEinstein I M Λ κ (fun x ↦ (c • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) ↔
      SatisfiesEinstein I M (Λ - κ * c) κ' 0 := by
  rw [satisfiesEinstein_zero_iff]
  exact forall_congr' fun _ ↦ einsteinTensor_add_smul_eq_smul_smul_iff

/-- The trace-reversed field equation: outside dimension two, `G + Λ g = κ T` holds exactly
when `Ric = κ (T - (tr_g T / (n - 2)) g) + (2Λ / (n - 2)) g`; in dimension four,
`Ric = κ (T - (tr_g T / 2) g) + Λ g`. -/
lemma satisfiesEinstein_iff_ricci_eq (hn : Module.finrank ℝ E ≠ 2) :
    SatisfiesEinstein I M Λ κ T ↔ ∀ x, (pseudoLeviCivitaConnection I M).ricci x =
      κ • (T x - ((PseudoInnerProductSpace.metricTrace (T x) /
          ((Module.finrank ℝ E : ℝ) - 2)) • PseudoInnerProductSpace.pseudoInnerSL :
            TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) +
        ((2 * Λ / ((Module.finrank ℝ E : ℝ) - 2)) • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  forall_congr' fun _ ↦ einsteinTensor_add_smul_eq_iff_ricci_eq hn

/-- The vacuum equation is the Einstein condition outside dimension two: `G + Λ g = 0` if
and only if `Ric = (2Λ / (n - 2)) g`. -/
lemma satisfiesEinstein_zero_iff_isEinstein (hn : Module.finrank ℝ E ≠ 2) :
    SatisfiesEinstein I M Λ κ 0 ↔ IsEinstein I M (2 * Λ / ((Module.finrank ℝ E : ℝ) - 2)) := by
  rw [satisfiesEinstein_zero_iff]
  exact forall_congr' fun _ ↦ einsteinTensor_add_smul_eq_zero_iff hn

/-- The Einstein tensor of an Einstein metric is `(1 - n / 2) c g`. -/
lemma IsEinstein.einsteinTensor_eq {c : ℝ} (h : IsEinstein I M c) (x : M) :
    (pseudoLeviCivitaConnection I M).einsteinTensor x = ((c - c * Module.finrank ℝ E / 2) •
      PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  einsteinTensor_eq_smul_of_ricci_eq_smul (h x)

/-- The scalar curvature of an Einstein metric is the constant `n c`. -/
lemma IsEinstein.scalarCurvature_eq {c : ℝ} (h : IsEinstein I M c) (x : M) :
    (pseudoLeviCivitaConnection I M).scalarCurvature x = c * Module.finrank ℝ E :=
  (pseudoLeviCivitaConnection I M).scalarCurvature_eq_mul_finrank (h x)

/-- The Ricci form of an Einstein metric is `c g`, in every dimension. -/
lemma IsEinstein.ricci_apply {c : ℝ} (h : IsEinstein I M c) (x : M) (u v : TangentSpace I x) :
    (pseudoLeviCivitaConnection I M).ricci x u v = c * pseudoInner ℝ u v := by
  rw [h x, smul_apply, smul_apply, smul_eq_mul, PseudoInnerProductSpace.pseudoInnerSL_apply]

/-- Einstein metrics solve the vacuum equation with `Λ = (n - 2) c / 2`, in every dimension. -/
lemma IsEinstein.satisfiesEinstein {c : ℝ} (h : IsEinstein I M c) :
    SatisfiesEinstein I M (((Module.finrank ℝ E : ℝ) - 2) * c / 2) κ 0 :=
  satisfiesEinstein_zero_iff.2 fun x ↦ by
    rw [h.einsteinTensor_eq x]
    ext u v
    simp only [add_apply, smul_apply, zero_apply, smul_eq_mul]
    ring

/-- The Ricci form of a vacuum metric is `(2Λ / (n - 2)) g` outside dimension two. -/
lemma SatisfiesEinstein.ricci_apply (h : SatisfiesEinstein I M Λ κ 0)
    (hn : Module.finrank ℝ E ≠ 2) (x : M) (u v : TangentSpace I x) :
    (pseudoLeviCivitaConnection I M).ricci x u v =
      2 * Λ / ((Module.finrank ℝ E : ℝ) - 2) * pseudoInner ℝ u v :=
  ((satisfiesEinstein_zero_iff_isEinstein hn).1 h).ricci_apply x u v

/-- A metric whose Levi-Civita connection is flat at a point with a nonzero tangent vector
solves the vacuum equation only with `Λ = 0`. -/
lemma SatisfiesEinstein.eq_zero_of_curvatureTensor_eq_zero (h : SatisfiesEinstein I M Λ κ 0)
    {x : M} (hR : (pseudoLeviCivitaConnection I M).curvatureTensor x = 0)
    {v : TangentSpace I x} (hv : v ≠ 0) : Λ = 0 :=
  eq_zero_of_einsteinTensor_add_smul_eq_zero (satisfiesEinstein_zero_iff.1 h x)
    (einsteinTensor_eq_zero_of_curvatureTensor_eq_zero hR) hv

/-- A metric whose Levi-Civita connection is flat solves the vacuum equation with `Λ = 0`. -/
lemma satisfiesEinstein_zero_of_curvatureTensor_eq_zero
    (hR : ∀ x, (pseudoLeviCivitaConnection I M).curvatureTensor x = 0) :
    SatisfiesEinstein I M 0 κ 0 :=
  satisfiesEinstein_zero_iff.2 fun x ↦ by
    rw [einsteinTensor_eq_zero_of_curvatureTensor_eq_zero (hR x)]
    ext u v
    simp

end Equation

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]

/-- Every metric on a surface solves the vacuum equation with `Λ = 0`, in every signature:
Einstein's equation carries no dynamics in dimension two. -/
lemma satisfiesEinstein_zero_of_finrank_eq_two (hdim : Module.finrank ℝ E = 2) (κ : ℝ) :
    SatisfiesEinstein I M 0 κ 0 :=
  satisfiesEinstein_zero_iff.2 fun x ↦ by
    rw [IsPseudoMetricCompatible.einsteinTensor_eq_zero_of_finrank_eq_two
      (isPseudoMetricCompatible_pseudoLeviCivitaConnection I) hdim x]
    ext u v
    simp

end Surface

section ConstantCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] {K : ℝ}

/-- Metrics of constant curvature `K` are Einstein, `Ric = (n - 1) K g`. -/
lemma isEinstein_of_hasConstantCurvature
    (h : (pseudoLeviCivitaConnection I M).HasConstantCurvature K) :
    IsEinstein I M (K * ((Module.finrank ℝ E : ℝ) - 1)) := fun x ↦
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).ricci_eq_of_hasConstantCurvatureAt
    (torsion_pseudoLeviCivitaConnection_eq_zero I) (h x)

/-- Metrics of constant curvature `K` solve the vacuum equation with cosmological constant
`(n - 1)(n - 2)K / 2`, in every signature. -/
lemma satisfiesEinstein_of_hasConstantCurvature {κ : ℝ}
    (h : (pseudoLeviCivitaConnection I M).HasConstantCurvature K) :
    SatisfiesEinstein I M
      (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) * K / 2) κ 0 :=
  satisfiesEinstein_zero_iff.2 fun x ↦ einsteinTensor_add_smul_eq_zero_of_curvatureTensor_eq
    (IsPseudoMetricCompatible.curvatureTensor_eq_of_hasConstantCurvatureAt
      (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
      (torsion_pseudoLeviCivitaConnection_eq_zero I) (h x))

end ConstantCurvature

section Conservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 2]

/-- Matter is conserved: a solution of Einstein's equation with `κ ≠ 0` has a divergence-free
`T` for the Levi-Civita connection. Nothing is assumed of `T`; its regularity is forced by the
equation. The binder is a `C²` Levi-Civita connection, which instances supply for smooth
metrics and for a `C³` metric on a `C⁴` manifold
(`CovariantDerivative.instContMDiffCovariantDerivativePseudoLeviCivitaConnectionTwo`). -/
lemma SatisfiesEinstein.divergenceBilin_eq_zero {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : SatisfiesEinstein I M Λ κ T) (hκ : κ ≠ 0) (x : M) :
    (pseudoLeviCivitaConnection I M).divergenceBilin T x = 0 := by
  have hT : T = κ⁻¹ • ((pseudoLeviCivitaConnection I M).einsteinTensor + (fun _ : M ↦ Λ) •
      fun y ↦ (PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) := by
    funext y
    rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply', satisfiesEinstein_iff.1 h y, smul_smul,
      inv_mul_cancel₀ hκ, one_smul]
  have hG := mdifferentiableAt_einsteinTensor (cov := pseudoLeviCivitaConnection I M) x
  have hg : MDifferentiableAt I 𝓘(ℝ) (fun _ : M ↦ Λ) x := mdifferentiableAt_const
  have hΛ := hg.smul_section (mdifferentiableAt_pseudoInnerSL (I := I) x)
  have hdg : (pseudoLeviCivitaConnection I M).divergenceBilin ((fun _ : M ↦ Λ) • fun y ↦
      (PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x = 0 := by
    have h0 :=
      (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).divergenceBilin_smul_pseudoInnerSL hg
    rw [mvfderiv_const] at h0
    exact h0
  rw [hT, divergenceBilin_const_smul _ (mdifferentiableAt_add_section hG hΛ),
    divergenceBilin_add hG hΛ, divergenceBilin_einsteinTensor
      (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
      (torsion_pseudoLeviCivitaConnection_eq_zero I), hdg, add_zero, smul_zero]

end Conservation

end PseudoRiemannian
