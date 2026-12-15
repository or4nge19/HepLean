/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Curvature
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Einstein

/-!
# Ricci and scalar curvature of a Weyl connection

With `Ric(v,w) = tr (u ↦ R(u,v)w)`, the scalar endomorphism term of Weyl
curvature contributes `-dα(v,w)` to Ricci.

## i. Overview

The alternating part of the
Kulkarni–Nomizu term supplies the rest of `Ric(v,w) - Ric(w,v) = -n dα(v,w)`.
The scalar curvature here contracts with the original metric.

## ii. Key results

* `ricci_of_difference_eq_weylTerm`
* `ricci_sub_swap_of_difference_eq_weylTerm`
* `IsPseudoLeviCivitaConnection.ricci_sub_swap_eq_neg_finrank_mul`
* `IsPseudoLeviCivitaConnection.ricci_symm_of_closed`

## iii. Table of contents

- A. Ricci and scalar curvature of a Weyl connection

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Curvature`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Einstein`
-/

/-!
## A. Ricci and scalar curvature of a Weyl connection
-/

public section

open Bundle Module PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov D : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative D 1]
  {α : Π y : M, TangentSpace I y →L[ℝ] ℝ} {x : M}

/-- A one-form as a section of the dual bundle. -/
local notation "Tα% " a => fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
  (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (a y)

namespace IsPseudoLeviCivitaConnection

/-- Ricci of a Weyl perturbation. No dimension restriction or closedness is needed. -/
lemma ricci_of_difference_eq_weylTerm (hc : cov.IsPseudoLeviCivitaConnection)
    (hD : D.difference cov = fun y ↦ weylTerm (α y)) (hα : MDiffAt (Tα% α) x)
    (v w : TangentSpace I x) :
    D.ricci x v w = cov.ricci x v w +
      (cov.homBundle (trivial I M ℝ) α x w v - cov.homBundle (trivial I M ℝ) α x v w) -
      ((finrank ℝ E : ℝ) - 2) * schoutenCorrection (α x)
        (cov.homBundle (trivial I M ℝ) α x) v w -
      metricTrace (schoutenCorrection (α x) (cov.homBundle (trivial I M ℝ) α x)) *
        pseudoInner ℝ v w := by
  let A := cov.homBundle (trivial I M ℝ) α x
  let Q := schoutenCorrection (α x) A
  let F := A.toLinearMap₁₂.flip v - (A v).toLinearMap
  let K := metricForm.kulkarniNomizu toBilinForm_nondegenerate metricForm Q.toLinearMap₁₂
  have ht : D.ricci x v w = cov.ricci x v w + (F w - LinearMap.ricci K v w) := by
    rw [cov.ricci_eq_add_difference D hc.torsion, add_assoc, ← LinearMap.trace_smulRight F w,
      LinearMap.ricci_apply, ← map_add, ← map_sub]
    congr 2
    ext u
    have h := hc.curvatureTensor_of_difference_eq_weylTerm hD hα u v w
    rw [cov.curvatureTensor_eq_add_difference_of_torsion_eq_zero D hc.torsion, add_assoc] at h
    exact add_left_cancel h
  have hk := LinearMap.BilinForm.ricci_kulkarniNomizu
    (toBilinForm_nondegenerate (E := TangentSpace I x)) toBilinForm_isSymm Q.toLinearMap₁₂
  rw [← metricContraction_eq_contraction, metricContraction_toLinearMap₁₂] at hk
  have he : F w = A w v - A v w := rfl
  have hn : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  rw [ht, he]
  unfold K
  rw [hk]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hn, metricForm_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, Q, A]
  ring

/-- Scalar curvature of the Weyl connection relative to the original metric. -/
lemma scalarCurvature_of_difference_eq_weylTerm (hc : cov.IsPseudoLeviCivitaConnection)
    (hD : D.difference cov = fun y ↦ weylTerm (α y)) (hα : MDiffAt (Tα% α) x) :
    D.scalarCurvature x = cov.scalarCurvature x - 2 * ((finrank ℝ E : ℝ) - 1) *
      metricTrace (schoutenCorrection (α x) (cov.homBundle (trivial I M ℝ) α x)) := by
  let A := cov.homBundle (trivial I M ℝ) α x
  let Q := schoutenCorrection (α x) A
  let : IsNormableSpace ℝ (TangentSpace I x) := isNormableSpace_of_finiteDimensional
  have he : D.ricci x = cov.ricci x + (A.flip - A) - ((finrank ℝ E : ℝ) - 2) • Q -
      metricTrace Q • pseudoInnerSL := by
    ext v w
    exact hc.ricci_of_difference_eq_weylTerm hD hα v w
  have htr : metricTrace A.flip = metricTrace A := metricTrace_eq_of_apply_eq fun _ _ ↦ rfl
  have hn : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  have hsc (d : CovariantDerivative I E (TangentSpace I : M → Type _))
      [ContMDiffCovariantDerivative d 1] : d.scalarCurvature x = metricTrace (d.ricci x) := rfl
  rw [hsc, hsc, he, metricTrace_sub, metricTrace_sub, metricTrace_add, metricTrace_sub, htr,
    metricTrace_smul, metricTrace_smul_pseudoInnerSL, hn]
  unfold Q A
  ring

/-- Skew Ricci changes by minus the dimension times the alternation of `∇α`.
This relative identity only requires a `C¹` metric. -/
lemma ricci_sub_swap_of_difference_eq_weylTerm (hc : cov.IsPseudoLeviCivitaConnection)
    (hD : D.difference cov = fun y ↦ weylTerm (α y)) (hα : MDiffAt (Tα% α) x)
    (v w : TangentSpace I x) :
    D.ricci x v w - D.ricci x w v = cov.ricci x v w - cov.ricci x w v -
      (finrank ℝ E : ℝ) * (cov.homBundle (trivial I M ℝ) α x v w -
        cov.homBundle (trivial I M ℝ) α x w v) := by
  rw [hc.ricci_of_difference_eq_weylTerm hD hα, hc.ricci_of_difference_eq_weylTerm hD hα w,
    schoutenCorrection_apply, schoutenCorrection_apply, real_pseudoInner_comm v w]
  ring

end IsPseudoLeviCivitaConnection

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov D : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative D 1]
  {α : Π y : M, TangentSpace I y →L[ℝ] ℝ} {x : M}

/-- The skew Ricci obstruction `Ricᴰ(X,Y) - Ricᴰ(Y,X) = -n dα(X,Y)`, with the exterior
derivative evaluated by Cartan's formula on two differentiable fields. -/
lemma IsPseudoLeviCivitaConnection.ricci_sub_swap_eq_neg_finrank_mul
    (hc : cov.IsPseudoLeviCivitaConnection)
    (hD : D.difference cov = fun y ↦ weylTerm (α y))
    (hα : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) x)
    {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    D.ricci x (X x) (Y x) - D.ricci x (Y x) (X x) = -(finrank ℝ E : ℝ) *
      (mvfderiv I (fun y ↦ α y (Y y)) x (X x) - mvfderiv I (fun y ↦ α y (X y)) x (Y x) -
        α x (VectorField.mlieBracket I X Y x)) := by
  have ht := cov.torsion_apply hX hY
  rw [hc.torsion, Pi.zero_apply, zero_apply, zero_apply, eq_comm, sub_eq_zero] at ht
  rw [hc.ricci_sub_swap_of_difference_eq_weylTerm hD hα,
    hc.isPseudoMetricCompatible.ricci_symm hc.torsion x (X x) (Y x),
    cov.homBundle_apply _ hα hY, cov.homBundle_apply _ hα hX, trivial_apply, trivial_apply,
    ← ht, map_sub]
  ring

/-- Closedness at a point suffices for symmetric Ricci. The hypothesis is Cartan's
formula for the exterior derivative on differentiable vector fields. -/
lemma IsPseudoLeviCivitaConnection.ricci_symm_of_closed
    (hc : cov.IsPseudoLeviCivitaConnection)
    (hD : D.difference cov = fun y ↦ weylTerm (α y))
    (hα : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) x)
    {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (h : mvfderiv I (fun y ↦ α y (Y y)) x (X x) - mvfderiv I (fun y ↦ α y (X y)) x (Y x) =
      α x (VectorField.mlieBracket I X Y x)) :
    D.ricci x (X x) (Y x) = D.ricci x (Y x) (X x) := by
  apply sub_eq_zero.mp
  rw [hc.ricci_sub_swap_eq_neg_finrank_mul hD hα hX hY, h, sub_self, mul_zero]

end CovariantDerivative
