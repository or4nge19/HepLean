/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.LeviCivita
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Ricci
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian.Function
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.CurvatureNaturality

/-!
# Curvature under a finite conformal change

The Levi-Civita connections of `g` and `exp (2φ) g` need only be `C¹`, with `φ`
of class `C²`.

## i. Overview

The curvature equation is on the mixed tensor itself, so the
transformation of Schouten and invariance of Weyl follow by linearity.

## ii. Key results

* `difference_exp_two_mul`
* `scalarCurvature_exp_two_mul`
* `schouten_exp_two_mul`
* `weyl_exp_two_mul`

## iii. Table of contents

- A. Curvature under a finite conformal change

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.LeviCivita`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Ricci`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian`
-/

/-!
## A. Curvature under a finite conformal change
-/

public section

open Bundle Module PseudoInnerProductSpace PseudoRiemannian
open scoped Manifold ContDiff

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov D : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative D 1]
  {φ : M → ℝ}

omit [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative D 1] in
/-- The exact one-form relating the two Levi-Civita connections. -/
lemma difference_exp_two_mul (hc : cov.IsPseudoLeviCivitaConnection)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hD : let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
            (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul hφ)
          letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
            (fun _ ↦ (Real.exp_pos _).ne')
          D.IsPseudoLeviCivitaConnection) :
    D.difference cov = fun y ↦ weylTerm (mvfderiv I φ y) := by
  funext y
  exact hc.difference_rescaleBy (contMDiff_exp_two_mul hφ) (fun _ ↦ (Real.exp_pos _).ne') hD
    (mvfderiv_exp_two_mul ((hφ y).mdifferentiableAt one_ne_zero))

/-- The only change in mixed curvature is the metric Kulkarni–Nomizu term. -/
lemma curvatureTensor_exp_two_mul (hc : cov.IsPseudoLeviCivitaConnection)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hD : let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
            (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul (hφ.of_le one_le_two))
          letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
            (fun _ ↦ (Real.exp_pos _).ne')
          D.IsPseudoLeviCivitaConnection) (x : M) :
    ((D.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) =
      ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) -
        metricForm.kulkarniNomizu toBilinForm_nondegenerate metricForm
          (schoutenCorrection (mvfderiv I φ x)
            (cov.hessian (trivial I M ℝ) φ x)).toLinearMap₁₂ := by
  have he := hc.difference_exp_two_mul (hφ.of_le one_le_two) hD
  have hd := (contMDiffAt_trivial (n := 1) (hφ x)).mdifferentiableAt one_ne_zero
  ext u v w
  have h := hc.curvatureTensor_of_difference_eq_weylTerm he hd u v w
  have hs : cov.homBundle (trivial I M ℝ) (mvfderiv I φ) x u v =
      cov.homBundle (trivial I M ℝ) (mvfderiv I φ) x v u :=
    cov.hessian_trivial_symm hc.torsion (hφ x) u v
  rw [hs, sub_self, zero_smul, zero_sub, ← sub_eq_add_neg] at h
  exact h

/-- Ricci transforms by the trace reversal with coefficients `n - 2` and `1`. -/
lemma ricci_exp_two_mul (hc : cov.IsPseudoLeviCivitaConnection)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hD : let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
            (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul (hφ.of_le one_le_two))
          letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
            (fun _ ↦ (Real.exp_pos _).ne')
          D.IsPseudoLeviCivitaConnection) (x : M) (u v : TangentSpace I x) :
    D.ricci x u v = cov.ricci x u v -
      ((finrank ℝ E : ℝ) - 2) *
        (schoutenCorrection (mvfderiv I φ x) (cov.hessian (trivial I M ℝ) φ x)) u v -
      metricTrace (schoutenCorrection (mvfderiv I φ x) (cov.hessian (trivial I M ℝ) φ x)) *
        pseudoInner ℝ u v := by
  have he := hc.difference_exp_two_mul (hφ.of_le one_le_two) hD
  have hd := (contMDiffAt_trivial (n := 1) (hφ x)).mdifferentiableAt one_ne_zero
  have h := hc.ricci_of_difference_eq_weylTerm he hd u v
  have hs : cov.homBundle (trivial I M ℝ) (mvfderiv I φ) x v u =
      cov.homBundle (trivial I M ℝ) (mvfderiv I φ) x u v :=
    cov.hessian_trivial_symm hc.torsion (hφ x) v u
  rw [hs, sub_self, add_zero] at h
  exact h

/-- The scalar curvature law, including the two-dimensional Laplacian term. -/
lemma scalarCurvature_exp_two_mul (hc : cov.IsPseudoLeviCivitaConnection)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hD : let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
            (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul (hφ.of_le one_le_two))
          letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
            (fun _ ↦ (Real.exp_pos _).ne')
          D.IsPseudoLeviCivitaConnection) (x : M) :
    (letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
       (fun _ ↦ (Real.exp_pos _).ne')
     D.scalarCurvature x) = (Real.exp (2 * φ x))⁻¹ *
      (cov.scalarCurvature x - 2 * ((finrank ℝ E : ℝ) - 1) * laplacian I φ x -
        ((finrank ℝ E : ℝ) - 1) * ((finrank ℝ E : ℝ) - 2) *
          pseudoInner ℝ (gradient I φ x) (gradient I φ x)) := by
  have he := hc.difference_exp_two_mul (hφ.of_le one_le_two) hD
  have hd := (contMDiffAt_trivial (n := 1) (hφ x)).mdifferentiableAt one_ne_zero
  have h := hc.scalarCurvature_of_difference_eq_weylTerm he hd
  have ht : metricTrace (cov.homBundle (trivial I M ℝ) (mvfderiv I φ) x) =
      laplacian I φ x :=
    (hc.isPseudoMetricCompatible.divergence_gradient_eq_trace_hessian (hφ x)).symm.trans
      (hc.divergence_gradient_eq_laplacian (hφ x).mdifferentiableAt_gradient)
  have hn : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  rw [metricTrace_schoutenCorrection, ht, hn] at h
  let : NeZero (Real.exp (2 * φ x)) := ⟨(Real.exp_pos _).ne'⟩
  refine (metricTrace_rescale (Real.exp (2 * φ x)) (D.ricci x)).trans ?_
  have hsc : metricTrace (D.ricci x) = D.scalarCurvature x := rfl
  rw [hsc, h, inner_gradient_left]
  unfold gradient
  ring

/-- Schouten transforms by `-Hess φ + dφ ⊗ dφ - ½ |dφ|² g`. -/
lemma schouten_exp_two_mul (hc : cov.IsPseudoLeviCivitaConnection)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hD : let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
            (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul (hφ.of_le one_le_two))
          letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
            (fun _ ↦ (Real.exp_pos _).ne')
          D.IsPseudoLeviCivitaConnection) (x : M)
    (h₁ : finrank ℝ E ≠ 1) (h₂ : finrank ℝ E ≠ 2) :
    (letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
       (fun _ ↦ (Real.exp_pos _).ne')
     metricForm.schouten toBilinForm_nondegenerate
       ((D.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ))) =
      metricForm.schouten toBilinForm_nondegenerate
        ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) -
        (schoutenCorrection (mvfderiv I φ x) (cov.hessian (trivial I M ℝ) φ x)).toLinearMap₁₂ := by
  have hn : Real.exp (2 * φ x) ≠ 0 := (Real.exp_pos _).ne'
  have hb := toBilinForm_nondegenerate (E := TangentSpace I x)
  refine (DFunLike.congr_fun (LinearMap.BilinForm.schouten_smul hb hn)
    ((D.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ))).trans ?_
  rw [hc.curvatureTensor_exp_two_mul hφ hD x]
  refine (map_sub (metricForm.schouten hb) _ _).trans ?_
  exact congrArg (_ - ·) (LinearMap.BilinForm.schouten_kulkarniNomizu hb toBilinForm_isSymm
    (sub_ne_zero.mpr (by exact_mod_cast h₂))
    (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h₁))) _)

/-- The mixed Weyl tensor is invariant in every dimension other than two. -/
lemma weyl_exp_two_mul (hc : cov.IsPseudoLeviCivitaConnection)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hD : let _h := isContMDiffPseudoRiemannianBundle_rescaleBy (F := E)
            (TangentSpace I : M → Type _)
            (fun _ ↦ (Real.exp_pos _).ne') (contMDiff_exp_two_mul (hφ.of_le one_le_two))
          letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
            (fun _ ↦ (Real.exp_pos _).ne')
          D.IsPseudoLeviCivitaConnection) (x : M)
    (hn : finrank ℝ E ≠ 2) :
    (letI := rescaleBy (TangentSpace I) (fun y ↦ Real.exp (2 * φ y))
       (fun _ ↦ (Real.exp_pos _).ne')
     metricForm.weyl toBilinForm_nondegenerate
       ((D.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ))) =
      metricForm.weyl toBilinForm_nondegenerate
        ((cov.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)) := by
  have hp : Real.exp (2 * φ x) ≠ 0 := (Real.exp_pos _).ne'
  have hb := toBilinForm_nondegenerate (E := TangentSpace I x)
  refine (DFunLike.congr_fun (LinearMap.BilinForm.weyl_smul hb hp)
    ((D.curvatureTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ))).trans ?_
  rw [hc.curvatureTensor_exp_two_mul hφ hD x]
  refine (map_sub (metricForm.weyl hb) _ _).trans ?_
  refine (sub_eq_self.mpr ?_)
  rcases le_or_gt (finrank ℝ E) 1 with h | h
  · have hzero (A : LinearMap.BilinForm ℝ (TangentSpace I x)) :
        metricForm.kulkarniNomizu hb metricForm A = 0 :=
      LinearMap.BilinForm.eq_zero_of_apply_self_of_finrank_le_one
        (LinearMap.BilinForm.kulkarniNomizu_apply_self hb metricForm A) h
    rw [hzero, map_zero]
  · have h₁ : (1 : ℝ) < finrank ℝ E := by exact_mod_cast h
    exact LinearMap.BilinForm.weyl_kulkarniNomizu hb toBilinForm_isSymm
      (sub_ne_zero.mpr (by exact_mod_cast hn))
      (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h₁.ne')) _

end CovariantDerivative.IsPseudoLeviCivitaConnection
