/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Connection
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Weyl

/-!
# Curvature of a Weyl connection

For a torsion-free metric connection the correction to curvature is the sum of the
scalar endomorphism `dα(u,v) id` and the negative of a Kulkarni–Nomizu product
with `∇α - α ⊗ α + ½ α(α♯) g`.

## i. Overview

In particular the latter form need not be symmetric.
The proof differentiates Weyl's tensor with the induced hom connection and uses the
exact curvature difference identity, including its quadratic term.

## ii. Key results

* `schoutenCorrection`
* `IsPseudoMetricCompatible.homBundle_weylTerm`
* `IsPseudoMetricCompatible.curvatureTensor_addOneForm_weylTerm`
* `IsPseudoLeviCivitaConnection.curvatureTensor_of_difference_eq_weylTerm`

## iii. Table of contents

- A. Curvature of a Weyl connection

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Connection`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Weyl`
-/

/-!
## A. Curvature of a Weyl connection
-/

public section

open Bundle FiberBundle Module PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

/-- The correction subtracted from Schouten for a closed Weyl form, with `A = ∇α`.
The definition also applies without closedness. -/
@[expose] noncomputable def schoutenCorrection (α : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  A - α.smulRight α + (α (sharpL V α) / 2) • pseudoInnerSL

/-- Evaluation of the full correction, including the alternating part of `A`. -/
lemma schoutenCorrection_apply (α : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    schoutenCorrection α A u v =
      A u v - α u * α v + α (sharpL V α) / 2 * pseudoInner ℝ u v :=
  rfl

/-- Trace of the Schouten correction. -/
lemma metricTrace_schoutenCorrection (α : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace (schoutenCorrection α A) =
      metricTrace A + ((finrank ℝ V : ℝ) - 2) / 2 * α (sharpL V α) := by
  rw [schoutenCorrection, metricTrace_add, metricTrace_sub, metricTrace_smulRight,
    metricTrace_smul_pseudoInnerSL]
  ring

/-- The linear and quadratic terms of the Weyl curvature difference combine into a
Kulkarni–Nomizu product and a scalar endomorphism. -/
lemma weylTerm_curvature (α : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ) (u v w : V) :
    weylTerm (A u) w v - weylTerm (A v) w u +
      (weylTerm α (weylTerm α w v) u - weylTerm α (weylTerm α w u) v) =
      (A u v - A v u) • w -
        metricForm.kulkarniNomizu toBilinForm_nondegenerate metricForm
          (schoutenCorrection α A).toLinearMap₁₂ u v w := by
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun z ↦ ?_)
  have hk (Q : V →L[ℝ] V →L[ℝ] ℝ) :
      pseudoInner ℝ (metricForm.kulkarniNomizu toBilinForm_nondegenerate metricForm
        Q.toLinearMap₁₂ u v w) z =
        pseudoInner ℝ u z * Q v w + pseudoInner ℝ v w * Q u z -
          pseudoInner ℝ u w * Q v z - pseudoInner ℝ v z * Q u w :=
    LinearMap.BilinForm.apply_kulkarniNomizu_apply metricForm toBilinForm_nondegenerate
      metricForm Q.toLinearMap₁₂ u v w z
  have ha (a : V) : α (weylTerm α w a) =
      α a * α w + α w * α a - pseudoInner ℝ w a * α (sharpL V α) := by
    rw [weylTerm_apply, map_sub, map_add, map_smul, map_smul, map_smul]
    rfl
  simp only [pseudoInner_sub_left, pseudoInner_add_left, pseudoInner_weylTerm, ha, hk,
    real_pseudoInner_smul_left, schoutenCorrection_apply]
  rw [real_pseudoInner_comm u w, real_pseudoInner_comm v w, real_pseudoInner_comm u v]
  ring

end PseudoInnerProductSpace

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

omit [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative cov 1] in
/-- Covariant differentiation commutes with the Weyl correction for a metric connection. -/
lemma IsPseudoMetricCompatible.homBundle_weylTerm (hc : cov.IsPseudoMetricCompatible)
    (hα : MDiffAt (Tα% α) x)
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z)
      y (weylTerm (α y))) x) (u v w : TangentSpace I x) :
    cov.homBundle (cov.homBundle cov) (fun y ↦ weylTerm (α y)) x u w v =
      weylTerm (cov.homBundle (trivial I M ℝ) α x u) w v := by
  have hv := mdifferentiableAt_extend I E v
  have hw := mdifferentiableAt_extend I E w
  have he (a : TangentSpace I x) : MDiffAt (fun y ↦ α y (extend E a y)) x :=
    (mdifferentiableAt_section I _).1 (hα.clm_bundle_apply (mdifferentiableAt_extend I E a))
  have hg := hw.pseudoInner_bundle hv
  have hs := hα.sharpL_bundle
  have hL := cov.isCovariantDerivativeOnUniv.add (hA.clm_bundle_apply hw |>.clm_bundle_apply hv)
    (hg.smul_section hs)
  have heq : (fun y ↦ weylTerm (α y) (extend E w y) (extend E v y)) +
      (fun y ↦ pseudoInner ℝ (extend E w y) (extend E v y)) •
        (fun y ↦ sharpL (TangentSpace I y) (α y)) =
      (fun y ↦ α y (extend E v y)) • extend E w +
        (fun y ↦ α y (extend E w y)) • extend E v := by
    funext y
    exact sub_add_cancel (α y (extend E v y) • extend E w y + α y (extend E w y) • extend E v y)
      (pseudoInner ℝ (extend E w y) (extend E v y) • sharpL (TangentSpace I y) (α y))
  rw [heq, cov.isCovariantDerivativeOnUniv.add ((he v).smul_section hw) ((he w).smul_section hv),
    cov.isCovariantDerivativeOnUniv.leibniz hw (he v),
    cov.isCovariantDerivativeOnUniv.leibniz hv (he w),
    cov.isCovariantDerivativeOnUniv.leibniz hs hg] at hL
  have h := congrArg (fun L ↦ L u) hL
  have hi := hc.mvfderiv_inner_eq (fun _ ↦ u) hw hv
  have hb (a : TangentSpace I x) := cov.homBundle_apply_eq_extend (trivial I M ℝ)
    (v := a) hα u
  have ht := cov.homBundle_homBundle_apply cov cov hA hw hv u
  simp only [extend_apply_self] at ht hi
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, extend_apply_self,
    hc.cov_sharpL_apply hα, hi] at h
  rw [ht, eq_sub_iff_add_eq.mpr h.symm]
  simp only [weylTerm_apply, hb, trivial_apply, sub_smul]
  module

/-- For a metric reference connection with torsion the change of curvature contains
one additional term, evaluation of the perturbation on the torsion. -/
lemma IsPseudoMetricCompatible.curvatureTensor_addOneForm_weylTerm
    (hc : cov.IsPseudoMetricCompatible)
    [ContMDiffCovariantDerivative (cov.addOneForm fun y ↦ weylTerm (α y)) 1]
    (hα : MDiffAt (Tα% α) x) (u v w : TangentSpace I x) :
    (cov.addOneForm fun y ↦ weylTerm (α y)).curvatureTensor x u v w =
      cov.curvatureTensor x u v w +
        ((cov.homBundle (trivial I M ℝ) α x u v - cov.homBundle (trivial I M ℝ) α x v u) • w -
          metricForm.kulkarniNomizu toBilinForm_nondegenerate metricForm
            (schoutenCorrection (α x) (cov.homBundle (trivial I M ℝ) α x)).toLinearMap₁₂ u v w) +
        weylTerm (α x) w (cov.torsion x u v) := by
  have hA := (cov.addOneForm fun y ↦ weylTerm (α y)).mdifferentiableAt_difference cov x
  rw [difference_addOneForm] at hA
  rw [cov.curvatureTensor_addOneForm cov, hc.homBundle_weylTerm hα hA,
    hc.homBundle_weylTerm hα hA, add_assoc (cov.curvatureTensor x u v w), weylTerm_curvature]

/-- The curvature law for a Weyl connection. The alternating term is retained before
any closedness or exactness assumption. -/
lemma IsPseudoLeviCivitaConnection.curvatureTensor_of_difference_eq_weylTerm
    (hc : cov.IsPseudoLeviCivitaConnection)
    (hD : D.difference cov = fun y ↦ weylTerm (α y)) (hα : MDiffAt (Tα% α) x)
    (u v w : TangentSpace I x) :
    D.curvatureTensor x u v w = cov.curvatureTensor x u v w +
      ((cov.homBundle (trivial I M ℝ) α x u v - cov.homBundle (trivial I M ℝ) α x v u) • w -
        metricForm.kulkarniNomizu toBilinForm_nondegenerate metricForm
          (schoutenCorrection (α x) (cov.homBundle (trivial I M ℝ) α x)).toLinearMap₁₂ u v w) := by
  have hA := D.mdifferentiableAt_difference cov x
  rw [hD] at hA
  rw [cov.curvatureTensor_eq_add_difference_of_torsion_eq_zero D hc.torsion, hD,
    hc.isPseudoMetricCompatible.homBundle_weylTerm hα hA,
    hc.isPseudoMetricCompatible.homBundle_weylTerm hα hA, add_assoc, weylTerm_curvature]

end CovariantDerivative
