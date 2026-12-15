/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Submanifold
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Flat

/-!
# Killing fields of submanifolds and of scalar product spaces

A Killing field of `N` tangent to a semi-Riemannian submanifold restricts to a Killing field of it
(O'Neill, Exercise 9.7(a)), for any isometric immersion `ι : M → N`, in every signature and
codimension: the Levi-Civita derivative of the restriction `K` is the tangential part of the
induced derivative of `dι K = X ∘ ι` (`IsIsometricImmersion.inner_apply_eq_inner_pullback`), which
is `∇̄_{dι u} X` by the chain rule, so skew-adjointness passes from `∇̄X` to `∇K`.

## i. Overview

On a scalar
product space `V` with its constant metric the linear field `y ↦ A y` of a skew-adjoint `A`, an
infinitesimal linear isometry, is Killing (O'Neill, Example 9.29(2)): its flat covariant derivative
is `A`.

## ii. Key results

* `PseudoRiemannian.IsKilling.of_isIsometricImmersion`: restriction of tangent Killing fields.
* `PseudoRiemannian.isKilling_of_isSkewAdjoint`: infinitesimal linear isometries are Killing.

## iii. Table of contents

- A. Killing fields of submanifolds and of scalar product spaces

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Example 9.29(2) and Exercise 9.7(a).
-/

/-!
## A. Killing fields of submanifolds and of scalar product spaces
-/

public section

open Bundle NormedSpace CovariantDerivative
open scoped Manifold ContDiff

namespace PseudoRiemannian

section Submanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]

/-- A Killing field tangent to a semi-Riemannian submanifold restricts to a Killing field
(O'Neill, Exercise 9.7(a)): if `ι` is an isometric immersion, `X` is Killing on `N` and the
differentiable field `K` on `M` satisfies `dι K = X ∘ ι`, then `K` is Killing. -/
lemma IsKilling.of_isIsometricImmersion {ι : C^1⟮I, M; J, N⟯} (hι : IsIsometricImmersion I J ∞ ι)
    {X : Π y : N, TangentSpace J y} (hX : IsKilling J X) {K : Π x : M, TangentSpace I x}
    (hK : ∀ x, mfderiv I J ι x (K x) = X (ι x)) (hKd : MDifferentiable I I.tangent (T% K)) :
    IsKilling I K := by
  have hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  have hcovN := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection J (M := N)
  refine (isKilling_iff_cov hcov.isPseudoMetricCompatible hcov.torsion).mpr ⟨hKd, fun x u v ↦ ?_⟩
  have hXN := ((isKilling_iff_cov hcovN.isPseudoMetricCompatible hcovN.torsion).mp hX).2 (ι x)
    (mfderiv I J ι x u) (mfderiv I J ι x v)
  have hpush : (fun y ↦ mfderivAlong I J ι y (K y)) = fun y ↦ X (ι y) := funext hK
  have hD (w z : TangentSpace I x) :
      pseudoInner ℝ (pseudoLeviCivitaConnection I M K x w) z =
        pseudoInner ℝ (pseudoLeviCivitaConnection J N X (ι x) (mfderiv I J ι x w))
          (mfderiv I J ι x z) := by
    have hi : pseudoInner ℝ (pseudoLeviCivitaConnection I M K x w) z =
        pseudoInner ℝ ((pseudoLeviCivitaConnection J N).pullback ι
          (fun y ↦ mfderivAlong I J ι y (K y)) x w) (mfderivAlong I J ι x z) :=
      (hι.of_le (by simp)).inner_apply_eq_inner_pullback hcovN hcov (hKd x) w z
    rw [hi, hpush,
      (pseudoLeviCivitaConnection J N).pullback_apply_section ι (hX.mdifferentiable (ι x))]
    rfl
  rw [real_pseudoInner_comm _ u, hD, hD,
    real_pseudoInner_comm (mfderiv I J ι x u) _]
  exact hXN

end Submanifold

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

/-- Infinitesimal linear isometries are Killing (O'Neill, Example 9.29(2)): for a
skew-adjoint `A`, the linear field `y ↦ A y` of `V` is Killing for the constant metric, in every
signature. Its flat covariant derivative is `A`. -/
lemma isKilling_of_isSkewAdjoint {A : V →L[ℝ] V}
    (hA : LinearMap.IsSkewAdjoint (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
      V)).toBilinForm
      A) :
    IsKilling 𝓘(ℝ, V) (fun y : V ↦ (fromTangentSpace (𝕜 := ℝ) y).symm (A y)) := by
  refine (isKilling_iff_cov isPseudoMetricCompatible_trivialTangent
    torsion_trivialTangent_eq_zero).mpr ⟨?_, fun x u v ↦ ?_⟩
  · refine (contMDiff_vectorSpace_iff_contDiff.mpr ?_).mdifferentiable one_ne_zero
    change ContDiff ℝ 1 (fun y : V ↦ A y)
    exact A.contDiff
  · have hd : fderiv ℝ (fun y ↦ fromTangentSpace (𝕜 := ℝ) y
        ((fromTangentSpace (𝕜 := ℝ) y).symm (A y))) x = A := by
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      exact A.fderiv
    rw [trivialTangent_apply, trivialTangent_apply, hd]
    have h := (PseudoInnerProductSpace.isSkewAdjoint_toBilinForm_iff.mp hA)
      (fromTangentSpace (𝕜 := ℝ) x u) (fromTangentSpace (𝕜 := ℝ) x v)
    change PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
      V) (A (fromTangentSpace (𝕜 := ℝ) x u))
        (fromTangentSpace (𝕜 := ℝ) x v) +
      PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V) (fromTangentSpace (𝕜 := ℝ) x u)
        (A (fromTangentSpace (𝕜 := ℝ) x v)) = 0
    rw [PseudoInnerProductSpace.pseudoInnerSL_apply, PseudoInnerProductSpace.pseudoInnerSL_apply, h,
      neg_add_cancel]

end VectorSpace

end PseudoRiemannian
