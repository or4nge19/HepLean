/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing.Collineation
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.Lie.SkewAdjoint

/-!
# Flat Killing fields as a semidirect sum

`PseudoRiemannian.flatKillingLieEquiv` identifies the existing Killing
Lie algebra with Mathlib's semidirect sum of translations and skew-adjoint
endomorphisms.

## i. Overview

The translation bracket is zero and the action is evaluation.
All Lie structures on the model vector space are confined to this construction.

## ii. Key results

* `translationLieRing`
* `flatKillingLieEquiv_left`
* `flatKillingLieEquiv_right`
* `flatKillingLieEquiv_symm_apply`

## iii. Table of contents

- A. Flat Killing fields as a semidirect sum

## iv. References

* `Mathlib.Algebra.Lie.SemiDirect`
* `Mathlib.Algebra.Lie.SkewAdjoint`
-/

/-!
## A. Flat Killing fields as a semidirect sum
-/

public noncomputable section

open scoped Manifold ContDiff
namespace PseudoRiemannian

section Translations

variable (R U : Type*) [CommRing R] [AddCommGroup U] [Module R U]

/-- Translations form the abelian Lie ring on the underlying additive group.
This structure is used locally to avoid imposing a bracket on arbitrary modules. -/
@[expose, instance_reducible] def translationLieRing : LieRing U where
  bracket _ _ := 0
  add_lie _ _ _ := (zero_add _).symm
  lie_add _ _ _ := (zero_add _).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (zero_add _).symm

/-- Scalar compatibility of the zero bracket on translations. -/
@[expose, instance_reducible] def translationLieAlgebra :
    @LieAlgebra R U _ (translationLieRing U) := by
  letI := translationLieRing U
  exact { toModule := inferInstanceAs (Module R U)
          lie_smul := fun t _ _ ↦ (smul_zero t).symm }

/-- The translation bracket vanishes identically. Use this explicitly with the local Lie ring.
A global simp rule would try to synthesize an additive group for every Lie bracket. -/
lemma translationLieRing_bracket (v w : U) :
    letI := translationLieRing U
    ⁅v, w⁆ = 0 := rfl

/-- Translations retain the original module structure. -/
@[simp] lemma translationLieAlgebra_toModule :
    (translationLieAlgebra R U).toModule = (inferInstance : Module R U) := rfl

variable {R U}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Skew-adjoint endomorphisms act on translations by derivations of the
abelian Lie algebra. The construction works for any bilinear form. -/
@[expose] def skewAdjointTranslationAction (B : LinearMap.BilinForm R U) :
    letI := translationLieRing U
    letI := translationLieAlgebra R U
    skewAdjointLieSubalgebra B →ₗ⁅R⁆ LieDerivation R U U := by
  letI := translationLieRing U
  letI := translationLieAlgebra R U
  exact
    { toFun := fun A ↦
        { toLinearMap := A.val
          leibniz' := fun a b ↦ (map_zero A.val).trans (sub_zero _).symm }
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      map_lie' := by intros; ext; rfl }

/-- The translation action is ordinary application. -/
@[simp] lemma skewAdjointTranslationAction_apply (B : LinearMap.BilinForm R U)
    (A : skewAdjointLieSubalgebra B) (v : U) :
    letI := translationLieRing U
    letI := translationLieAlgebra R U
    skewAdjointTranslationAction B A v = A.val v := rfl

end Translations

open PseudoInnerProductSpace
attribute [local instance] tangentPseudoInnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [PseudoInnerProductSpace ℝ V]

/-- The Lie algebra of flat Killing fields is the semidirect sum of
translations and skew-adjoint endomorphisms. A vector field `Ax + b` maps
to `(b, -A)` because vector fields bracket in the order `DZ Y - DY Z`. -/
@[expose] def flatKillingLieEquiv (n : ℕ∞ω) [Fact (minSmoothness ℝ ∞ ≤ n)] :
    letI := translationLieRing V
    letI := translationLieAlgebra ℝ V
    let B := (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm
    killingFields (I := 𝓘(ℝ, V)) (M := V) (n := n) ≃ₗ⁅ℝ⁆
      LieAlgebra.SemiDirectSum V (skewAdjointLieSubalgebra B)
        (skewAdjointTranslationAction B) := by
  letI := translationLieRing V
  letI := translationLieAlgebra ℝ V
  let B := (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm
  let e := flatKillingLinearEquiv V n
  exact
    { toFun := fun X ↦ ⟨(e X).2, -(e X).1⟩
      invFun := fun q ↦ e.symm (-q.right, q.left)
      left_inv := fun X ↦ by
        refine Eq.trans ?_ (e.symm_apply_apply X)
        apply congrArg e.symm
        exact Prod.ext (Subtype.ext (neg_neg (e X).1.val)) rfl
      right_inv := fun q ↦ by
        apply LieAlgebra.SemiDirectSum.ext
        · exact congrArg Prod.snd (e.apply_symm_apply (-q.right, q.left))
        · exact (congrArg (fun z ↦ -z.1) (e.apply_symm_apply (-q.right, q.left))).trans
            (neg_neg _)
      map_add' := fun X Y ↦ by
        rw [map_add]
        apply LieAlgebra.SemiDirectSum.ext
        · rfl
        · exact neg_add _ _
      map_smul' := fun c X ↦ by
        rw [map_smul]
        apply LieAlgebra.SemiDirectSum.ext
        · rfl
        · exact (smul_neg c (e X).1).symm
      map_lie' := by
        intro X Y
        obtain ⟨hl, ht⟩ := flatKillingLinearEquiv_lie X Y
        let A := (e X).1.1
        let D := (e Y).1.1
        apply LieAlgebra.SemiDirectSum.ext
        · exact ht.trans (by
            suffices D (e X).2 - A (e Y).2 =
                0 + -(A (e Y).2) - -(D (e X).2) from this
            abel)
        · apply Subtype.ext
          exact (congrArg Neg.neg hl).trans (by
            suffices -(D * A - A * D) = (-A) * (-D) - (-D) * (-A) from this
            rw [neg_sub, neg_mul_neg, neg_mul_neg]) }

/-- The translation part of the Lie equivalence is the value at zero. -/
@[simp] lemma flatKillingLieEquiv_left {n : ℕ∞ω} [Fact (minSmoothness ℝ ∞ ≤ n)]
    (X : killingFields (I := 𝓘(ℝ, V)) (M := V) (n := n)) :
    letI := translationLieRing V
    letI := translationLieAlgebra ℝ V
    (flatKillingLieEquiv V n X).left = (flatKillingLinearEquiv V n X).2 := rfl

/-- The linear component acquires the sign converting the vector-field
bracket into the commutator of endomorphisms. -/
@[simp] lemma flatKillingLieEquiv_right {n : ℕ∞ω} [Fact (minSmoothness ℝ ∞ ≤ n)]
    (X : killingFields (I := 𝓘(ℝ, V)) (M := V) (n := n)) :
    letI := translationLieRing V
    letI := translationLieAlgebra ℝ V
    (flatKillingLieEquiv V n X).right.val = -(flatKillingLinearEquiv V n X).1.val := rfl

/-- Reconstruction from semidirect-sum coordinates. -/
lemma flatKillingLieEquiv_symm_apply {n : ℕ∞ω} [Fact (minSmoothness ℝ ∞ ≤ n)]
    (v : V) (A : skewAdjointLieSubalgebra (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm)
    (x : V) :
    letI := translationLieRing V
    letI := translationLieAlgebra ℝ V
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      (((flatKillingLieEquiv V n).symm ⟨v, A⟩).val x) = -(A.val x) + v := rfl

end PseudoRiemannian
