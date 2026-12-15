/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.GroupTheory.Perm.Subgroup
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Alternating.DomCoprod
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Exterior products with a continuous pairing

Given continuous alternating maps `f` of degree `ι` and `g` of degree `κ` with values in `F` and
`G`, and a jointly continuous bilinear pairing `B : F → G → W`, their exterior product is a
continuous alternating map of degree `ι ⊕ κ` with values in `W`.

## i. Overview

Its underlying alternating map is
Mathlib's tensor-valued `AlternatingMap.domCoprod` followed by the linear map induced by `B`, and
it is a sum over the shuffles of the two blocks.

* `ContinuousAlternatingMap.domCoprod`: the exterior product with a jointly continuous pairing.

**Implementation notes**

Continuity follows termwise from the joint continuity of the pairing. The source and coefficient
spaces need no norms, and no factorial is inverted.

## ii. Key results

* `ContinuousAlternatingMap.domCoprod_apply`: the exterior product as a sum over permutations
  modulo permutations inside each block.
* `ContinuousAlternatingMap.domCoprod_compContinuousLinearMap`: pullback commutes with the
  exterior product.
* `ContinuousAlternatingMap.domCoprod_apply_of_isEmpty_left`,
  `ContinuousAlternatingMap.domCoprod_apply_of_isEmpty_right`: with an empty block the exterior
  product is the pairing.

## iii. Table of contents

- A. Exterior products with a continuous pairing

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.GroupTheory.Perm.Subgroup`
* `PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Alternating.DomCoprod`
* `PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating.Basic`
-/

/-!
## A. Exterior products with a continuous pairing
-/

@[expose] public section

open Equiv
open scoped TensorProduct

namespace ContinuousAlternatingMap

variable {R M F G W ι κ : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]
  [AddCommGroup G] [Module R G] [TopologicalSpace G]
  [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Exterior multiplication with a jointly continuous bilinear pairing. -/
noncomputable def domCoprod {R M F G W ι κ : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommGroup F] [Module R F] [TopologicalSpace F]
    [AddCommGroup G] [Module R G] [TopologicalSpace G]
    [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) : M [⋀^ι ⊕ κ]→L[R] W :=
  { (TensorProduct.lift B).compAlternatingMap
      (f.toAlternatingMap.domCoprod g.toAlternatingMap) with
    cont := (continuous_finsetSum (f := fun σ v => TensorProduct.lift B
        (AlternatingMap.domCoprod.summand f.toAlternatingMap g.toAlternatingMap σ v)) Finset.univ
      fun σ _ => Quotient.inductionOn' σ fun σ =>
        ((continuous_const_smul (Perm.sign σ : ℤ)).comp (hB.comp
          ((f.cont.comp (continuous_pi fun i => continuous_apply (σ (Sum.inl i)))).prodMk
            (g.cont.comp (continuous_pi fun i => continuous_apply (σ (Sum.inr i))))))).congr
          fun _ => ((_root_.map_zsmul (TensorProduct.lift B) (Perm.sign σ : ℤ) _).trans
            (congrArg ((Perm.sign σ : ℤ) • ·) (TensorProduct.lift.tmul _ _))).symm).congr
      fun v => (_root_.map_sum (TensorProduct.lift B) _ _).symm.trans
        (congrArg (TensorProduct.lift B)
          ((_root_.sum_apply _ _ v).symm.trans (AlternatingMap.domCoprod_apply _ _ v).symm)) }

@[simp] lemma toAlternatingMap_domCoprod (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    (domCoprod B hB f g).toAlternatingMap =
      (TensorProduct.lift B).compAlternatingMap
        (f.toAlternatingMap.domCoprod g.toAlternatingMap) := rfl

/-- The exterior product is a sum over permutations modulo permutations inside each block. -/
lemma domCoprod_apply (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) (v : ι ⊕ κ → M) :
    domCoprod B hB f g v = ∑ σ : Perm.ModSumCongr ι κ, TensorProduct.lift B
      (AlternatingMap.domCoprod.summand f.toAlternatingMap g.toAlternatingMap σ v) := by
    change TensorProduct.lift B (f.toAlternatingMap.domCoprod g.toAlternatingMap v) = _
    simp only [AlternatingMap.domCoprod_apply, _root_.sum_apply, _root_.map_sum]

@[simp] lemma domCoprod_add_left [ContinuousAdd F] (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f₁ f₂ : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    domCoprod B hB (f₁ + f₂) g = domCoprod B hB f₁ g + domCoprod B hB f₂ g := by
  apply toAlternatingMap_injective
  simp only [toAlternatingMap_domCoprod, toAlternatingMap_add, AlternatingMap.domCoprod_add_left,
    LinearMap.compAlternatingMap_add]

@[simp] lemma domCoprod_add_right [ContinuousAdd G] (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g₁ g₂ : M [⋀^κ]→L[R] G) :
    domCoprod B hB f (g₁ + g₂) = domCoprod B hB f g₁ + domCoprod B hB f g₂ := by
  apply toAlternatingMap_injective
  simp only [toAlternatingMap_domCoprod, toAlternatingMap_add, AlternatingMap.domCoprod_add_right,
    LinearMap.compAlternatingMap_add]

@[simp] lemma domCoprod_smul_left [ContinuousConstSMul R F] [ContinuousConstSMul R W]
    (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2)
    (c : R) (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    domCoprod B hB (c • f) g = c • domCoprod B hB f g := by
  apply toAlternatingMap_injective
  simp only [toAlternatingMap_domCoprod, toAlternatingMap_smul, AlternatingMap.domCoprod_smul_left,
    LinearMap.compAlternatingMap_smul]

@[simp] lemma domCoprod_smul_right [ContinuousConstSMul R G] [ContinuousConstSMul R W]
    (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2)
    (c : R) (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    domCoprod B hB f (c • g) = c • domCoprod B hB f g := by
  apply toAlternatingMap_injective
  simp only [toAlternatingMap_domCoprod, toAlternatingMap_smul, AlternatingMap.domCoprod_smul_right,
    LinearMap.compAlternatingMap_smul]

/-- Pullback commutes with exterior multiplication. -/
lemma domCoprod_compContinuousLinearMap {M' : Type*}
    [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
    (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) (A : M' →L[R] M) :
    domCoprod B hB (f.compContinuousLinearMap A) (g.compContinuousLinearMap A) =
      (domCoprod B hB f g).compContinuousLinearMap A := by
  ext v
  simp only [domCoprod_apply, compContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro σ _
  induction σ using Quotient.inductionOn' with | h σ => rfl

@[simp] lemma domCoprod_pairing_add (B C : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (hC : Continuous fun p : F × G => C p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    domCoprod (B + C) (hB.add hC) f g = domCoprod B hB f g + domCoprod C hC f g := by
  ext v
  exact congrArg (fun L : F ⊗[R] G →ₗ[R] W =>
    L (f.toAlternatingMap.domCoprod g.toAlternatingMap v))
    ((TensorProduct.lift.equiv (RingHom.id R) F G W).map_add B C)

@[simp] lemma domCoprod_pairing_smul [ContinuousConstSMul R W]
    (c : R) (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    domCoprod (c • B) ((continuous_const_smul c).comp hB) f g = c • domCoprod B hB f g := by
  ext v
  exact congrArg (fun L : F ⊗[R] G →ₗ[R] W =>
    L (f.toAlternatingMap.domCoprod g.toAlternatingMap v))
    ((TensorProduct.lift.equiv (RingHom.id R) F G W).map_smul c B)

/-- An empty right block contributes one shuffle, so exterior multiplication is just pairing. -/
lemma domCoprod_apply_of_isEmpty_right [IsEmpty κ] (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) (v : ι ⊕ κ → M) :
    domCoprod B hB f g v = B (f (v ∘ Sum.inl)) (g (v ∘ Sum.inr)) :=
  (congrArg (TensorProduct.lift B) (AlternatingMap.domCoprod_apply_of_isEmpty_right _ _ v)).trans
    (TensorProduct.lift.tmul _ _)

/-- An empty left block contributes one shuffle, so exterior multiplication is just pairing. -/
lemma domCoprod_apply_of_isEmpty_left [IsEmpty ι] (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) (v : ι ⊕ κ → M) :
    domCoprod B hB f g v = B (f (v ∘ Sum.inl)) (g (v ∘ Sum.inr)) :=
  (congrArg (TensorProduct.lift B) (AlternatingMap.domCoprod_apply_of_isEmpty_left _ _ v)).trans
    (TensorProduct.lift.tmul _ _)

end ContinuousAlternatingMap
