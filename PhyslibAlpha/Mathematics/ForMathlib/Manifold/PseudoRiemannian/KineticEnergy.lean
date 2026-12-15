/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.FiberDerivative

/-!
# Fibre derivative of kinetic energy

On a real vector bundle with a pseudo-inner product on each fibre, the fibre derivative of the
kinetic energy `v ↦ ⟪v, v⟫ / 2` is the covector `⟪v, ·⟫`.

## i. Overview

The pseudo-inner products may vary
arbitrarily with the base point, since the derivative is taken in one fibre.

## ii. Key results

* `PseudoInnerProductSpace.hasFDerivAt_inner_self_div_two`: in a pseudo-inner product space, the
  derivative of `w ↦ ⟪w, w⟫ / 2` at `v` is `⟪v, ·⟫`.
* `Bundle.fiberDeriv_inner_self_div_two`: the fibre derivative of `v ↦ ⟪v, v⟫ / 2` is `⟪v, ·⟫`.

## iii. Table of contents

- A. Fibre derivative of kinetic energy

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical`
* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.FiberDerivative`
-/

/-!
## A. Fibre derivative of kinetic energy
-/

public section

namespace PseudoInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]

/-- The derivative of kinetic energy in a real pseudo-inner product space is its metric covector. -/
lemma hasFDerivAt_inner_self_div_two (v : V) :
    HasFDerivAt (fun w : V ↦ pseudoInner ℝ w w / 2) (pseudoInnerSL (𝕜 := ℝ) v) v := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := pseudoInnerSL (𝕜 := ℝ)
  have hd := (((2 : ℝ)⁻¹ • B).hasFDerivAt_apply_self v)
  have he : (((2 : ℝ)⁻¹ • B) v + ((2 : ℝ)⁻¹ • B).flip v) = pseudoInnerSL (𝕜 := ℝ) v := by
    ext w
    change (2 : ℝ)⁻¹ * pseudoInnerSL v w + (2 : ℝ)⁻¹ * pseudoInnerSL w v = pseudoInnerSL v w
    simp only [pseudoInnerSL_apply, real_pseudoInner_comm v w]
    ring
  refine (hd.congr_fderiv he).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  change pseudoInner ℝ w w / 2 = (2 : ℝ)⁻¹ * pseudoInnerSL w w
  rw [pseudoInnerSL_apply, div_eq_inv_mul]

end PseudoInnerProductSpace

open Bundle PseudoInnerProductSpace
open scoped Bundle

/-- The fibre derivative of kinetic energy is the metric covector on each fibre. -/
lemma Bundle.fiberDeriv_inner_self_div_two {B F : Type*} {V : B → Type*}
    [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [∀ x, PseudoInnerProductSpace ℝ (V x)]
    (v : TotalSpace F V) :
    fiberDeriv (fun w : TotalSpace F V ↦ pseudoInner ℝ w.2 w.2 / 2) v =
      pseudoInnerSL (𝕜 := ℝ) v.2 := by
  let Q (x : B) : V x →L[ℝ] V x →L[ℝ] ℝ := (2 : ℝ)⁻¹ • (pseudoInnerSL (𝕜 := ℝ) (E := V x))
  have h (w : TotalSpace F V) : pseudoInner ℝ w.2 w.2 / 2 = Q w.proj w.2 w.2 := by
    change pseudoInner ℝ w.2 w.2 / 2 = (2 : ℝ)⁻¹ * PseudoInnerProductSpace.pseudoInnerSL w.2 w.2
    rw [PseudoInnerProductSpace.pseudoInnerSL_apply, div_eq_inv_mul]
  ext u
  rw [funext h, fiberDeriv_quadratic_apply]
  change (2 : ℝ)⁻¹ * PseudoInnerProductSpace.pseudoInnerSL v.2 u +
    (2 : ℝ)⁻¹ * PseudoInnerProductSpace.pseudoInnerSL u v.2 =
      PseudoInnerProductSpace.pseudoInnerSL v.2 u
  simp only [PseudoInnerProductSpace.pseudoInnerSL_apply, real_pseudoInner_comm v.2 u]
  ring
