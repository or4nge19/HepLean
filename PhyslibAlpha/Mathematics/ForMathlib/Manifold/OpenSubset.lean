/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Tangent maps on open subsets

Restriction preserves tangent maps, and constant coordinate fields on open patches commute.

## i. Overview

Open subsets carry the charts of the ambient manifold. This identifies the derivative of
a restriction, including at a point of non-differentiability. In a model space constant
fields pull back to constant fields along the inclusion, so the coordinate fields commute.

## ii. Key results

- `mfderiv_comp_subtypeVal` computes the derivative of a restriction.
- `TopologicalSpace.Opens.mlieBracket_const` gives the vanishing Lie bracket.

## iii. Table of contents

- A. Derivatives of restrictions
- B. Constant vector fields

## iv. References

- Mathlib, `Geometry.Manifold.VectorField.LieBracket`.

-/

@[expose] public section

/-!

## A. Derivatives of restrictions

-/

open Set TopologicalSpace

open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Restriction

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A map is differentiable at a point of an open subset iff its restriction to the subset is. -/
lemma mdifferentiableAt_comp_subtypeVal_iff {U : Opens M} {f : M → M'} {x : U} :
    MDifferentiableAt I I' (f ∘ Subtype.val) x ↔ MDifferentiableAt I I' f x :=
  (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val f x).symm

/-- **The tangent map of a restriction to an open subset** is the tangent map of the map. -/
lemma mfderiv_comp_subtypeVal {U : Opens M} (f : M → M') (x : U) :
    mfderiv I I' (f ∘ Subtype.val) x = mfderiv I I' f x := by
  by_cases hf : MDifferentiableAt I I' f x
  · rw [(mdifferentiableAt_comp_subtypeVal_iff.2 hf).mfderiv, hf.mfderiv]
    apply congrArg (fun D : E →L[𝕜] E' =>
      (tangentSpaceCastModel I' (f x)).symm.toContinuousLinearMap.comp
        (D.comp (tangentSpaceCastModel I x).toContinuousLinearMap))
    refine Filter.EventuallyEq.fderivWithin_eq_of_mem ?_
      (extChartAt_target_subset_range x (mem_extChartAt_target x))
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with w hw
    rw [extChartAt_target] at hw
    exact congrArg (fun p ↦ extChartAt I' (f x) (f p))
      ((chartAt H (x : M)).subtypeRestr_symm_apply ⟨x⟩ hw.1)
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt (mt mdifferentiableAt_comp_subtypeVal_iff.1 hf)]
    rfl
end Restriction

/-!

## B. Constant vector fields

-/

namespace TopologicalSpace.Opens

open VectorField FiberBundle Bundle

variable {U : Opens E}

/-- The canonical tangent frame of an open subset of the model space is constant. -/
lemma symmL_trivializationAt_apply (x₀ x : U) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(𝕜, E)) x₀).symmL 𝕜 x v = v := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (b₀ := x₀) (b := x) (mem_chart_source E x)]
  exact (tangentBundleCore 𝓘(𝕜, E) U).coordChange_self _ _ (mem_chart_source E x) v

/-- The inverse trivialization identifies the same vector at every point of the patch. -/
lemma symm_trivializationAt_apply (x₀ x : U) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(𝕜, E)) x₀).symm x v = v :=
  (Trivialization.symmL_apply (R := 𝕜) _ (mem_chart_source E x) v).symm.trans
    (symmL_trivializationAt_apply x₀ x v)

/-- Extending a tangent vector by the canonical trivialization gives the constant field. -/
lemma extend_eq_const (x : U) (v : TangentSpace 𝓘(𝕜, E) x) :
    extend E v = fun _ : U ↦ v := by
  let w := (trivializationAt E (TangentSpace 𝓘(𝕜, E)) x ⟨x, v⟩).2
  funext y
  exact (symm_trivializationAt_apply (𝕜 := 𝕜) x y w).trans
    ((symm_trivializationAt_apply (𝕜 := 𝕜) x x w).symm.trans (extend_apply_self E v))

/-- Along the inclusion pullback acts by restriction, including on nonsmooth fields. -/
lemma mpullback_subtypeVal (V : Π z : E, TangentSpace 𝓘(𝕜, E) z) :
    mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) (Subtype.val : U → E) V = fun y : U ↦ V y.val := by
  funext y
  have he := mfderiv_comp_subtypeVal (I := 𝓘(𝕜, E)) (I' := 𝓘(𝕜, E)) id y
  simp only [Function.id_comp, mfderiv_id] at he
  rw [mpullback, he]
  exact DFunLike.congr_fun (ContinuousLinearMap.inverse_id (R := 𝕜) (M := E)) (V y.val)

/-- Constant vector fields on an open subset commute. -/
lemma mlieBracket_const [CompleteSpace E] (u v : E) (x : U) :
    mlieBracket 𝓘(𝕜, E) (fun _ : U ↦ u) (fun _ : U ↦ v) x = 0 := by
  let P (w : E) : ∀ z : E, TangentSpace 𝓘(𝕜, E) z := fun _ ↦ w
  have hd (w : E) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt (n := 1) (V := P w)
      (x := x.val)).mpr contDiffAt_const |>.mdifferentiableAt one_ne_zero
  have he := mpullback_mlieBracket (I := 𝓘(𝕜, E)) (I' := 𝓘(𝕜, E))
    (f := (Subtype.val : U → E)) (x₀ := x) (V := P u) (W := P v)
    (hd u) (hd v) (contMDiff_subtype_val (n := minSmoothness 𝕜 2) x) le_rfl
  rw [mpullback_subtypeVal, mpullback_subtypeVal, mpullback_subtypeVal] at he
  refine he.symm.trans ?_
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin,
    lieBracketWithin_univ]
  simp [lieBracket]
  rfl

end TopologicalSpace.Opens
