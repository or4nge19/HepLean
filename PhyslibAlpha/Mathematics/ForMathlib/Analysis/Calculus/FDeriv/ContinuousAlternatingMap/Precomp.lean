/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.CodRestrict
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.MultilinearPrecomp
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Complemented

/-!
# Smoothness of alternating precomposition

`ContinuousAlternatingMap.compContinuousLinearMapCLM f` precomposes an alternating map with `f` in
every slot.

## i. Overview

In the multilinear picture the family `f ↦ compContinuousLinearMapCLM f` is the
diagonal of a continuous multilinear map
(`ContinuousMultilinearMap.contDiff_compContinuousLinearMapL`), hence continuously polynomial of
degree `card ι`. Precomposing distinct slots with distinct maps leaves the
alternating category, so the alternating family is such a diagonal only after the isometric
inclusion into multilinear maps, and regularity has to descend along that inclusion.

All declarations below are in the namespace `ContinuousAlternatingMap`.

* `ambientCompContinuousLinearMap`: multilinear precomposition with `f`, after the inclusion of
  alternating into multilinear maps.

## ii. Key results

* `contDiff_compContinuousLinearMapCLM`: `C^n` for every `n ≤ ∞`, over any nontrivially normed
  field, through the closed range of the inclusion (`LinearIsometry.postcomp_comp_contDiff_iff`).
  Nothing divides by `(card ι)!`.
* `cpolynomialAt_compContinuousLinearMapCLM_of_closedComplemented`,
  `contDiff_compContinuousLinearMapCLM_of_closedComplemented`: continuously polynomial, hence
  `C^n` for every `n`, `ω` included, once the alternating maps are complemented in the
  multilinear maps.
* `contDiff_compContinuousLinearMapCLM_of_neZero`,
  `contDiff_compContinuousLinearMapCLM_of_finiteDimensional`: the two cases in which
  `closedComplemented_range_toContinuousMultilinearMapCLM_of_neZero` and
  `closedComplemented_range_toContinuousMultilinearMapCLM_of_finiteDimensional` supply the
  complement.

## iii. Table of contents

- A. Smoothness of alternating precomposition

## iv. References

* `Mathlib.Analysis.Analytic.Composition`
* `Mathlib.Analysis.Calculus.ContDiff.CPolynomial`
* `Mathlib.Analysis.Normed.Module.Alternating.Basic`
-/

/-!
## A. Smoothness of alternating precomposition
-/

@[expose] public section

open ContinuousLinearMap
open scoped ContDiff

namespace ContinuousAlternatingMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Ambient multilinear precomposition, postcomposed with the alternating inclusion. -/
noncomputable def ambientCompContinuousLinearMap (f : E →L[𝕜] F) :
    (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G :=
  (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : ι ↦ f)).comp
    (toContinuousMultilinearMapCLM (R := 𝕜) (E := F) (F := G))

/-- The ambient precomposition family is continuously polynomial in `f`. -/
lemma cpolynomialAt_ambientCompContinuousLinearMap (f₀ : E →L[𝕜] F) :
    CPolynomialAt 𝕜 (fun f : E →L[𝕜] F ↦ ambientCompContinuousLinearMap (ι := ι) (G := G) f)
      f₀ := by
  have hpost : CPolynomialAt 𝕜
      (⇑((compL 𝕜 (F [⋀^ι]→L[𝕜] G) (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
            (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)).flip
        (toContinuousMultilinearMapCLM (R := 𝕜) (E := F) (F := G))))
      (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : ι ↦ f₀)) :=
    ContinuousLinearMap.cpolynomialAt _ _
  exact hpost.comp_of_eq
    ((ContinuousMultilinearMap.cpolynomialAt_compContinuousLinearMapL (E₁ := fun _ : ι ↦ E)
      (E₂ := fun _ : ι ↦ F) (G := G) (ContinuousLinearMap.diagCLM f₀)).comp
      ((ContinuousLinearMap.diagCLM (R := 𝕜) (ι := ι) (X := E →L[𝕜] F)).cpolynomialAt f₀)) rfl

lemma contDiff_ambientCompContinuousLinearMap {n : ℕ∞ω} :
    ContDiff 𝕜 n fun f : E →L[𝕜] F ↦ ambientCompContinuousLinearMap (ι := ι) (G := G) f :=
  contDiff_iff_contDiffAt.2 fun f₀ ↦ (cpolynomialAt_ambientCompContinuousLinearMap f₀).contDiffAt

/-- The alternating precomposition operator family is `C^n` for every `n ≤ ∞`, over an arbitrary
nontrivially normed field. Characteristic-free: the argument never divides by `(card ι)!`. -/
lemma contDiff_compContinuousLinearMapCLM {n : ℕ∞} :
    ContDiff 𝕜 n fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f : (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) :=
  (LinearIsometry.postcomp_comp_contDiff_iff toContinuousMultilinearMapLI
    isClosed_range_toContinuousMultilinearMap).1 contDiff_ambientCompContinuousLinearMap

/-- Through a continuous left inverse `r` of the inclusion of alternating into multilinear maps,
alternating precomposition factors as `r` after ambient precomposition. -/
lemma compContinuousLinearMapCLM_eq_comp_ambientCompContinuousLinearMap
    {r : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G →L[𝕜] (E [⋀^ι]→L[𝕜] G)}
    (hr : ∀ φ : E [⋀^ι]→L[𝕜] G,
      r (toContinuousMultilinearMapLI (𝕜 := 𝕜) (ι := ι) (E := E) (F := G) φ) = φ)
    (f : E →L[𝕜] F) :
    (compContinuousLinearMapCLM f : (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) =
      r.comp (ambientCompContinuousLinearMap (ι := ι) (G := G) f) := by
  ext φ v
  exact congrArg (fun ψ : E [⋀^ι]→L[𝕜] G ↦ ψ v) (hr (compContinuousLinearMapCLM f φ)).symm

/-- The alternating precomposition operator family is continuously polynomial as soon as the
alternating maps on `E` are complemented in the multilinear maps: a continuous left inverse of the
inclusion carries the ambient family to the alternating one. -/
lemma cpolynomialAt_compContinuousLinearMapCLM_of_closedComplemented
    (h : (toContinuousMultilinearMapCLM 𝕜 : (E [⋀^ι]→L[𝕜] G) →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G).range.ClosedComplemented) (f₀ : E →L[𝕜] F) :
    CPolynomialAt 𝕜 (fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f : (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))) f₀ := by
  obtain ⟨r, hr⟩ := LinearIsometry.exists_leftInverse_of_closedComplemented
    (toContinuousMultilinearMapLI (𝕜 := 𝕜) (ι := ι) (E := E) (F := G)) h
  simp only [compContinuousLinearMapCLM_eq_comp_ambientCompContinuousLinearMap hr]
  exact (ContinuousLinearMap.cpolynomialAt
    (E := (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)
    (F := (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) (compL 𝕜 _ _ _ r) _).comp
    (cpolynomialAt_ambientCompContinuousLinearMap f₀)

/-- The alternating precomposition operator family is `C^n` for every `n`, `ω` included, as soon
as the alternating maps on `E` are complemented in the multilinear maps. -/
lemma contDiff_compContinuousLinearMapCLM_of_closedComplemented
    (h : (toContinuousMultilinearMapCLM 𝕜 : (E [⋀^ι]→L[𝕜] G) →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G).range.ClosedComplemented) {n : ℕ∞ω} :
    ContDiff 𝕜 n fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f : (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) :=
  contDiff_iff_contDiffAt.2 fun f₀ ↦
    (cpolynomialAt_compContinuousLinearMapCLM_of_closedComplemented h f₀).contDiffAt

open scoped Nat in
/-- When `(card ι)!` is nonzero in `𝕜`, alternating precomposition is `C^n` for every `n`, `ω`
included: the normalised alternatization is the complement. Nothing is asked of `E`, `F` or `G`. -/
lemma contDiff_compContinuousLinearMapCLM_of_neZero [NeZero ((Fintype.card ι)! : 𝕜)]
    {n : ℕ∞ω} :
    ContDiff 𝕜 n fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f : (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) :=
  contDiff_compContinuousLinearMapCLM_of_closedComplemented
    closedComplemented_range_toContinuousMultilinearMapCLM_of_neZero

/-- On a finite-dimensional source over a complete field, alternating precomposition is `C^n` for
every `n`, `ω` included, in every characteristic: a determinant expansion is the complement. -/
lemma contDiff_compContinuousLinearMapCLM_of_finiteDimensional [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 E] {n : ℕ∞ω} :
    ContDiff 𝕜 n fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f : (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) :=
  contDiff_compContinuousLinearMapCLM_of_closedComplemented
    closedComplemented_range_toContinuousMultilinearMapCLM_of_finiteDimensional

/-- Postcomposition of alternating maps is `C^n` in the postcomposed linear map, for every `n`.
The proof is `ContinuousLinearMap.contDiff`; the statement is kept because instantiating it at an
operator space `F := F' →L[𝕜] G'` is what supplies the normed structure of the operator space
between the alternating spaces, which `(compContinuousAlternatingMapCLM 𝕜 E F G).contDiff` does
not elaborate there. -/
lemma contDiff_compContinuousAlternatingMapCLM {n : ℕ∞ω} :
    ContDiff 𝕜 n (compContinuousAlternatingMapCLM (ι := ι) 𝕜 E F G) :=
  ContinuousLinearMap.contDiff _

end ContinuousAlternatingMap
