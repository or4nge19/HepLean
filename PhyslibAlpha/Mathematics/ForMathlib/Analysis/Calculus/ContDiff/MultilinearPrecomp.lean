/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Smoothness of multilinear precomposition

Precomposing a continuous multilinear map with continuous linear maps `f i` in the slots is the
continuous multilinear map `compContinuousLinearMapContinuousMultilinear` evaluated at `f`, hence
continuously polynomial in `f` (`cpolynomialAt_compContinuousLinearMapL`).

## i. Overview

On the diagonal
`fun _ ↦ f` it is a homogeneous polynomial of degree `card ι` in `f`, so `C^n` for every `n`, `ω`
included, over any nontrivially normed field (`contDiff_compContinuousLinearMapL`). The diagonal
is the continuous linear map `ContinuousLinearMap.diagCLM`.

## ii. Key results

* `ContinuousLinearMap.diagCLM`
* `ContinuousLinearMap.diagCLM_apply`
* `cpolynomialAt_compContinuousLinearMapL`
* `contDiff_compContinuousLinearMapL`

## iii. Table of contents

- A. Smoothness of multilinear precomposition

## iv. References

* `Mathlib.Analysis.Analytic.Composition`
* `Mathlib.Analysis.Analytic.Linear`
* `Mathlib.Analysis.Calculus.ContDiff.CPolynomial`
-/

/-!
## A. Smoothness of multilinear precomposition
-/

@[expose] public section

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

section Diag

variable {R X : Type*} [Semiring R] [TopologicalSpace X] [AddCommMonoid X] [Module R X]

/-- The diagonal `x ↦ (fun _ ↦ x)`, the continuous `LinearMap.const`
(`ContinuousLinearMap.const` is the constant map into `C(α, X)`). -/
def ContinuousLinearMap.diagCLM : X →L[R] (ι → X) :=
  ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id R X

@[simp] lemma ContinuousLinearMap.diagCLM_apply (x : X) (i : ι) :
    ContinuousLinearMap.diagCLM (R := R) (ι := ι) x i = x :=
  rfl

end Diag

namespace ContinuousMultilinearMap

variable [Fintype ι]

/-- Precomposition of continuous multilinear maps is continuously polynomial in the family of
linear maps: it is `compContinuousLinearMapContinuousMultilinear` evaluated at that family. -/
lemma cpolynomialAt_compContinuousLinearMapL {E₁ E₂ : ι → Type*}
    [∀ i, NormedAddCommGroup (E₁ i)] [∀ i, NormedSpace 𝕜 (E₁ i)]
    [∀ i, NormedAddCommGroup (E₂ i)] [∀ i, NormedSpace 𝕜 (E₂ i)] (f₀ : ∀ i, E₁ i →L[𝕜] E₂ i) :
    CPolynomialAt 𝕜 (fun f : ∀ i, E₁ i →L[𝕜] E₂ i ↦
      compContinuousLinearMapL (𝕜 := 𝕜) (E := E₁) (E₁ := E₂) (F := G) f) f₀ :=
  (compContinuousLinearMapContinuousMultilinear 𝕜 E₁ E₂ G).cpolynomialAt

/-- Precomposition of continuous multilinear maps is `C^n` in the linear map, for every `n` and
with no characteristic hypothesis. -/
lemma contDiff_compContinuousLinearMapL {n : ℕ∞ω} :
    ContDiff 𝕜 n fun f : E →L[𝕜] F ↦
      compContinuousLinearMapL (𝕜 := 𝕜)
        (E := fun _ : ι ↦ E) (E₁ := fun _ : ι ↦ F) (F := G) fun _ ↦ f :=
  contDiff_iff_contDiffAt.2 fun f₀ ↦
    ((cpolynomialAt_compContinuousLinearMapL (E₁ := fun _ : ι ↦ E) (E₂ := fun _ : ι ↦ F) (G := G)
      (ContinuousLinearMap.diagCLM f₀)).comp
      ((ContinuousLinearMap.diagCLM (R := 𝕜) (ι := ι) (X := E →L[𝕜] F)).cpolynomialAt
        f₀)).contDiffAt

end ContinuousMultilinearMap
