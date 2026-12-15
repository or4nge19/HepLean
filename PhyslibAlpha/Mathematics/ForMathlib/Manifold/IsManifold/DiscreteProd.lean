/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Charts of a product with a discrete factor

A discrete space `D` is a charted space over any one-point model `F₀`
(`ChartedSpace.ofDiscreteTopology`, a definition, used here as a local instance), so `D × E₀` is
charted over `ModelProd F₀ E₀` and is a disjoint union of copies `{j} × E₀` of the model `E₀`.

## i. Overview

Its extended charts are the sheets: the chart at `(j, z)` does not depend on `z`
(`chartAt_discrete_prod_eq`), reads all of `F₀ × E₀` (`extChartAt_discrete_prod_target`) on the
sheet `{j} × E₀` (`extChartAt_discrete_prod_source`), and has inverse `w ↦ (j, w.2)`
(`extChartAt_discrete_prod_symm`), so it reads the whole sheet
(`extChartAt_discrete_prod_target_inter_preimage`) and its coordinate changes along a sheet are
the identity (`tangentCoordChange_discrete_prod`). A map reading only the second coordinate through
an affine map `z ↦ p + L (0, z)` is smooth with derivative `L` (`hasMFDerivAt_discrete_prod_add`,
`contMDiff_discrete_prod_add`): the tangent space `F₀ × E₀` meets `F₀` only in `0`. With
`F₀ = Fin 0 → ℝ` these are the parameter manifolds of finitely many hyperplanes.

## ii. Key results

* `chartAt_discrete_prod_eq`
* `tangentCoordChange_discrete_prod`
* `hasMFDerivAt_discrete_prod_add`
* `contMDiff_discrete_prod_add`

## iii. Table of contents

- A. Charts of a product with a discrete factor

## iv. References

* `Mathlib.Geometry.Manifold.ContMDiff.Constructions`
* `Mathlib.Geometry.Manifold.ContMDiff.NormedSpace`
* `Mathlib.Geometry.Manifold.MFDeriv.FDeriv`
-/

/-!
## A. Charts of a product with a discrete factor
-/

@[expose] public section

open Set
open scoped Manifold

attribute [local instance] ChartedSpace.ofDiscreteTopology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [Unique F₀]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
  {D : Type*} [TopologicalSpace D] [DiscreteTopology D]

/-- The charts of `D × E₀` do not depend on the second coordinate. -/
lemma chartAt_discrete_prod_eq (j : D) (z : E₀) :
    chartAt (ModelProd F₀ E₀) ((j, z) : D × E₀) = chartAt (ModelProd F₀ E₀) ((j, 0) : D × E₀) := by
  simp [chartAt_self_eq]

/-- The inverse chart of `D × E₀` at `(j, 0)` is `w ↦ (j, w.2)`. -/
lemma extChartAt_discrete_prod_symm (j : D) (w : F₀ × E₀) :
    (extChartAt (𝓘(𝕜, F₀).prod 𝓘(𝕜, E₀)) ((j, 0) : D × E₀)).symm w = (j, w.2) := by
  simp [chartAt_self_eq]
  rfl

/-- The chart of `D × E₀` at `(j, 0)` reads all of the model. -/
lemma extChartAt_discrete_prod_target (j : D) :
    (extChartAt (𝓘(𝕜, F₀).prod 𝓘(𝕜, E₀)) ((j, 0) : D × E₀)).target = univ := by
  simp [chartAt_self_eq]
  exact fun w _ ↦ ⟨Subsingleton.elim _ _, trivial⟩

/-- The chart of `D × E₀` at `(j, 0)` is defined on the sheet `{j} × E₀`. -/
lemma extChartAt_discrete_prod_source (j : D) :
    (extChartAt (𝓘(𝕜, F₀).prod 𝓘(𝕜, E₀)) ((j, 0) : D × E₀)).source = {q | q.1 = j} := by
  simp [chartAt_self_eq]
  ext q
  simp

/-- The chart of `D × E₀` at `(j, 0)` reads the whole sheet `{j} × E₀`. -/
lemma extChartAt_discrete_prod_target_inter_preimage (j : D) :
    (extChartAt (𝓘(𝕜, F₀).prod 𝓘(𝕜, E₀)) ((j, 0) : D × E₀)).target ∩
      (extChartAt (𝓘(𝕜, F₀).prod 𝓘(𝕜, E₀)) ((j, 0) : D × E₀)).symm ⁻¹' {q | q.1 = j} = univ := by
  rw [extChartAt_discrete_prod_target, univ_inter]
  exact eq_univ_of_forall fun w ↦ by
    rw [mem_preimage, extChartAt_discrete_prod_symm]
    rfl

/-- The coordinate changes of `D × E₀` along a sheet are the identity. -/
lemma tangentCoordChange_discrete_prod [IsManifold 𝓘(𝕜, F₀) 1 D] (j : D) (z : E₀)
    (v : F₀ × E₀) :
    tangentCoordChange (𝓘(𝕜, F₀).prod 𝓘(𝕜, E₀)) ((j, 0) : D × E₀) (j, z) (j, z) v = v := by
  have hext : extChartAt (𝓘(𝕜, F₀).prod 𝓘(𝕜, E₀)) ((j, 0) : D × E₀) =
      extChartAt (𝓘(𝕜, F₀).prod 𝓘(𝕜, E₀)) ((j, z) : D × E₀) := by
    simp only [extChartAt, chartAt_discrete_prod_eq (F₀ := F₀) j z]
  rw [tangentCoordChange_def, hext, ← tangentCoordChange_def,
    tangentCoordChange_self (mem_extChartAt_source _)]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The sheet map `(j, z) ↦ p + L (0, z)` of `D × E₀` has derivative `L`. -/
lemma hasMFDerivAt_discrete_prod_add (p : F) (L : F₀ × E₀ →L[𝕜] F) (q : D × E₀) :
    HasMFDerivAt (𝓘(𝕜, F₀).prod 𝓘(𝕜, E₀)) 𝓘(𝕜, F) (fun q : D × E₀ ↦ p + L (0, q.2)) q L := by
  have hA : HasMFDerivAt 𝓘(𝕜, E₀) 𝓘(𝕜, F) (fun z : E₀ ↦ p + L (0, z)) q.2
      (L.comp (ContinuousLinearMap.inr 𝕜 F₀ E₀)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((L.hasFDerivAt.comp q.2
      (hasFDerivAt_prodMk_right (0 : F₀) q.2)).const_add p)
  have hL : (L.comp (ContinuousLinearMap.inr 𝕜 F₀ E₀)).comp
      (ContinuousLinearMap.snd 𝕜 F₀ E₀) = L :=
    ContinuousLinearMap.ext fun w ↦ congrArg L (Prod.ext (Subsingleton.elim _ _) rfl)
  exact hL ▸ hA.comp q (hasMFDerivAt_snd q)

/-- The sheet map `(j, z) ↦ p + L (0, z)` of `D × E₀` is smooth. -/
lemma contMDiff_discrete_prod_add (p : F) (L : F₀ × E₀ →L[𝕜] F) {n : WithTop ℕ∞} :
    ContMDiff (𝓘(𝕜, F₀).prod 𝓘(𝕜, E₀)) 𝓘(𝕜, F) n (fun q : D × E₀ ↦ p + L (0, q.2)) :=
  (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff 𝕜 n fun z : E₀ ↦ p + L (0, z))).comp
    contMDiff_snd
