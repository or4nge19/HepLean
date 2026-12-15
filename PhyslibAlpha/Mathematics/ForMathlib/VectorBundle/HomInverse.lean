/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.NormedSpace

/-!
# Smooth inversion of fibrewise invertible bundle maps

Let `φ` be a `C^n` family of continuous linear maps between the fibres of two vector bundles,
with complete model fibre `F₁`.

## i. Overview

If `φ` is invertible at a point, the family of pointwise inverses
is `C^n` at that point; if it is invertible everywhere, the inverse family is `C^n`. The same holds
for differentiability, and for families of continuous linear equivalences.

**Implementation notes**

In the coordinates given by `contMDiffWithinAt_hom_bundle`, the family is a `C^n` map into
`F₁ →L[𝕜] F₂` that is invertible at the base point, so `ContMDiffWithinAt.clm_inverse` applies.
The coordinates of the inverse family agree everywhere with the pointwise inverse of the
coordinates by `ContinuousLinearMap.inverse_inCoordinates`.

## ii. Key results

* `ContMDiffWithinAt.clm_bundle_inverse`, with `ContMDiffAt`, `ContMDiffOn`, `ContMDiff` and
  `MDifferentiable` versions: pointwise inversion preserves regularity.
* `ContMDiffWithinAt.clm_bundle_symm`: a bundle map that is fibrewise a continuous linear
  equivalence has an inverse of the same regularity.

## iii. Table of contents

- A. `C^n` inversion
- B. Differentiable inversion
- C. Inversion of a fibrewise linear equivalence

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.Hom`
-/

public section

open Bundle Set ContinuousLinearMap Filter
open scoped Manifold Topology

variable {𝕜 B F₁ F₂ M : Type*} {n : WithTop ℕ∞}
  {E₁ : B → Type*} {E₂ : B → Type*} [NontriviallyNormedField 𝕜]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module 𝕜 (E₂ x)] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  {b : M → B} {φ : ∀ x, E₁ (b x) →L[𝕜] E₂ (b x)} {s : Set M} {x₀ : M}

/-!
## A. `C^n` inversion
-/

/-- Pointwise inversion of a `C^n` fibrewise family of continuous linear maps is `C^n` within a
set, at a point where the family is invertible. -/
lemma ContMDiffWithinAt.clm_bundle_inverse [CompleteSpace F₁]
    (hφ : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (F₁ →L[𝕜] F₂) (b x) (φ x)) s x₀)
    (hinv : (φ x₀).IsInvertible) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (F₂ →L[𝕜] F₁) (b x)
        (inverse (φ x))) s x₀ := by
  obtain ⟨hb, hrep⟩ := (contMDiffWithinAt_hom_bundle _).mp hφ
  refine (contMDiffWithinAt_hom_bundle _).mpr ⟨hb, ?_⟩
  rw [← funext fun x ↦ inverse_inCoordinates (x₀ := b x₀) (y₀ := b x₀) (φ x)]
  exact hrep.clm_inverse ((isInvertible_inCoordinates_iff
    (FiberBundle.mem_baseSet_trivializationAt' _) (FiberBundle.mem_baseSet_trivializationAt' _)).2
    hinv)

/-- Pointwise inversion of a `C^n` fibrewise family of continuous linear maps, invertible at the
base point, is `C^n` at that point. -/
lemma ContMDiffAt.clm_bundle_inverse [CompleteSpace F₁]
    (hφ : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (F₁ →L[𝕜] F₂) (b x) (φ x)) x₀)
    (hinv : (φ x₀).IsInvertible) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (F₂ →L[𝕜] F₁) (b x)
        (inverse (φ x))) x₀ := by
  rw [← contMDiffWithinAt_univ] at hφ ⊢
  exact hφ.clm_bundle_inverse hinv

/-- Pointwise inversion of a `C^n` fibrewise family of continuous linear maps, invertible on a set,
is `C^n` on that set. -/
lemma ContMDiffOn.clm_bundle_inverse [CompleteSpace F₁]
    (hφ : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (F₁ →L[𝕜] F₂) (b x) (φ x)) s)
    (hinv : ∀ x ∈ s, (φ x).IsInvertible) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (F₂ →L[𝕜] F₁) (b x)
        (inverse (φ x))) s :=
  fun x hx ↦ (hφ x hx).clm_bundle_inverse (hinv x hx)

/-- Pointwise inversion of a `C^n` everywhere-invertible fibrewise family of continuous linear maps
is `C^n`. -/
lemma ContMDiff.clm_bundle_inverse [CompleteSpace F₁]
    (hφ : ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (F₁ →L[𝕜] F₂) (b x) (φ x)))
    (hinv : ∀ x, (φ x).IsInvertible) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (F₂ →L[𝕜] F₁) (b x)
        (inverse (φ x))) :=
  fun x ↦ (hφ x).clm_bundle_inverse (hinv x)

/-!
## B. Differentiable inversion
-/

/-- Pointwise inversion of a differentiable fibrewise family of continuous linear maps is
differentiable within a set, at a point where the family is invertible. -/
lemma MDifferentiableWithinAt.clm_bundle_inverse [CompleteSpace F₁]
    (hφ : MDifferentiableWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂))
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (F₁ →L[𝕜] F₂) (b x) (φ x)) s x₀)
    (hinv : (φ x₀).IsInvertible) :
    MDifferentiableWithinAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁))
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (F₂ →L[𝕜] F₁) (b x)
        (inverse (φ x))) s x₀ := by
  obtain ⟨hb, hrep⟩ := (mdifferentiableWithinAt_hom_bundle _).mp hφ
  refine (mdifferentiableWithinAt_hom_bundle _).mpr ⟨hb, ?_⟩
  rw [← funext fun x ↦ inverse_inCoordinates (x₀ := b x₀) (y₀ := b x₀) (φ x)]
  exact hrep.clm_inverse ((isInvertible_inCoordinates_iff
    (FiberBundle.mem_baseSet_trivializationAt' _) (FiberBundle.mem_baseSet_trivializationAt' _)).2
    hinv)

/-- Pointwise inversion of a differentiable fibrewise family of continuous linear maps, invertible
at the base point, is differentiable at that point. -/
lemma MDifferentiableAt.clm_bundle_inverse [CompleteSpace F₁]
    (hφ : MDifferentiableAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂))
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (F₁ →L[𝕜] F₂) (b x) (φ x)) x₀)
    (hinv : (φ x₀).IsInvertible) :
    MDifferentiableAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁))
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (F₂ →L[𝕜] F₁) (b x)
        (inverse (φ x))) x₀ := by
  rw [← mdifferentiableWithinAt_univ] at hφ ⊢
  exact hφ.clm_bundle_inverse hinv

/-- Pointwise inversion of a differentiable fibrewise family of continuous linear maps, invertible
on a set, is differentiable on that set. -/
lemma MDifferentiableOn.clm_bundle_inverse [CompleteSpace F₁]
    (hφ : MDifferentiableOn IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂))
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (F₁ →L[𝕜] F₂) (b x) (φ x)) s)
    (hinv : ∀ x ∈ s, (φ x).IsInvertible) :
    MDifferentiableOn IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁))
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (F₂ →L[𝕜] F₁) (b x)
        (inverse (φ x))) s :=
  fun x hx ↦ (hφ x hx).clm_bundle_inverse (hinv x hx)

/-- Pointwise inversion of a differentiable everywhere-invertible fibrewise family of continuous
linear maps is differentiable. -/
lemma MDifferentiable.clm_bundle_inverse [CompleteSpace F₁]
    (hφ : MDifferentiable IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂))
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (F₁ →L[𝕜] F₂) (b x) (φ x)))
    (hinv : ∀ x, (φ x).IsInvertible) :
    MDifferentiable IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁))
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (F₂ →L[𝕜] F₁) (b x)
        (inverse (φ x))) :=
  fun x ↦ (hφ x).clm_bundle_inverse (hinv x)

/-!
## C. Inversion of a fibrewise linear equivalence
-/

variable (ψ : ∀ x : B, E₁ x ≃L[𝕜] E₂ x) {t : Set B} {y₀ : B}

/-- A `C^n` bundle map that is fibrewise a continuous linear equivalence has a `C^n` inverse. -/
lemma ContMDiffWithinAt.clm_bundle_symm [CompleteSpace F₁]
    (hψ : ContMDiffWithinAt IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ψ x)) t y₀) :
    ContMDiffWithinAt IB (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun y ↦ E₂ y →L[𝕜] E₁ y) x (ψ x).symm) t y₀ := by
  simpa [inverse_equiv] using hψ.clm_bundle_inverse (b := id) (isInvertible_equiv (f := ψ y₀))

/-- A `C^n` bundle map that is fibrewise a continuous linear equivalence has a `C^n` inverse. -/
lemma ContMDiffAt.clm_bundle_symm [CompleteSpace F₁]
    (hψ : ContMDiffAt IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ψ x)) y₀) :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun y ↦ E₂ y →L[𝕜] E₁ y) x (ψ x).symm) y₀ := by
  simpa [inverse_equiv] using hψ.clm_bundle_inverse (b := id) (isInvertible_equiv (f := ψ y₀))

/-- A `C^n` bundle map that is fibrewise a continuous linear equivalence has a `C^n` inverse. -/
lemma ContMDiffOn.clm_bundle_symm [CompleteSpace F₁]
    (hψ : ContMDiffOn IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ψ x)) t) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun y ↦ E₂ y →L[𝕜] E₁ y) x (ψ x).symm) t :=
  fun y hy ↦ ContMDiffWithinAt.clm_bundle_symm ψ (hψ y hy)

/-- A `C^n` bundle map that is fibrewise a continuous linear equivalence has a `C^n` inverse. -/
lemma ContMDiff.clm_bundle_symm [CompleteSpace F₁]
    (hψ : ContMDiff IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ψ x))) :
    ContMDiff IB (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun y ↦ E₂ y →L[𝕜] E₁ y) x (ψ x).symm) :=
  fun y ↦ ContMDiffAt.clm_bundle_symm ψ (hψ y)

/-- A differentiable bundle map that is fibrewise a continuous linear equivalence has a
differentiable inverse. -/
lemma MDifferentiableAt.clm_bundle_symm [CompleteSpace F₁]
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂))
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ψ x)) y₀) :
    MDifferentiableAt IB (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁))
      (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun y ↦ E₂ y →L[𝕜] E₁ y) x (ψ x).symm) y₀ := by
  simpa [inverse_equiv] using hψ.clm_bundle_inverse (b := id) (isInvertible_equiv (f := ψ y₀))

/-- A differentiable bundle map that is fibrewise a continuous linear equivalence has a
differentiable inverse. -/
lemma MDifferentiable.clm_bundle_symm [CompleteSpace F₁]
    (hψ : MDifferentiable IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂))
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ψ x))) :
    MDifferentiable IB (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁))
      (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun y ↦ E₂ y →L[𝕜] E₁ y) x (ψ x).symm) :=
  fun y ↦ MDifferentiableAt.clm_bundle_symm ψ (hψ y)
