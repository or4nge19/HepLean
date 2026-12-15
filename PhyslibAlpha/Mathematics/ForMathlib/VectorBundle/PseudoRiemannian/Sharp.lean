/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.HomInverse
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Flat

/-!
# Raising an index in a pseudo-Riemannian bundle

In a `C^n` pseudo-Riemannian bundle with finite-dimensional fibres, raising an index,
`PseudoInnerProductSpace.sharpL`, is a `C^n` section of `Hom(E⋆, E)`: the inverse of a `C^n`
fibrewise isomorphism is `C^n`.

## i. Overview

It sends `C^n` covector fields to `C^n` sections.

## ii. Key results

* `Bundle.contMDiff_sharpL`: raising an index is a `C^n` section of `Hom(E⋆, E)`.
* `ContMDiffWithinAt.sharpL_bundle`, `MDifferentiableWithinAt.sharpL_bundle`: index raising sends
  `C^n` (differentiable) covector fields to `C^n` (differentiable) sections.

## iii. Table of contents

- A. Smoothness of index raising

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.HomInverse`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Flat`
-/

@[expose] public section

open Bundle ContinuousLinearMap ENat Filter Module Set
open scoped Manifold Bundle Topology ContDiff

namespace Bundle

/-!
## A. Smoothness of index raising
-/

section Sharp

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, T2Space (E x)] [∀ x, FiniteDimensional ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

variable (IB n F E) in
/-- Index raising is a smooth section of `Hom(E⋆, E)`.

This is `ContMDiff.clm_bundle_symm` applied to `♭ = ♯⁻¹`: no metric-specific argument is involved,
only that inverting a smooth fibrewise isomorphism is smooth. -/
lemma contMDiff_sharpL [h : IsContMDiffPseudoRiemannianBundle IB n F E] :
    ContMDiff IB (IB.prod 𝓘(ℝ, (F →L[ℝ] ℝ) →L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' ((F →L[ℝ] ℝ) →L[ℝ] F)
        (E := fun z : B ↦ (E z →L[ℝ] ℝ) →L[ℝ] E z) y
        (PseudoInnerProductSpace.sharpL (E y))) := by
  refine ContMDiff.clm_bundle_symm (fun y ↦ (PseudoInnerProductSpace.sharpEquiv (E y)).symm) ?_
  have hEq : ∀ y : B,
      (((PseudoInnerProductSpace.sharpEquiv (E y)).symm : E y ≃L[ℝ] (E y →L[ℝ] ℝ)) :
        E y →L[ℝ] (E y →L[ℝ] ℝ)) = PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := (E y)) :=
    fun _ ↦ rfl
  simpa only [hEq] using contMDiff_pseudoInnerSL IB n F E

variable
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {b : M → B} {η : ∀ x, E (b x) →L[ℝ] ℝ} {s : Set M} {x : M}

/-- Index raising sends smooth covector fields to smooth vector fields. -/
lemma _root_.ContMDiffWithinAt.sharpL_bundle [IsContMDiffPseudoRiemannianBundle IB n F E]
    (hη : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m) (η m)) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ TotalSpace.mk' F (b m) (PseudoInnerProductSpace.sharpL (E (b m)) (η m))) s x := by
  have hb : ContMDiffWithinAt IM IB n b s x :=
    (contMDiffWithinAt_totalSpace_iff.mp hη).1
  exact ContMDiffWithinAt.clm_bundle_apply (F₁ := F →L[ℝ] ℝ) (F₂ := F)
    (E₁ := fun y : B ↦ E y →L[ℝ] ℝ) (E₂ := E)
    (ContMDiffAt.comp_contMDiffWithinAt x (contMDiff_sharpL IB n F E).contMDiffAt hb) hη

/-- Index raising sends smooth covector fields to smooth vector fields. -/
lemma _root_.ContMDiffAt.sharpL_bundle [IsContMDiffPseudoRiemannianBundle IB n F E]
    (hη : ContMDiffAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m) (η m)) x) :
    ContMDiffAt IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ TotalSpace.mk' F (b m) (PseudoInnerProductSpace.sharpL (E (b m)) (η m))) x :=
  ContMDiffWithinAt.sharpL_bundle hη

/-- Index raising sends smooth covector fields to smooth vector fields. -/
lemma _root_.ContMDiffOn.sharpL_bundle [IsContMDiffPseudoRiemannianBundle IB n F E]
    (hη : ContMDiffOn IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m) (η m)) s) :
    ContMDiffOn IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ TotalSpace.mk' F (b m) (PseudoInnerProductSpace.sharpL (E (b m)) (η m))) s :=
  fun x hx ↦ (hη x hx).sharpL_bundle

/-- Index raising sends smooth covector fields to smooth vector fields. -/
lemma _root_.ContMDiff.sharpL_bundle [IsContMDiffPseudoRiemannianBundle IB n F E]
    (hη : ContMDiff IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m) (η m))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ TotalSpace.mk' F (b m) (PseudoInnerProductSpace.sharpL (E (b m)) (η m))) :=
  fun x ↦ (hη x).sharpL_bundle

/-- Index raising sends differentiable covector fields to differentiable vector fields. -/
lemma _root_.MDifferentiableWithinAt.sharpL_bundle
    [IsContMDiffPseudoRiemannianBundle IB 1 F E]
    (hη : MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m) (η m)) s x) :
    MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ, F))
      (fun m ↦ TotalSpace.mk' F (b m) (PseudoInnerProductSpace.sharpL (E (b m)) (η m))) s x := by
  have hb : MDifferentiableWithinAt IM IB b s x := by
    simp only [mdifferentiableWithinAt_totalSpace] at hη
    exact hη.1
  exact MDifferentiableWithinAt.clm_bundle_apply (F₁ := F →L[ℝ] ℝ) (F₂ := F)
    (E₁ := fun y : B ↦ E y →L[ℝ] ℝ) (E₂ := E)
    (MDifferentiableAt.comp_mdifferentiableWithinAt x
      ((contMDiff_sharpL IB 1 F E).mdifferentiableAt one_ne_zero) hb) hη

/-- Index raising sends differentiable covector fields to differentiable vector fields. -/
lemma _root_.MDifferentiableAt.sharpL_bundle [IsContMDiffPseudoRiemannianBundle IB 1 F E]
    (hη : MDifferentiableAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m) (η m)) x) :
    MDifferentiableAt IM (IB.prod 𝓘(ℝ, F))
      (fun m ↦ TotalSpace.mk' F (b m) (PseudoInnerProductSpace.sharpL (E (b m)) (η m))) x :=
  MDifferentiableWithinAt.sharpL_bundle hη

/-- Index raising sends differentiable covector fields to differentiable vector fields. -/
lemma _root_.MDifferentiableOn.sharpL_bundle [IsContMDiffPseudoRiemannianBundle IB 1 F E]
    (hη : MDifferentiableOn IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m) (η m)) s) :
    MDifferentiableOn IM (IB.prod 𝓘(ℝ, F))
      (fun m ↦ TotalSpace.mk' F (b m) (PseudoInnerProductSpace.sharpL (E (b m)) (η m))) s :=
  fun x hx ↦ (hη x hx).sharpL_bundle

/-- Index raising sends differentiable covector fields to differentiable vector fields. -/
lemma _root_.MDifferentiable.sharpL_bundle [IsContMDiffPseudoRiemannianBundle IB 1 F E]
    (hη : MDifferentiable IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m) (η m))) :
    MDifferentiable IM (IB.prod 𝓘(ℝ, F))
      (fun m ↦ TotalSpace.mk' F (b m) (PseudoInnerProductSpace.sharpL (E (b m)) (η m))) :=
  fun x ↦ (hη x).sharpL_bundle

end Sharp

end Bundle
