/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff

/-!
# Calculus rules for derivatives of vector-valued maps on manifolds

For a map `f : M → F` into a normed space, `mvfderiv I f x : TangentSpace I x →L F` reads the
manifold derivative directly in `F`.

## i. Overview

This file proves its locality, the derivative of a pair, the
product rule for a field of continuous linear maps applied to a field of vectors (the manifold
form of `fderiv_clm_apply`), the product rule for a pseudo-inner product, and the chain rule
through a scalar function.

## ii. Key results

* `Filter.EventuallyEq.mvfderiv_eq`, `Filter.EventuallyEq.mvfderivWithin_eq`: derivatives of maps
  into normed spaces are local, also within a set.
* `mvfderivWithin_of_mem_nhds`: within a neighbourhood the derivative within a set is the
  derivative.
* `mvfderiv_prodMk_apply`: the derivative of a pair is the pair of derivatives.
* `mvfderiv_clm_apply`: `d (L f) = (dL) f + L (df)`; at a constant vector,
  `mvfderiv_clm_apply_const`: `d (L f₀) = (dL) f₀`. Within a set of unique differentiability,
  `HasMFDerivWithinAt.clm_apply` and `mvfderivWithin_clm_apply`.
* `mvfderivWithin_fderivWithin_apply`: on a normed space, differentiating a directional derivative
  within a set gives the second derivative within the set.
* `PseudoInnerProductSpace.mvfderiv_inner_apply`: `d ⟪f, g⟫ = ⟪df, g⟫ + ⟪f, dg⟫`, in every
  signature.
* `mvfderiv_comp_apply_eq_deriv_mul`: `d (g ∘ f) = g'(f) df` for a scalar `g`.

## iii. Table of contents

- A. Calculus rules for derivatives of vector-valued maps on manifolds

## iv. References

* `Mathlib.Geometry.Manifold.MFDeriv.NormedSpace`
* `Mathlib.Analysis.Calculus.Deriv.Basic`
-/

/-!
## A. Calculus rules for derivatives of vector-valued maps on manifolds
-/

public section

open NormedSpace
open scoped Manifold ContDiff Topology

section Calculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {x : M}

/-- Maps into a normed space that agree near a point have the same derivative there. -/
lemma Filter.EventuallyEq.mvfderiv_eq {f g : M → F₁} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv I f x = mvfderiv I g x := by
  ext v
  change fromTangentSpace (f x) (mfderiv I 𝓘(𝕜, F₁) f x v) =
    fromTangentSpace (g x) (mfderiv I 𝓘(𝕜, F₁) g x v)
  rw [h.mfderiv_eq]
  rfl

/-- Maps into a normed space that agree near a point within a set, and at the point, have the
same derivative within the set there. -/
lemma Filter.EventuallyEq.mvfderivWithin_eq {f g : M → F₁} {s : Set M}
    (h : f =ᶠ[𝓝[s] x] g) (hx : f x = g x) :
    mvfderivWithin I f s x = mvfderivWithin I g s x := by
  simp only [mvfderivWithin, h.mfderivWithin_eq hx]
  ext v
  rfl

/-- Within a neighbourhood of the point, the derivative within a set is the derivative. -/
lemma mvfderivWithin_of_mem_nhds {f : M → F₁} {s : Set M} (hs : s ∈ 𝓝 x) :
    mvfderivWithin I f s x = mvfderiv I f x := by
  simp only [mvfderivWithin, mvfderiv, mfderivWithin_of_mem_nhds hs]

/-- The derivative of a pair of maps into normed spaces is the pair of derivatives. -/
lemma mvfderiv_prodMk_apply {f : M → F₁} {g : M → F₂} (hf : MDiffAt f x) (hg : MDiffAt g x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ (f y, g y)) x u = (mvfderiv I f x u, mvfderiv I g x u) := by
  have hp := hf.prodMk_space hg
  have h1 := mvfderiv_comp_apply (g := Prod.fst) (f := fun y ↦ (f y, g y)) x
    differentiableAt_fst.mdifferentiableAt hp u
  have h2 := mvfderiv_comp_apply (g := Prod.snd) (f := fun y ↦ (f y, g y)) x
    differentiableAt_snd.mdifferentiableAt hp u
  simp only [mvfderiv_eq_fderiv, fderiv_fst, fderiv_snd] at h1 h2
  exact Prod.ext h1.symm h2.symm

/-- The product rule for a field of continuous linear maps applied to a field of vectors, the
manifold form of `fderiv_clm_apply`. -/
lemma mvfderiv_clm_apply {L : M → F₁ →L[𝕜] F₂} {f : M → F₁} (hL : MDiffAt L x)
    (hf : MDiffAt f x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ L y (f y)) x u = mvfderiv I L x u (f x) + L x (mvfderiv I f x u) := by
  have hp := hL.prodMk_space hf
  have hΦ := (hasFDerivAt_fst (𝕜 := 𝕜) (p := (L x, f x))).clm_apply
    (hasFDerivAt_snd (𝕜 := 𝕜) (p := (L x, f x)))
  have h := mvfderiv_comp_apply (g := fun q : (F₁ →L[𝕜] F₂) × F₁ ↦ q.1 q.2)
    (f := fun y ↦ (L y, f y)) x hΦ.differentiableAt.mdifferentiableAt hp u
  rw [mvfderiv_eq_fderiv, hΦ.fderiv] at h
  rw [show (fun y ↦ L y (f y)) = (fun q : (F₁ →L[𝕜] F₂) × F₁ ↦ q.1 q.2) ∘ (fun y ↦ (L y, f y))
    from rfl, h, add_comm]
  change _ = (mvfderiv I L x u, mvfderiv I f x u).1 (f x) +
    L x (mvfderiv I L x u, mvfderiv I f x u).2
  rw [← mvfderiv_prodMk_apply hL hf u]
  rfl

/-- The product rule within a set for a field of continuous linear maps applied to a field of
vectors, the manifold form of `HasFDerivWithinAt.clm_apply`. -/
lemma HasMFDerivWithinAt.clm_apply {L : M → F₁ →L[𝕜] F₂} {f : M → F₁} {s : Set M}
    {L' : E →L[𝕜] F₁ →L[𝕜] F₂} {f' : E →L[𝕜] F₁}
    (hL : HasMFDerivWithinAt I 𝓘(𝕜, F₁ →L[𝕜] F₂) L s x L')
    (hf : HasMFDerivWithinAt I 𝓘(𝕜, F₁) f s x f') :
    HasMFDerivWithinAt I 𝓘(𝕜, F₂) (fun y ↦ L y (f y)) s x
      ((L x).comp f' + L'.flip (f x) : E →L[𝕜] F₂) :=
  ⟨hL.1.clm_apply hf.1, by simpa only [mfld_simps] using! hL.2.clm_apply hf.2⟩

/-- The product rule within a set of unique differentiability for a field of continuous linear
maps applied to a field of vectors: `d (L f) = (dL) f + L (df)`. -/
lemma mvfderivWithin_clm_apply {L : M → F₁ →L[𝕜] F₂} {f : M → F₁} {s : Set M}
    (hs : UniqueMDiffWithinAt I s x) (hL : MDifferentiableWithinAt I 𝓘(𝕜, F₁ →L[𝕜] F₂) L s x)
    (hf : MDifferentiableWithinAt I 𝓘(𝕜, F₁) f s x) (u : TangentSpace I x) :
    mvfderivWithin I (fun y ↦ L y (f y)) s x u =
      mvfderivWithin I L s x u (f x) + L x (mvfderivWithin I f s x u) := by
  have h := (hL.hasMFDerivWithinAt.clm_apply hf.hasMFDerivWithinAt).mfderivWithin hs
  simp only [mvfderivWithin, ContinuousLinearMap.comp_apply, h]
  rw [add_comm]
  rfl

/-- Differentiating a field of linear maps at a fixed vector: `d (L · f₀) = (dL) f₀`. -/
lemma mvfderiv_clm_apply_const {L : M → F₁ →L[𝕜] F₂} (hL : MDiffAt L x) (f₀ : F₁)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ L y f₀) x u = mvfderiv I L x u f₀ := by
  have h := mvfderiv_clm_apply hL (mdifferentiableAt_const (c := f₀)) u
  rw [mvfderiv_const] at h
  exact h.trans (by simp)

/-- The chain rule for a scalar function of a scalar-valued function: `d(g ∘ f) = g'(f) df`. -/
lemma mvfderiv_comp_apply_eq_deriv_mul {g : 𝕜 → 𝕜} {f : M → 𝕜}
    (hg : DifferentiableAt 𝕜 g (f x)) (hf : MDiffAt f x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g (f y)) x v = deriv g (f x) * mvfderiv I f x v := by
  have h : mvfderiv I (fun y ↦ g (f y)) x v = fderiv 𝕜 g (f x) (mvfderiv I f x v) := by
    refine (mvfderiv_comp_apply x hg.mdifferentiableAt hf v).trans ?_
    rw [mvfderiv_eq_fderiv]
    rfl
  rw [h, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- On a normed space, the derivative within `U` of a directional derivative `y ↦ ∂_c h y` within
`U` is the second derivative of `h` within `U`, wherever the derivative of `h` within `U` is
differentiable within `U`. -/
lemma mvfderivWithin_fderivWithin_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {h : E' → F₁} {U : Set E'} {q : E'} (hU : UniqueDiffWithinAt 𝕜 U q)
    (hh : DifferentiableWithinAt 𝕜 (fderivWithin 𝕜 h U) U q) (c d : E') :
    mvfderivWithin 𝓘(𝕜, E') (fun y ↦ fderivWithin 𝕜 h U y c) U q
        ((fromTangentSpace (𝕜 := 𝕜) q).symm d) =
      fderivWithin 𝕜 (fderivWithin 𝕜 h U) U q d c := by
  have h := fderivWithin_clm_apply hU hh (differentiableWithinAt_const c)
  rw [fderivWithin_const_apply, ContinuousLinearMap.comp_zero, zero_add] at h
  rw [mvfderivWithin_eq_fderivWithin]
  exact DFunLike.congr_fun h d

end Calculus

section Inner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W] {x : M}

/-- The product rule for the pairing of two maps into a pseudo-inner product space. -/
lemma PseudoInnerProductSpace.mvfderiv_inner_apply {f g : M → W} (hf : MDiffAt f x)
    (hg : MDiffAt g x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ pseudoInner ℝ (f y) (g y)) x u =
      pseudoInner ℝ (mvfderiv I f x u) (g x) + pseudoInner ℝ (f x) (mvfderiv I g x u) := by
  let B : W →L[ℝ] W →L[ℝ] ℝ := pseudoInnerSL (𝕜 := ℝ) (E := W)
  have hBf : MDiffAt (fun y ↦ B (f y)) x := B.differentiableAt.comp_mdifferentiableAt hf
  have hB : mvfderiv I (fun y ↦ B (f y)) x u = B (mvfderiv I f x u) := by
    have h := mvfderiv_comp_apply (g := B) (f := f) x B.differentiableAt.mdifferentiableAt hf u
    rw [mvfderiv_eq_fderiv, B.fderiv] at h
    exact h
  simp only [← PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ)]
  change mvfderiv I (fun y ↦ B (f y) (g y)) x u =
    B (mvfderiv I f x u) (g x) + B (f x) (mvfderiv I g x u)
  rw [mvfderiv_clm_apply hBf hg u, hB]

end Inner
