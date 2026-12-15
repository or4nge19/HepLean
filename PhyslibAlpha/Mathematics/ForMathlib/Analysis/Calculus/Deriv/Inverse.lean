/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Darboux
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The inverse of a function with nonvanishing derivative on an open interval

A real function with a nonvanishing derivative at every point of a convex set `U` has a
derivative of constant sign there (Darboux, `hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne`),
so it is strictly monotone or strictly antitone.

## i. Overview

If `U` is open, its image `f '' U` is open (by the
intermediate value theorem). The inverse `Function.invFunOn f U` is then strictly monotone or
antitone on `f '' U` with open image `U`, hence continuous
(`StrictMonoOn.continuousAt_of_image_mem_nhds`, through `z ↦ -z` in the antitone case), and the easy
half of the inverse function theorem (`HasDerivAt.of_local_left_inverse`) gives its derivative
`1 / f'`. Mathlib has the local version (`HasStrictDerivAt.to_localInverse`); here the inverse is
one function on the whole image.

**Implementation notes**

Convexity and `f' ≠ 0` are needed for injectivity: `x ↦ x²` on `(-1, 1)` is not injective, nor
is the map equal to `x` on `(0, 1)` and to `x - 2` on `(2, 3)`.

## ii. Key results

* `strictMonoOn_or_strictAntiOn_of_hasDerivAt_ne_zero`: on a convex set the function is strictly
  monotone or strictly antitone.
* `isOpen_image_of_hasDerivAt_ne_zero`: the image of an open convex set is open.
* `hasDerivAt_invFunOn_of_hasDerivAt_ne_zero`: **the inverse is differentiable on the image, with
  derivative `(f' (g y))⁻¹`**, together with the two inverse identities.

## iii. Table of contents

- A. The inverse of a function with nonvanishing derivative on an open interval

## iv. References

* `Mathlib.Analysis.Calculus.Darboux`
* `Mathlib.Analysis.Calculus.Deriv.Inverse`
* `Mathlib.Analysis.Calculus.Deriv.MeanValue`
-/

/-!
## A. The inverse of a function with nonvanishing derivative on an open interval
-/

public section

open Set Filter Function
open scoped Topology Pointwise

variable {f f' : ℝ → ℝ} {U : Set ℝ}

/-- A nonvanishing derivative on a convex set has constant sign (Darboux), so the function is
strictly monotone or strictly antitone there. -/
lemma strictMonoOn_or_strictAntiOn_of_hasDerivAt_ne_zero (hc : Convex ℝ U)
    (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ U, f' x ≠ 0) :
    StrictMonoOn f U ∨ StrictAntiOn f U := by
  have hcont (x : ℝ) (hx : x ∈ U) : ContinuousWithinAt f U x :=
    (hf x hx).continuousAt.continuousWithinAt
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hc
    (fun x hx ↦ (hf x hx).hasDerivWithinAt) hf' with hneg | hpos
  · refine Or.inr (strictAntiOn_of_deriv_neg hc hcont fun x hx ↦ ?_)
    rw [(hf x (interior_subset hx)).deriv]
    exact hneg x (interior_subset hx)
  · refine Or.inl (strictMonoOn_of_deriv_pos hc hcont fun x hx ↦ ?_)
    rw [(hf x (interior_subset hx)).deriv]
    exact hpos x (interior_subset hx)

/-- The image of an open convex set under a function with nonvanishing derivative is open:
for `x ∈ U` pick `x₁ < x < x₂` in `U`; the intermediate value theorem puts the neighbourhood of
`f x` between `f x₁` and `f x₂` in the image. -/
lemma isOpen_image_of_hasDerivAt_ne_zero (hU : IsOpen U) (hc : Convex ℝ U)
    (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ U, f' x ≠ 0) : IsOpen (f '' U) := by
  have hmono := strictMonoOn_or_strictAntiOn_of_hasDerivAt_ne_zero hc hf hf'
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have h₁ : x - ε / 2 ∈ U := hball (by simp [abs_of_pos hε]; linarith)
  have h₂ : x + ε / 2 ∈ U := hball (by simp [abs_of_pos hε]; linarith)
  have hsub : Icc (x - ε / 2) (x + ε / 2) ⊆ U := hc.ordConnected.out h₁ h₂
  have hcont : ContinuousOn f (Icc (x - ε / 2) (x + ε / 2)) := fun z hz ↦
    (hf z (hsub hz)).continuousAt.continuousWithinAt
  have hle : x - ε / 2 ≤ x + ε / 2 := by linarith
  rcases hmono with hmono | hanti
  · exact mem_of_superset (Icc_mem_nhds (hmono h₁ hx (by linarith)) (hmono hx h₂ (by linarith)))
      ((intermediate_value_Icc hle hcont).trans (image_mono hsub))
  · exact mem_of_superset (Icc_mem_nhds (hanti hx h₂ (by linarith)) (hanti h₁ hx (by linarith)))
      ((intermediate_value_Icc' hle hcont).trans (image_mono hsub))

/-- A function with nonvanishing derivative on an open convex set has a differentiable inverse
on its image: `g = invFunOn f U` inverts `f` on both sides and `g' (y) = (f' (g y))⁻¹`. The
inverse is continuous because it is strictly monotone or antitone with open image `U`. -/
lemma hasDerivAt_invFunOn_of_hasDerivAt_ne_zero (hU : IsOpen U) (hc : Convex ℝ U)
    (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ U, f' x ≠ 0) :
    (∀ x ∈ U, invFunOn f U (f x) = x) ∧ ∀ y ∈ f '' U, invFunOn f U y ∈ U ∧
      f (invFunOn f U y) = y ∧ HasDerivAt (invFunOn f U) (f' (invFunOn f U y))⁻¹ y := by
  have hmono := strictMonoOn_or_strictAntiOn_of_hasDerivAt_ne_zero hc hf hf'
  have hinj : InjOn f U := hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hopen := isOpen_image_of_hasDerivAt_ne_zero hU hc hf hf'
  have hleft : ∀ x ∈ U, invFunOn f U (f x) = x := fun x hx ↦ hinj.leftInvOn_invFunOn hx
  have hmaps : MapsTo (invFunOn f U) (f '' U) U := (surjOn_image f U).mapsTo_invFunOn
  have hright : ∀ y ∈ f '' U, f (invFunOn f U y) = y := fun y hy ↦
    (surjOn_image f U).rightInvOn_invFunOn hy
  have himage : U ⊆ invFunOn f U '' (f '' U) := fun x hx ↦
    ⟨f x, mem_image_of_mem f hx, hleft x hx⟩
  refine ⟨hleft, fun y hy ↦ ⟨hmaps hy, hright y hy, ?_⟩⟩
  have hcont : ContinuousAt (invFunOn f U) y := by
    rcases hmono with hmono | hanti
    · have hg : StrictMonoOn (invFunOn f U) (f '' U) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hlt
        rw [hleft x hx, hleft x' hx']
        exact (hmono.lt_iff_lt hx hx').mp hlt
      exact hg.continuousAt_of_image_mem_nhds (hopen.mem_nhds hy)
        (mem_of_superset (hU.mem_nhds (hmaps hy)) himage)
    · -- `z ↦ g (-z)` is strictly monotone on `-(f '' U)`
      have hg : StrictMonoOn (fun z ↦ invFunOn f U (-z)) (-(f '' U)) := by
        rintro z ⟨x, hx, hzx⟩ w ⟨x', hx', hwx⟩ hzw
        have hz : -z = f x := hzx.symm
        have hw : -w = f x' := hwx.symm
        have hlt : f x' < f x := by rw [← hz, ← hw]; exact neg_lt_neg hzw
        simp only [hz, hw, hleft x hx, hleft x' hx']
        by_contra hle
        rcases (not_lt.mp hle).eq_or_lt with h | h
        · exact hlt.ne (h ▸ rfl)
        · exact (hanti hx' hx h).not_gt hlt
      have hy' : -y ∈ -(f '' U) := by simpa using hy
      have h := hg.continuousAt_of_image_mem_nhds (hopen.neg.mem_nhds hy') (by
        refine mem_of_superset (hU.mem_nhds (by simpa using hmaps hy)) fun x hx ↦ ?_
        exact ⟨-f x, by simpa using mem_image_of_mem f hx, by simp [hleft x hx]⟩)
      have h2 := h.comp (continuous_neg.continuousAt (x := y))
      simpa [Function.comp_def] using h2
  refine HasDerivAt.of_local_left_inverse hcont (hf _ (hmaps hy)) (hf' _ (hmaps hy)) ?_
  filter_upwards [hopen.mem_nhds hy] with z hz using hright z hz
