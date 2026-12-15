/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# A continuous family of linear maps against a frozen vector

`HasFDerivWithinAt.clm_apply` differentiates `y ↦ K y (φ y)` when both factors are
differentiable.

## i. Overview

When `K y (φ y)` is locally constant, `y ↦ K y (φ z)` is differentiable at `z` as
soon as `φ` is, for `K` only continuous there: `K y (φ z) - K z (φ z) = -K y (φ y - φ z)`
eventually, and a bounded factor times `o(y - z)` is `o(y - z)`
(`HasFDerivWithinAt.clm_apply_const_of_eventually_eq`). This is what moves a derivative between
two trivializations of a vector bundle whose coordinate changes are only continuous.

## ii. Key results

* `HasFDerivWithinAt.clm_apply_const_of_eventually_eq`

## iii. Table of contents

- A. A continuous family of linear maps against a frozen vector

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.Mul`
-/

/-!
## A. A continuous family of linear maps against a frozen vector
-/

public section

open Filter Asymptotics
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Differentiating a continuous family of linear maps against a frozen vector. If
`K y (φ y)` is constant near `z`, `K` is continuous within `s` at `z` and `φ` has derivative `D`
within `s` at `z`, then `y ↦ K y (φ z)` has derivative `-(K z ∘ D)` there: no derivative of `K`
is asked. -/
lemma HasFDerivWithinAt.clm_apply_const_of_eventually_eq {K : E → F →L[𝕜] G} {φ : E → F}
    {D : E →L[𝕜] F} {s : Set E} {z : E} (hK : ContinuousWithinAt K s z)
    (hφ : HasFDerivWithinAt φ D s z) (hKφ : ∀ᶠ y in 𝓝[s] z, K y (φ y) = K z (φ z)) :
    HasFDerivWithinAt (fun y => K y (φ z)) (-((K z).comp D)) s z := by
  have key : (fun y => -(K y (φ y - φ z - D (y - z)) + (K y - K z) (D (y - z)))) =o[𝓝[s] z]
      fun y => y - z := by
    refine IsLittleO.neg_left (IsLittleO.add ?_ ?_)
    · refine isLittleO_norm_right.1 ((isBoundedBilinearMap_apply.isBigO_comp (g := K)
        (h := fun y => φ y - φ z - D (y - z))).trans_isLittleO ?_)
      simpa using (hK.norm.tendsto.isBigO_one ℝ).mul_isLittleO hφ.isLittleO.norm_left.norm_right
    · refine isLittleO_norm_right.1 ((isBoundedBilinearMap_apply.isBigO_comp
        (g := fun y => K y - K z) (h := fun y => D (y - z))).trans_isLittleO ?_)
      simpa using ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hK.tendsto)).norm_left
        |>.mul_isBigO (D.isBigO_sub _ z).norm_left.norm_right
  refine hasFDerivWithinAt_iff_isLittleO.2 (key.congr' (hKφ.mono fun y hy => ?_)
    (EventuallyEq.refl _ _))
  simp only [map_sub, sub_apply, neg_apply,
    ContinuousLinearMap.comp_apply]
  rw [hy]
  abel

end
