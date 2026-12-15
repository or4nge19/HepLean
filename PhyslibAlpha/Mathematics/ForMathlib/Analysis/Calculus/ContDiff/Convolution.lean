/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The derivative of a scalar convolution

## i. Overview

For the scalar convolution `f ⋆[lsmul 𝕜 𝕜, μ] g`, Mathlib's
`HasCompactSupport.hasFDerivAt_convolution_right` writes the derivative with the bilinear map
`(lsmul 𝕜 𝕜).precompR G`; that map is `lsmul 𝕜 𝕜` again, so the derivative is the scalar
convolution of `f` with `fderiv 𝕜 g` (`HasCompactSupport.hasFDerivAt_lsmul_convolution_right`),
the form `ContDiffBump.dist_normed_convolution_le` reads.

## ii. Key results

* `HasCompactSupport.hasFDerivAt_lsmul_convolution_right`

## iii. Table of contents

- A. The derivative of a scalar convolution

## iv. References

* `Mathlib.Analysis.Calculus.ContDiff.Convolution`
-/

/-!
## A. The derivative of a scalar convolution
-/

@[expose] public section

open MeasureTheory ContinuousLinearMap
open scoped Convolution

/-- The derivative of `f ⋆ g` for scalar `f` and compactly supported `C¹` `g` is `f ⋆ Dg`, again
a scalar convolution. -/
lemma HasCompactSupport.hasFDerivAt_lsmul_convolution_right {𝕜 G E' : Type*} [RCLike 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [SFinite μ] [μ.IsAddLeftInvariant] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedSpace ℝ E'] {f : G → 𝕜} {g : G → E'} (hcg : HasCompactSupport g)
    (hf : LocallyIntegrable f μ) (hg : ContDiff 𝕜 1 g) (x₀ : G) :
    HasFDerivAt (f ⋆[lsmul 𝕜 𝕜, μ] g) ((f ⋆[lsmul 𝕜 𝕜, μ] fderiv 𝕜 g) x₀) x₀ := by
  convert hcg.hasFDerivAt_convolution_right (lsmul 𝕜 𝕜) hf hg x₀ using 3
  ext a b
  simp
