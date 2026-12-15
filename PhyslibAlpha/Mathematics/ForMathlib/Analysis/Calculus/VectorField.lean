/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.VectorField

/-!
# The Lie bracket of related vector fields

Two vector fields `V` on `E` and `V'` on `F` are *`f`-related* when `Df (V y) = V' (f y)`
(Bourbaki, *Variétés* 8.2.6).

## i. Overview

Related fields have related brackets (Bourbaki 8.5.6):
`Df (x) [V, W] (x) = [V', W'] (f x)` whenever `V, W` are related to `V', W'` near `x` and `f` is
`C^2` at `x` with a symmetric second derivative. Mathlib's
`fderivWithin_apply_lieBracket_of_isSymmSndFDerivWithinAt` is this identity with the right-hand
side written through `f`; the statement here substitutes the related fields. Mathlib's
invariance lemmas `pullbackWithin_lieBracketWithin_of_isSymmSndFDerivWithinAt` assume that `Df`
is invertible; relatedness needs no such hypothesis, and no completeness.

## ii. Key results

* `fderivWithin_apply_lieBracketWithin_related_of_isSymmSndFDerivWithinAt`,
  `fderiv_apply_lieBracket_related_of_isSymmSndFDerivAt`: related fields have related brackets,
  when the second derivative of `f` is symmetric.
* `fderivWithin_apply_lieBracketWithin_related`, `fderiv_apply_lieBracket_related`: the same for
  `f` of class `C^n` with `minSmoothness 𝕜 2 ≤ n`.

## iii. Table of contents

- A. The Lie bracket of related vector fields

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 8.2.6 and 8.5.6.
-/

/-!
## A. The Lie bracket of related vector fields
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace VectorField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V W : E → E} {V' W' : F → F} {s : Set E} {t : Set F} {x : E} {f : E → F}

/-- The bracket of related fields is related (Bourbaki, *Variétés* 8.5.6), within sets: if
`V, W` are `f`-related to `V', W'` near `x` within `s`, then `Df (x) [V, W] (x) = [V', W'] (f x)`.
Only the symmetry of the second derivative of `f` at `x` enters. -/
lemma fderivWithin_apply_lieBracketWithin_related_of_isSymmSndFDerivWithinAt
    (hf : ContDiffWithinAt 𝕜 2 f s x) (hsymm : IsSymmSndFDerivWithinAt 𝕜 f s x)
    (hs : UniqueDiffOn 𝕜 s) (hxs : x ∈ s) (hst : MapsTo f s t)
    (hV : DifferentiableWithinAt 𝕜 V s x) (hW : DifferentiableWithinAt 𝕜 W s x)
    (hV' : DifferentiableWithinAt 𝕜 V' t (f x)) (hW' : DifferentiableWithinAt 𝕜 W' t (f x))
    (hVV' : ∀ᶠ y in 𝓝[s] x, fderivWithin 𝕜 f s y (V y) = V' (f y))
    (hWW' : ∀ᶠ y in 𝓝[s] x, fderivWithin 𝕜 f s y (W y) = W' (f y)) :
    fderivWithin 𝕜 f s x (lieBracketWithin 𝕜 V W s x) = lieBracketWithin 𝕜 V' W' t (f x) := by
  have hdf : DifferentiableWithinAt 𝕜 f s x := hf.differentiableWithinAt (by simp)
  have hmain := fderivWithin_apply_lieBracket_of_isSymmSndFDerivWithinAt hf hsymm hs hxs hV hW
  have heqV : (fun y ↦ fderivWithin 𝕜 f s y (V y)) =ᶠ[𝓝[s] x] V' ∘ f := hVV'
  have heqW : (fun y ↦ fderivWithin 𝕜 f s y (W y)) =ᶠ[𝓝[s] x] W' ∘ f := hWW'
  rw [heqV.fderivWithin_eq_of_mem hxs, heqW.fderivWithin_eq_of_mem hxs,
    fderivWithin_comp_of_eq x hV' hdf hst (hs x hxs) rfl,
    fderivWithin_comp_of_eq x hW' hdf hst (hs x hxs) rfl] at hmain
  simp only [ContinuousLinearMap.comp_apply] at hmain
  rw [hmain, hVV'.self_of_nhdsWithin hxs, hWW'.self_of_nhdsWithin hxs]
  rfl

/-- The bracket of related fields is related (Bourbaki, *Variétés* 8.5.6): if `V, W` are
`f`-related to `V', W'` near `x`, then `Df (x) [V, W] (x) = [V', W'] (f x)`. -/
lemma fderiv_apply_lieBracket_related_of_isSymmSndFDerivAt
    (hf : ContDiffAt 𝕜 2 f x) (hsymm : IsSymmSndFDerivAt 𝕜 f x)
    (hV : DifferentiableAt 𝕜 V x) (hW : DifferentiableAt 𝕜 W x)
    (hV' : DifferentiableAt 𝕜 V' (f x)) (hW' : DifferentiableAt 𝕜 W' (f x))
    (hVV' : ∀ᶠ y in 𝓝 x, fderiv 𝕜 f y (V y) = V' (f y))
    (hWW' : ∀ᶠ y in 𝓝 x, fderiv 𝕜 f y (W y) = W' (f y)) :
    fderiv 𝕜 f x (lieBracket 𝕜 V W x) = lieBracket 𝕜 V' W' (f x) := by
  simp only [← fderivWithin_univ, ← lieBracketWithin_univ, ← contDiffWithinAt_univ,
    ← isSymmSndFDerivWithinAt_univ, ← differentiableWithinAt_univ, ← nhdsWithin_univ] at *
  exact fderivWithin_apply_lieBracketWithin_related_of_isSymmSndFDerivWithinAt hf hsymm
    uniqueDiffOn_univ (mem_univ x) (mapsTo_univ f univ) hV hW hV' hW' hVV' hWW'

/-- The bracket of related fields is related, for `f` of class `C^n` with
`minSmoothness 𝕜 2 ≤ n`, within sets. -/
lemma fderivWithin_apply_lieBracketWithin_related {n : ℕ∞ω}
    (hf : ContDiffWithinAt 𝕜 n f s x) (hn : minSmoothness 𝕜 2 ≤ n)
    (hs : UniqueDiffOn 𝕜 s) (hxs' : x ∈ closure (interior s)) (hxs : x ∈ s) (hst : MapsTo f s t)
    (hV : DifferentiableWithinAt 𝕜 V s x) (hW : DifferentiableWithinAt 𝕜 W s x)
    (hV' : DifferentiableWithinAt 𝕜 V' t (f x)) (hW' : DifferentiableWithinAt 𝕜 W' t (f x))
    (hVV' : ∀ᶠ y in 𝓝[s] x, fderivWithin 𝕜 f s y (V y) = V' (f y))
    (hWW' : ∀ᶠ y in 𝓝[s] x, fderivWithin 𝕜 f s y (W y) = W' (f y)) :
    fderivWithin 𝕜 f s x (lieBracketWithin 𝕜 V W s x) = lieBracketWithin 𝕜 V' W' t (f x) :=
  fderivWithin_apply_lieBracketWithin_related_of_isSymmSndFDerivWithinAt
    (hf.of_le (le_minSmoothness.trans hn)) (hf.isSymmSndFDerivWithinAt hn hs hxs' hxs) hs hxs
    hst hV hW hV' hW' hVV' hWW'

/-- The bracket of related fields is related, for `f` of class `C^n` with
`minSmoothness 𝕜 2 ≤ n`. -/
lemma fderiv_apply_lieBracket_related {n : ℕ∞ω}
    (hf : ContDiffAt 𝕜 n f x) (hn : minSmoothness 𝕜 2 ≤ n)
    (hV : DifferentiableAt 𝕜 V x) (hW : DifferentiableAt 𝕜 W x)
    (hV' : DifferentiableAt 𝕜 V' (f x)) (hW' : DifferentiableAt 𝕜 W' (f x))
    (hVV' : ∀ᶠ y in 𝓝 x, fderiv 𝕜 f y (V y) = V' (f y))
    (hWW' : ∀ᶠ y in 𝓝 x, fderiv 𝕜 f y (W y) = W' (f y)) :
    fderiv 𝕜 f x (lieBracket 𝕜 V W x) = lieBracket 𝕜 V' W' (f x) :=
  fderiv_apply_lieBracket_related_of_isSymmSndFDerivAt (hf.of_le (le_minSmoothness.trans hn))
    (hf.isSymmSndFDerivAt hn) hV hW hV' hW' hVV' hWW'

end VectorField
