/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Flipping a continuous alternating map with operator values

One level down, Mathlib has the pair `ContinuousLinearMap.flipMultilinear` and
`ContinuousMultilinearMap.flipLinear`, with both round trips.

## i. Overview

At the alternating level it has
`ContinuousLinearMap.flipAlternating`, which turns `f : F →L[𝕜] (E [⋀^ι]→L[𝕜] G)` into
`E [⋀^ι]→L[𝕜] (F →L[𝕜] G)`. This file adds the inverse flip, shows that both flips are isometries,
and records how the flip and the derivative of precomposition interact.

* `ContinuousAlternatingMap.flipLinear`: `f ↦ fun x m ↦ f m x`, the alternating counterpart of
  `ContinuousMultilinearMap.flipLinear`.

**Implementation notes**

`flipLinear` is built directly with `LinearMap.mkContinuous`. Flipping
`ContinuousLinearMap.compContinuousAlternatingMapCLM` with `ContinuousLinearMap.flip` does not
elaborate: the former is stated in the topological API and the latter in the normed one.

## ii. Key results

* `ContinuousAlternatingMap.flipLinear_flipAlternating`,
  `ContinuousLinearMap.flipAlternating_flipLinear`: the two flips are inverse, as they are for
  multilinear maps (`ContinuousLinearMap.flipLinear_flipMultilinear`).
* `ContinuousAlternatingMap.norm_flipLinear`, `ContinuousLinearMap.norm_flipAlternating`: both
  flips are isometries.
* `ContinuousAlternatingMap.flipLinear_compContinuousLinearMap`,
  `ContinuousAlternatingMap.flipLinear_fderivCompContinuousLinearMap`: the flip commutes with
  precomposition and with its derivative in the precomposed map.
* `ContinuousAlternatingMap.fderivCompContinuousLinearMap_compContinuousLinearMap`: the chain
  rule for that derivative, through a further precomposition whose differential is intertwined
  with the given one.
* `ContinuousAlternatingMap.fderivCompContinuousLinearMap_fderivCompContinuousLinearMap_comm`:
  iterated, that derivative is symmetric in its two directions.

## iii. Table of contents

- A. Flipping a continuous alternating map with operator values

## iv. References

* `Mathlib.Analysis.Normed.Module.Alternating.Basic`
-/

/-!
## A. Flipping a continuous alternating map with operator values
-/

@[expose] public section

noncomputable section

namespace ContinuousAlternatingMap

variable {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [Fintype ι]

/-- Flip arguments in `f : E [⋀^ι]→L[𝕜] (F →L[𝕜] G)` to get `F →L[𝕜] (E [⋀^ι]→L[𝕜] G)`. -/
def flipLinear (f : E [⋀^ι]→L[𝕜] (F →L[𝕜] G)) : F →L[𝕜] (E [⋀^ι]→L[𝕜] G) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        { toContinuousMultilinearMap := f.toContinuousMultilinearMap.flipLinear x
          map_eq_zero_of_eq' := fun v _ _ hv hne =>
            congrArg (fun g : F →L[𝕜] G => g x) (f.map_eq_zero_of_eq v hv hne) }
      map_add' := fun x y => ext fun m => (f m).map_add x y
      map_smul' := fun c x => ext fun m => (f m).map_smul c x }
    ‖f‖ fun x =>
      opNorm_le_bound _ (mul_nonneg (norm_nonneg f) (norm_nonneg x)) fun m =>
        calc ‖f m x‖ ≤ ‖f m‖ * ‖x‖ := (f m).le_opNorm x
          _ ≤ (‖f‖ * ∏ i, ‖m i‖) * ‖x‖ := mul_le_mul_of_nonneg_right (f.le_opNorm m) (norm_nonneg x)
          _ = ‖f‖ * ‖x‖ * ∏ i, ‖m i‖ := mul_right_comm _ _ _

@[simp] lemma flipLinear_apply_apply (f : E [⋀^ι]→L[𝕜] (F →L[𝕜] G)) (x : F) (m : ι → E) :
    flipLinear f x m = f m x :=
  rfl

/-- `flipLinear f x` is `f` postcomposed with evaluation at `x`. -/
lemma flipLinear_apply (f : E [⋀^ι]→L[𝕜] (F →L[𝕜] G)) (x : F) :
    flipLinear f x = (ContinuousLinearMap.apply 𝕜 G x).compContinuousAlternatingMap f :=
  rfl

@[simp] lemma flipLinear_flipAlternating (f : F →L[𝕜] (E [⋀^ι]→L[𝕜] G)) :
    flipLinear (ContinuousLinearMap.flipAlternating f) = f :=
  rfl

@[simp] lemma _root_.ContinuousLinearMap.flipAlternating_flipLinear
    (f : E [⋀^ι]→L[𝕜] (F →L[𝕜] G)) :
    ContinuousLinearMap.flipAlternating (flipLinear f) = f :=
  rfl

/-- Flipping an alternating map with operator values preserves the operator norm. -/
@[simp] lemma norm_flipLinear (f : E [⋀^ι]→L[𝕜] (F →L[𝕜] G)) : ‖flipLinear f‖ = ‖f‖ :=
  le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _) <|
    opNorm_le_bound _ (norm_nonneg _) fun m =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x =>
        calc ‖f m x‖ = ‖flipLinear f x m‖ := rfl
          _ ≤ ‖flipLinear f x‖ * ∏ i, ‖m i‖ := (flipLinear f x).le_opNorm m
          _ ≤ ‖flipLinear f‖ * ‖x‖ * ∏ i, ‖m i‖ :=
              mul_le_mul_of_nonneg_right ((flipLinear f).le_opNorm x)
                (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          _ = ‖flipLinear f‖ * (∏ i, ‖m i‖) * ‖x‖ := mul_right_comm _ _ _

section Comp

variable {E' : Type*} [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E'] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The flip commutes with precomposition. -/
@[simp] lemma flipLinear_compContinuousLinearMap (f : E [⋀^ι]→L[𝕜] (F →L[𝕜] G))
    (g : E' →L[𝕜] E) (x : F) :
    flipLinear (f.compContinuousLinearMap g) x = (flipLinear f x).compContinuousLinearMap g :=
  rfl

/-- The flip commutes with the derivative of precomposition in the precomposed map. -/
lemma flipLinear_fderivCompContinuousLinearMap (f : E [⋀^ι]→L[𝕜] (F →L[𝕜] G))
    (g dg : E' →L[𝕜] E) (x : F) :
    flipLinear (f.fderivCompContinuousLinearMap g dg) x =
      (flipLinear f x).fderivCompContinuousLinearMap g dg :=
  ext fun v => by simp

variable {E'' : Type*} [SeminormedAddCommGroup E''] [NormedSpace 𝕜 E'']

/-- **The chain rule for the derivative of precomposition**: it passes through a further
precomposition by `h` as soon as `dg ∘ h = g ∘ dh`, the intertwining of the two differentials. -/
lemma fderivCompContinuousLinearMap_compContinuousLinearMap (f : E [⋀^ι]→L[𝕜] G)
    (g dg : E' →L[𝕜] E) (h dh : E'' →L[𝕜] E') (hcomp : dg.comp h = g.comp dh) :
    (f.fderivCompContinuousLinearMap g dg).compContinuousLinearMap h =
      (f.compContinuousLinearMap g).fderivCompContinuousLinearMap h dh := by
  refine ext fun v => ?_
  simp only [compContinuousLinearMap_apply, fderivCompContinuousLinearMap_apply,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg f (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simpa using congrArg (fun L : E'' →L[𝕜] E => L (v j)) hcomp
  · simp [Function.update_of_ne hj]

/-- The iterated derivative of precomposition is symmetric in its two directions, once each
differential is intertwined with the other precomposition and the two mixed composites agree. -/
lemma fderivCompContinuousLinearMap_fderivCompContinuousLinearMap_comm (f : E [⋀^ι]→L[𝕜] G)
    (g dg₁ dg₂ : E' →L[𝕜] E) (h dh₁ dh₂ : E'' →L[𝕜] E') (h₁ : dg₁.comp h = g.comp dh₁)
    (h₂ : dg₂.comp h = g.comp dh₂) (h₁₂ : dg₁.comp dh₂ = dg₂.comp dh₁) :
    (f.fderivCompContinuousLinearMap g dg₁).fderivCompContinuousLinearMap h dh₂ =
      (f.fderivCompContinuousLinearMap g dg₂).fderivCompContinuousLinearMap h dh₁ := by
  refine ext fun v => ?_
  simp only [fderivCompContinuousLinearMap_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    congrArg f (funext fun l => ?_)
  rcases eq_or_ne l i with rfl | hi <;> rcases eq_or_ne l k with rfl | hk
  · simpa using congrArg (fun L : E'' →L[𝕜] E => L (v l)) h₁₂
  · simpa [Function.update_of_ne hk] using (congrArg (fun L : E'' →L[𝕜] E => L (v l)) h₂).symm
  · simpa [Function.update_of_ne hi] using congrArg (fun L : E'' →L[𝕜] E => L (v l)) h₁
  · simp [Function.update_of_ne hi, Function.update_of_ne hk]

end Comp

/-- `ContinuousLinearMap.flipAlternating` is an isometry, as the inverse of `flipLinear`. -/
@[simp] lemma _root_.ContinuousLinearMap.norm_flipAlternating
    (f : F →L[𝕜] (E [⋀^ι]→L[𝕜] G)) : ‖ContinuousLinearMap.flipAlternating f‖ = ‖f‖ :=
  (norm_flipLinear (ContinuousLinearMap.flipAlternating f)).symm.trans
    (congrArg Norm.norm (flipLinear_flipAlternating f))

end ContinuousAlternatingMap
