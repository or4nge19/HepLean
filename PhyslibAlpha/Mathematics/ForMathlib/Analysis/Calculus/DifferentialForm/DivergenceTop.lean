/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Alternating.TraceRankOne

/-!
# `d (i_V (m f)) = (Dm V + tr (DV) m) f` for a top form `f`

On a space of dimension at most `n + 1`, let `f` be a scalar top form, `m` a map into a normed
space and `V` a vector field, both differentiable within `s` at `z`.

## i. Overview

Then
`extDerivWithin (w ↦ i_{V w} (f ⊗ m w)) s z = f ⊗ (Dm (V z) + tr (DV) • m z)`: the Leibniz rule
splits the derivative, and the trace identity
`ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft_comp_eq_trace_smul` evaluates the two
parts. This is the chart formula for the divergence of a density.

**Implementation notes**

The proof is division-free, over any nontrivially normed field, with no completeness. The
dimension bound is that of the trace identity.

## ii. Key results

* `extDerivWithin_curryLeft_smulRight`: the formula above.
* `differentiableWithinAt_curryLeft_smulRight`: the companion regularity.
* `ContinuousAlternatingMap.alternatizeUncurryFin_eq_trace_smul_of_apply`: the trace identity
  for a map given pointwise as `v ↦ i_{A v} g`.

## iii. Table of contents

- A. `d (i_V (m f)) = (Dm V + tr (DV) m) f` for a top form `f`

## iv. References

* `Mathlib.Analysis.Calculus.DifferentialForm.Basic`
* `Mathlib.Analysis.Calculus.FDeriv.CompCLM`
* `Mathlib.Analysis.Normed.Module.Alternating.Curry`
-/

/-!
## A. `d (i_V (m f)) = (Dm V + tr (DV) m) f` for a top form `f`
-/

@[expose] public section

open Set Module

namespace ContinuousAlternatingMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `f ⊗ ·` for a scalar alternating map `f`, as a continuous linear map. -/
lemma smulRight_eq_toSpanSingleton_comp {n : ℕ} (f : E [⋀^Fin n]→L[𝕜] 𝕜) (a : F) :
    f.smulRight a =
      ((ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 E 𝕜 F (Fin n)).flip f).comp
        (ContinuousLinearMap.toSpanSingletonCLE : F ≃L[𝕜] (𝕜 →L[𝕜] F)).toContinuousLinearMap a :=
  ext fun _ ↦ rfl

end ContinuousAlternatingMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `w ↦ i_{V w} (f ⊗ m w)` is differentiable where `m` and `V` are. -/
lemma differentiableWithinAt_curryLeft_smulRight {n : ℕ} (f : E [⋀^Fin (n + 1)]→L[𝕜] 𝕜)
    {m : E → F} {V : E → E} {s : Set E} {z : E} (hm : DifferentiableWithinAt 𝕜 m s z)
    (hV : DifferentiableWithinAt 𝕜 V s z) :
    DifferentiableWithinAt 𝕜 (fun w ↦ (f.smulRight (m w)).curryLeft (V w)) s z :=
  (((ContinuousAlternatingMap.curryLeftLI (𝕜 := 𝕜) (E := E) (F := F)
    (n := n)).toContinuousLinearMap.comp
    (((ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 E 𝕜 F (Fin (n + 1))).flip
      f).comp (ContinuousLinearMap.toSpanSingletonCLE :
        F ≃L[𝕜] (𝕜 →L[𝕜] F)).toContinuousLinearMap)).hasFDerivWithinAt_of_bilinear
    hm.hasFDerivWithinAt hV.hasFDerivWithinAt).differentiableWithinAt

variable [FiniteDimensional 𝕜 E]

namespace ContinuousAlternatingMap

/-- The trace identity (`alternatizeUncurryFin_curryLeft_comp_eq_trace_smul`) for a map given
pointwise as `v ↦ i_{A v} g`. -/
lemma alternatizeUncurryFin_eq_trace_smul_of_apply {n : ℕ} (h : finrank 𝕜 E ≤ n + 1)
    (g : E [⋀^Fin (n + 1)]→L[𝕜] F) (A : E →L[𝕜] E) {L : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F}
    (hL : ∀ v, L v = g.curryLeft (A v)) :
    alternatizeUncurryFin L = LinearMap.trace 𝕜 E A • g :=
  (congrArg alternatizeUncurryFin (ContinuousLinearMap.ext hL)).trans
    (alternatizeUncurryFin_curryLeft_comp_eq_trace_smul h g A)

end ContinuousAlternatingMap

open ContinuousAlternatingMap in
/-- `d (i_V (m f)) = (Dm V + tr (DV) m) f` for a top form `f`: on a space of dimension at most
`n + 1`, for `m` and `V` differentiable within `s` at `z`. -/
lemma extDerivWithin_curryLeft_smulRight {n : ℕ} (h : finrank 𝕜 E ≤ n + 1)
    (f : E [⋀^Fin (n + 1)]→L[𝕜] 𝕜) {m : E → F} {V : E → E} {s : Set E} {z : E}
    (hs : UniqueDiffWithinAt 𝕜 s z) (hm : DifferentiableWithinAt 𝕜 m s z)
    (hV : DifferentiableWithinAt 𝕜 V s z) :
    extDerivWithin (fun w ↦ (f.smulRight (m w)).curryLeft (V w)) s z =
      f.smulRight (fderivWithin 𝕜 m s z (V z) +
        LinearMap.trace 𝕜 E (fderivWithin 𝕜 V s z) • m z) := by
  rw [extDerivWithin, HasFDerivWithinAt.fderivWithin
    (f := fun w ↦ (f.smulRight (m w)).curryLeft (V w))
    (((curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := n)).toContinuousLinearMap.comp
      (((ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 E 𝕜 F (Fin (n + 1))).flip
        f).comp (ContinuousLinearMap.toSpanSingletonCLE :
          F ≃L[𝕜] (𝕜 →L[𝕜] F)).toContinuousLinearMap)).hasFDerivWithinAt_of_bilinear
      hm.hasFDerivWithinAt hV.hasFDerivWithinAt) hs,
    ← alternatizeUncurryFinCLM_apply, map_add, alternatizeUncurryFinCLM_apply,
    alternatizeUncurryFinCLM_apply,
    alternatizeUncurryFin_eq_trace_smul_of_apply h (f.smulRight (m z)) (fderivWithin 𝕜 V s z)
      fun _ ↦ ?_, alternatizeUncurryFin_eq_smulRight h f (fderivWithin 𝕜 m s z) (V z) fun _ ↦ ?_]
  · ext v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smulRight_apply, smul_add, smul_comm (LinearMap.trace 𝕜 E (fderivWithin 𝕜 V s z))]
    exact add_comm _ _
  · exact ext fun _ ↦ rfl
  · exact ext fun _ ↦ rfl
