/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Isometric reindexing and double currying of continuous alternating maps

Reindexing the arguments is an isometry, two insertions into slot `0` anticommute, and currying
the first argument, the linear isometry `ContinuousAlternatingMap.curryLeftLI` read as a map, is
continuous and `C^n`.

## i. Overview

* `ContinuousAlternatingMap.domDomCongrₗᵢ`: reindexing the arguments, as a linear isometry
  equivalence.

## ii. Key results

* `ContinuousAlternatingMap.curryLeft_curryLeft_swap`: `f (x, y, ·) = -f (y, x, ·)`.
* `ContinuousAlternatingMap.continuous_curryLeft`, `ContinuousAlternatingMap.contDiff_curryLeft`:
  currying the first argument is continuous and `C^n` in the alternating map.

## iii. Table of contents

- A. Isometric reindexing and double currying of continuous alternating maps

## iv. References

* `Mathlib.Analysis.Normed.Module.Alternating.Basic`
* `Mathlib.Analysis.Normed.Module.Alternating.Curry`
* `Mathlib.Analysis.Normed.Module.Multilinear.Curry`
-/

/-!
## A. Isometric reindexing and double currying of continuous alternating maps
-/

@[expose] public section

namespace ContinuousAlternatingMap

variable {𝕜 E F ι κ : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] [Fintype κ]

@[simp] lemma norm_domDomCongr (e : ι ≃ κ) (f : E [⋀^ι]→L[𝕜] F) :
    ‖domDomCongr e f‖ = ‖f‖ :=
  ContinuousMultilinearMap.norm_domDomCongr 𝕜 E F e f.toContinuousMultilinearMap

/-- Reindexing the arguments, as a linear isometry equivalence. -/
def domDomCongrₗᵢ {𝕜 E F ι κ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) : (E [⋀^ι]→L[𝕜] F) ≃ₗᵢ[𝕜] (E [⋀^κ]→L[𝕜] F) :=
  { domDomCongrEquiv e with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := norm_domDomCongr e }

@[simp] lemma domDomCongrₗᵢ_apply (e : ι ≃ κ) (f : E [⋀^ι]→L[𝕜] F) :
    domDomCongrₗᵢ e f = domDomCongr e f := rfl

/-- Two insertions into slot `0` anticommute: `f (x, y, ·) = -f (y, x, ·)`. -/
lemma curryLeft_curryLeft_swap {n : ℕ} (f : E [⋀^Fin (n + 1 + 1)]→L[𝕜] F) (x y : E) :
    (f.curryLeft x).curryLeft y = -((f.curryLeft y).curryLeft x) := by
  refine ext fun v => ?_
  simp only [curryLeft_apply_apply, neg_apply]
  refine Eq.trans (b := f (Matrix.vecCons y (Matrix.vecCons x v) ∘ Equiv.swap 0 1))
    (congrArg f (funext fun i => ?_))
    (AlternatingMap.map_swap f.toAlternatingMap (Matrix.vecCons y (Matrix.vecCons x v)) (i := 0)
      (j := 1) (by simp))
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j' => ?_) j) i
  · simp
  · simp
  · simp [Equiv.swap_apply_of_ne_of_ne, Fin.succ_ne_zero, Fin.succ_succ_ne_one]

/-- Currying the first argument is continuous in the alternating map. -/
lemma continuous_curryLeft {n : ℕ} :
    Continuous fun f : E [⋀^Fin (n + 1)]→L[𝕜] F => f.curryLeft :=
  (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := n)).continuous

/-- Currying the first argument is `C^k` in the alternating map. -/
lemma contDiff_curryLeft {n : ℕ} {k : WithTop ℕ∞} :
    ContDiff 𝕜 k fun f : E [⋀^Fin (n + 1)]→L[𝕜] F => f.curryLeft :=
  (ContinuousLinearMap.contDiff _ :
    ContDiff 𝕜 k ⇑(curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := n)).toContinuousLinearMap)

end ContinuousAlternatingMap
