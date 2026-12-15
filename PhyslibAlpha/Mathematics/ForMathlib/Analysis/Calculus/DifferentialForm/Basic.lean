/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Alternating.DomCoprod

/-!
# Exterior derivatives of one-forms in a constant coframe

On a normed space `E`, a one-form `ω y = Σᵢ θᵢ(y) αᵢ` with constant covectors `αᵢ`
(`ContinuousAlternatingMap.ofSubsingleton`) and coefficients `θᵢ` differentiable at `x` is
differentiable at `x`, and its exterior derivative (Mathlib's `extDeriv`) is
`dω x = Σᵢ dθᵢ(x) ∧ αᵢ`, for the wedge `ContinuousAlternatingMap.wedgeCLM` with the scalar
pairing.

## i. Overview

On a pair of vectors the wedge of two covectors is
`(α ∧ β)(v₀, v₁) = α v₀ β v₁ - α v₁ β v₀`, with no factor `½`.

**Implementation notes**

Differentiability of the `θᵢ` at `x` is needed: `ω y = |y| dy` is not differentiable at `0`.

## ii. Key results

* `ContinuousAlternatingMap.extDeriv_sum_smul_ofSubsingleton`: `dω x = Σᵢ dθᵢ(x) ∧ αᵢ`.
* `ContinuousAlternatingMap.wedgeCLM_ofSubsingleton_apply`: the wedge of two covectors on a pair
  of vectors.
* `ContinuousAlternatingMap.wedgeCLM_ofSubsingleton_eq_alternatizeUncurryFin`: `α ∧ β` is the
  alternatization of `u ↦ α u • β`.

## iii. Table of contents

- A. Exterior derivatives of one-forms in a constant coframe

## iv. References

* `Mathlib.Analysis.Calculus.DifferentialForm.Basic`
-/

/-!
## A. Exterior derivatives of one-forms in a constant coframe
-/

open Filter
open scoped Topology

public section

namespace ContinuousAlternatingMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The wedge of a covector with a one-form is the alternatized product:
`α ∧ g = alternatizeUncurryFin (u ↦ α u • g)`. -/
lemma wedgeCLM_ofSubsingleton_eq_alternatizeUncurryFin (α : E →L[𝕜] 𝕜)
    (g : E [⋀^Fin 1]→L[𝕜] 𝕜) :
    wedgeCLM E 1 1 (ContinuousLinearMap.lsmul 𝕜 𝕜) (ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) α) g =
      alternatizeUncurryFin (α.smulRight g) := by
  rw [← domCoprodCLM_ofSubsingleton_lsmul, wedgeCLM_apply]
  rfl

/-- The wedge of two covectors on a pair of vectors:
`(α ∧ β)(v₀, v₁) = α v₀ β v₁ - α v₁ β v₀`. -/
lemma wedgeCLM_ofSubsingleton_apply (α β : E →L[𝕜] 𝕜) (v : Fin 2 → E) :
    wedgeCLM E 1 1 (ContinuousLinearMap.lsmul 𝕜 𝕜) (ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) α)
      (ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) β) v = α (v 0) * β (v 1) - α (v 1) * β (v 0) := by
  rw [wedgeCLM_ofSubsingleton_eq_alternatizeUncurryFin, alternatizeUncurryFin_apply,
    Fin.sum_univ_two]
  have h0 : Fin.removeNth 0 v 0 = v 1 := rfl
  have h1 : Fin.removeNth 1 v 0 = v 0 := rfl
  simp only [ContinuousLinearMap.smulRight_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_smul, neg_smul, ← sub_eq_add_neg, smul_apply, ofSubsingleton_apply_apply, h0, h1,
    smul_eq_mul]

/-- The exterior derivative of a one-form in a constant coframe: for coefficients `θᵢ` with
derivatives `θ' i` at `x` and constant covectors `αᵢ`, `ω = Σᵢ θᵢ αᵢ` is differentiable at `x` and
`dω x = Σᵢ θ' i ∧ αᵢ`. -/
lemma extDeriv_sum_smul_ofSubsingleton {ι : Type*} [Fintype ι] {θ : ι → E → 𝕜}
    {θ' : ι → E →L[𝕜] 𝕜} (α : ι → E →L[𝕜] 𝕜) {x : E} (h : ∀ i, HasFDerivAt (θ i) (θ' i) x) :
    DifferentiableAt 𝕜 (fun y ↦ ∑ i, θ i y • ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) (α i)) x ∧
      extDeriv (fun y ↦ ∑ i, θ i y • ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) (α i)) x =
        ∑ i, wedgeCLM E 1 1 (ContinuousLinearMap.lsmul 𝕜 𝕜)
          (ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) (θ' i)) (ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) (α i)) := by
  have hD : HasFDerivAt (fun y ↦ ∑ i, θ i y • ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) (α i))
      (∑ i, (θ' i).smulRight (ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) (α i))) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (h i).smul_const (ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) (α i))
  refine ⟨hD.differentiableAt, ?_⟩
  rw [extDeriv, hD.fderiv, ← alternatizeUncurryFinCLM_apply, _root_.map_sum]
  simp only [alternatizeUncurryFinCLM_apply, wedgeCLM_ofSubsingleton_eq_alternatizeUncurryFin]

end ContinuousAlternatingMap
