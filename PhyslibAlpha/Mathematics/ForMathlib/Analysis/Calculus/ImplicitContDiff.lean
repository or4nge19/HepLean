/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The implicit function is `C^n` near its base point

Mathlib's `ContDiffAt.contDiffAt_implicitFunction` gives the regularity of the implicit function
`ψ` of `f (x, ψ x) = f u` at the base point `u.1` only.

## i. Overview

For finite `n` this already gives `C^n` on
a neighbourhood, but `C^∞` at a point only provides each finite order on its own neighbourhood.
If `f` is `C^n` at every point near `u`, then `ψ` is `C^n` at every point near `u.1`, for every
`n`: the partial derivative of `f` in the second slot stays invertible along the graph of `ψ` (the
invertible maps form an open set), so the implicit function theorem applies again at each nearby
graph point, and by local uniqueness the new implicit function agrees with `ψ` near it.

## ii. Key results

* `ContDiffAt.eventually_contDiffAt_implicitFunction`: **the implicit function is `C^n` near its
  base point**.

## iii. Table of contents

- A. The implicit function is `C^n` near its base point

## iv. References

* `Mathlib.Analysis.Calculus.ImplicitContDiff`
-/

/-!
## A. The implicit function is `C^n` near its base point
-/

public section

open Filter
open scoped Topology ContDiff

variable {𝕜 : Type*} [RCLike 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {u : E₁ × E₂} {f : E₁ × E₂ → F} {n : ℕ∞ω}

namespace ContDiffAt

/-- The implicit function is `C^n` near its base point whenever the implicit equation is
`C^n` near the base point, for every `n` including `∞`. Near each graph point the implicit function
theorem applies again, and local uniqueness identifies the two implicit functions. -/
lemma eventually_contDiffAt_implicitFunction (cdf : ContDiffAt 𝕜 n f u) (pn : n ≠ 0)
    (if₂ : (fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).IsInvertible) (hf : ∀ᶠ v in 𝓝 u, ContDiffAt 𝕜 n f v) :
    ∀ᶠ x in 𝓝 u.1, ContDiffAt 𝕜 n (cdf.implicitFunction pn if₂) x := by
  set ψ := cdf.implicitFunction pn if₂ with hψ
  have h1n : (1 : ℕ∞ω) ≤ n := ENat.one_le_iff_ne_zero_withTop.2 pn
  -- `ψ` is continuous near `u.1`, and its graph passes through `u`
  have hψc : ∀ᶠ x in 𝓝 u.1, ContinuousAt ψ x :=
    (((cdf.contDiffAt_implicitFunction pn if₂).of_le h1n).eventually (by simp)).mono
      fun x hx ↦ hx.continuousAt
  have hgraph : Tendsto (fun x ↦ (x, ψ x)) (𝓝 u.1) (𝓝 u) := by
    have h := (continuousAt_id.prodMk hψc.self_of_nhds).tendsto
    rwa [id, hψ, cdf.implicitFunction_apply_self pn if₂] at h
  -- the partial derivative in the second slot stays invertible near `u`
  have hinv : ∀ᶠ v in 𝓝 u, (fderiv 𝕜 f v ∘L .inr 𝕜 E₁ E₂).IsInvertible := by
    have hd : ContinuousAt (fun v ↦ fderiv 𝕜 f v ∘L .inr 𝕜 E₁ E₂) u :=
      ((cdf.fderiv_right (m := 0) (by simpa using h1n)).continuousAt).clm_comp
        continuousAt_const
    exact hd.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds if₂)
  filter_upwards [hψc, hgraph.eventually hf, hgraph.eventually hinv,
    eventually_eventually_nhds.2 (cdf.eventually_apply_implicitFunction pn if₂)]
    with x hxc hxf hxi hxe
  -- the implicit function theorem at `(x, ψ x)` and local uniqueness there
  have key : ψ =ᶠ[𝓝 x] hxf.implicitFunction pn hxi := by
    have hg : Tendsto (fun x' ↦ (x', ψ x')) (𝓝 x) (𝓝 (x, ψ x)) :=
      (continuousAt_id.prodMk hxc).tendsto
    filter_upwards [hg.eventually (hxf.eventually_apply_eq_iff_implicitFunction pn hxi), hxe]
      with x' h1 h2
    exact ((h1.1 (h2.trans hxe.self_of_nhds.symm))).symm
  exact (hxf.contDiffAt_implicitFunction pn hxi).congr_of_eventuallyEq key

end ContDiffAt
