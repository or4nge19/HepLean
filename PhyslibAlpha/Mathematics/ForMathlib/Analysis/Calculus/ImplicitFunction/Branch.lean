/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Differentiability of a continuous branch of an implicit equation

If `Φ (x u, y u)` is constant near `u₀`, `Φ` is differentiable at `(x u₀, y u₀)` with partial
derivative `∂₂Φ` invertible, `x` is differentiable at `u₀` and `y` is merely continuous there, then
`y` is differentiable at `u₀`, with derivative `-(∂₂Φ)⁻¹ ∘ ∂₁Φ ∘ x'`.

## i. Overview

No completeness is needed and
`Φ` need not be strictly differentiable: the branch `y` is given, not constructed. Everything is
within sets, so `Φ` may be differentiable only within a set `T` containing the pairs.

**Implementation notes**

This is the implicit counterpart of Mathlib's `HasFDerivWithinAt.of_local_left_inverse`, which is
the case `Φ (x, y) = f y - x`.  The estimate is the usual one: `∂₂Φ (Δy) + ∂₁Φ (Δx) = o(Δx, Δy)`
gives `Δy = O(Δx)`, hence `o(Δx, Δy) = o(u - u₀)`.

## ii. Key results

* `HasFDerivWithinAt.of_comp_prodMk_eq`: the derivative of a continuous branch.

## iii. Table of contents

- A. Differentiability of a continuous branch of an implicit equation

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.Comp`
* `Mathlib.Analysis.Calculus.FDeriv.Prod`
* `Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible`
-/

/-!
## A. Differentiability of a continuous branch of an implicit equation
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **Differentiability of a continuous branch of an implicit equation.**  If `Φ (x u, y u)` is
constant for `u` near `u₀` within `s`, `Φ` is differentiable within `T` at `(x u₀, y u₀)` with
invertible partial derivative `Φ' ∘ inr`, the pairs `(x u, y u)` lie in `T`, `x` is
differentiable and `y` continuous at `u₀` within `s`, then `y` is differentiable at `u₀` within
`s`, with derivative `-(Φ' ∘ inr)⁻¹ ∘ (Φ' ∘ inl) ∘ x'`. -/
lemma HasFDerivWithinAt.of_comp_prodMk_eq {Φ : X × Y → W} {Φ' : X × Y →L[𝕜] W}
    {T : Set (X × Y)} {x : G → X} {x' : G →L[𝕜] X} {y : G → Y} {s : Set G} {u₀ : G}
    (hΦ : HasFDerivWithinAt Φ Φ' T (x u₀, y u₀))
    (hinv : (Φ'.comp (ContinuousLinearMap.inr 𝕜 X Y)).IsInvertible)
    (hx : HasFDerivWithinAt x x' s u₀) (hy : ContinuousWithinAt y s u₀)
    (hT : ∀ᶠ u in 𝓝[s] u₀, (x u, y u) ∈ T)
    (hΦc : ∀ᶠ u in 𝓝[s] u₀, Φ (x u, y u) = Φ (x u₀, y u₀)) :
    HasFDerivWithinAt y (-((Φ'.comp (ContinuousLinearMap.inr 𝕜 X Y)).inverse.comp
      ((Φ'.comp (ContinuousLinearMap.inl 𝕜 X Y)).comp x'))) s u₀ := by
  obtain ⟨e, he⟩ := hinv
  rw [← he, ContinuousLinearMap.inverse_equiv]
  set Λ := Φ'.comp (ContinuousLinearMap.inl 𝕜 X Y)
  set P : X →L[𝕜] Y := (e.symm : W →L[𝕜] Y).comp Λ
  have hΦ' (a : X) (c : Y) : Φ' (a, c) = Λ a + e c := by
    rw [← Prod.fst_add_snd (a, c), map_add]
    exact congrArg₂ _ rfl (congrArg (· c) he.symm)
  have htend : Tendsto (fun u => (x u, y u)) (𝓝[s] u₀) (𝓝[T] (x u₀, y u₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hx.continuousWithinAt.prodMk_nhds hy, hT⟩
  -- `r = Δy + P Δx` is `o(Δx, Δy)`
  set r : G → Y := fun u => y u - y u₀ + P (x u - x u₀)
  have h1 : (fun u => Φ' ((x u, y u) - (x u₀, y u₀))) =o[𝓝[s] u₀]
      fun u => (x u, y u) - (x u₀, y u₀) := by
    refine (hΦ.isLittleO.comp_tendsto htend).neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [hΦc] with u hu
    simp only [Function.comp_apply, hu, sub_self, zero_sub, neg_neg]
  have hr : r =o[𝓝[s] u₀] fun u => (x u - x u₀, y u - y u₀) := by
    refine (((e.symm : W →L[𝕜] Y).isBigO_comp _ _).trans_isLittleO h1).congr (fun u => ?_)
      fun u => rfl
    simp only [Prod.mk_sub_mk, hΦ', map_add, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, r, P, ContinuousLinearMap.comp_apply]
    abel
  -- hence `Δy = O(Δx)`
  have hyx : (fun u => y u - y u₀) =O[𝓝[s] u₀] fun u => x u - x u₀ := by
    refine IsBigO.of_bound (2 * ‖P‖ + 1) ?_
    filter_upwards [hr.def (half_pos one_pos)] with u hu
    have h2 : ‖(x u - x u₀, y u - y u₀)‖ ≤ ‖x u - x u₀‖ + ‖y u - y u₀‖ :=
      max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    have h3 : ‖y u - y u₀‖ ≤ ‖r u‖ + ‖P‖ * ‖x u - x u₀‖ :=
      calc ‖y u - y u₀‖ = ‖r u - P (x u - x u₀)‖ := by simp [r]
        _ ≤ ‖r u‖ + ‖P (x u - x u₀)‖ := norm_sub_le _ _
        _ ≤ ‖r u‖ + ‖P‖ * ‖x u - x u₀‖ := by gcongr; exact P.le_opNorm _
    nlinarith [norm_nonneg (x u - x u₀), norm_nonneg P]
  have hr' : r =o[𝓝[s] u₀] fun u => u - u₀ :=
    hr.trans_isBigO (((isBigO_refl _ _).prod_left hyx).trans hx.isBigO_sub)
  refine HasFDerivWithinAt.of_isLittleO ((hr'.sub (P.isBigO_comp _ _ |>.trans_isLittleO
    hx.isLittleO)).congr_left fun u => ?_)
  simp only [r, neg_apply, ContinuousLinearMap.comp_apply, map_sub,
    sub_neg_eq_add, P]
  abel
