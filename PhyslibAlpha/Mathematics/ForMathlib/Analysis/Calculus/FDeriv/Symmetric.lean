/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Second-order Taylor expansion with Peano remainder

This file proves **Taylor's theorem to second order with Peano remainder** on normed spaces over
`ℝ` or `ℂ` (`IsRCLikeNormedField`): if `f` is differentiable near `x` and its derivative is
differentiable at `x`, then `f y = f x + f' x (y - x) + ½ f'' (y - x) (y - x) + o(‖y - x‖²)`.

## i. Overview

Mathlib has the one-variable `taylor_isLittleO` (`ContDiffOn` on a convex set, stated with
`taylorWithinEval`), the segment estimate `Convex.taylor_approx_two_segment` behind the symmetry
of second derivatives and first-order expansions, but no second-order expansion at a point of a
normed space.

* `secondFDeriv 𝕜 f z`: the second derivative `D(Df)(z)` as a curried bilinear map.

**Implementation notes**

The proof applies the mean value inequality `Convex.isLittleO_pow_succ` to the remainder on a
ball around `x`. The remainder's derivative is `f' y - f' x - f'' (y - x)` only because `f''` is
symmetric (`second_derivative_symmetric_of_eventually`), and that is `o(‖y - x‖)` by
differentiability of `f'` at `x`. Differentiability of `f` near the point, not only at it, is
needed: `f x = x² 1_ℚ(x)` is differentiable only at `0`, and `f x / x²` has no limit there.

## ii. Key results

* `isLittleO_sub_sub_sub_half_of_eventually_hasFDerivAt`: the Peano form, derivatives as data.
* `ContDiffAt.isLittleO_sub_sub_sub_half`: the same with `fderiv` and `fderiv (fderiv f)`, for
  `f` of class `C^n`, `2 ≤ n`, at `x`.
* `ContDiffAt.isLittleO_sub_sub_smul_deriv_sub_smul_iteratedDeriv_two`: the one-variable form
  `f : 𝕜 → F` with `deriv` and `iteratedDeriv 2`.
* `isLittleO_sub_sub_smul_sub_smul_of_eventually_hasDerivAt`: the one-variable Peano form with the
  derivatives as data, `f` differentiable near `a` and `f'` differentiable at `a`;
  `tendsto_inv_sub_sq_smul_sub_sub_smul_of_eventually_hasDerivAt`, its limit form
  `(f x - f a - (x - a) • f' a) / (x - a)² → c / 2`.

## iii. Table of contents

- A. Second-order Taylor expansion with Peano remainder

## iv. References

* `Mathlib.Analysis.Calculus.FDeriv.Symmetric`
* `Mathlib.Analysis.Calculus.IteratedDeriv.Defs`
-/

/-!
## A. Second-order Taylor expansion with Peano remainder
-/

public section

open Filter Topology Asymptotics

section Definition

variable (𝕜 : Type*) {E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The second Fréchet derivative in curried bilinear form, `D²f(z) u v = D(Df)(z) u v`. It
carries the junk value of `fderiv`: it is `0` where `fderiv 𝕜 f` is not differentiable. -/
noncomputable abbrev secondFDeriv (f : E → F) (z : E) : E →L[𝕜] E →L[𝕜] F :=
  fderiv 𝕜 (fderiv 𝕜 f) z

end Definition

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Taylor's theorem to second order (Peano remainder)**, with the derivatives as data:
differentiability near `x` and twice at `x` suffice. The remainder has derivative
`f' y - f' x - f'' (y - x)` only because `f''` is symmetric
(`second_derivative_symmetric_of_eventually`); that is `o(‖y - x‖)`, and the mean value
inequality on a ball (`Convex.isLittleO_pow_succ`) gains the second power. -/
lemma isLittleO_sub_sub_sub_half_of_eventually_hasFDerivAt {f : E → F}
    {f' : E → E →L[𝕜] F} {f'' : E →L[𝕜] E →L[𝕜] F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (f' y) y) (hf' : HasFDerivAt f' f'' x) :
    (fun y ↦ f y - f x - f' x (y - x) - (2 : 𝕜)⁻¹ • f'' (y - x) (y - x)) =o[𝓝 x]
      fun y ↦ ‖y - x‖ ^ 2 := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhds_iff.1 hf
  have hsymm := second_derivative_symmetric_of_eventually hf hf'
  have hrem : ∀ y ∈ Metric.ball x ε, HasFDerivWithinAt
      (fun y ↦ f y - f x - f' x (y - x) - (2 : 𝕜)⁻¹ • f'' (y - x) (y - x))
      (f' y - f' x - f'' (y - x)) (Metric.ball x ε) y := by
    intro y hy
    have h1 : HasFDerivAt (fun y ↦ y - x) (ContinuousLinearMap.id 𝕜 E) y :=
      (hasFDerivAt_id y).sub_const x
    have h3 := (((hε hy).sub_const (f x)).sub ((f' x).hasFDerivAt.comp y h1)).sub
      ((f''.hasFDerivAt_of_bilinear h1 h1).const_smul (2 : 𝕜)⁻¹)
    refine (h3.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_apply, add_apply,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.compL_apply, hsymm v (y - x)]
    rw [← two_smul 𝕜 (f'' (y - x) v), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hlo : (fun y ↦ f' y - f' x - f'' (y - x)) =o[𝓝[Metric.ball x ε] x]
      fun y ↦ ‖y - x‖ ^ 1 := by
    simpa using hf'.isLittleO.norm_right.mono nhdsWithin_le_nhds
  have := (convex_ball x ε).isLittleO_pow_succ (Metric.mem_ball_self εpos) hrem hlo
  rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds x εpos)] at this
  simpa using this

/-- **Taylor's theorem to second order** for `f` of class `C^n`, `2 ≤ n`, at `x`, with `fderiv`
and `fderiv (fderiv f)`: `C²` at `x` makes `f` differentiable near `x` and `fderiv f`
differentiable at `x`, which is all the Peano form uses. -/
lemma ContDiffAt.isLittleO_sub_sub_sub_half {n : WithTop ℕ∞} {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 n f x) (hn : 2 ≤ n) :
    (fun y ↦ f y - f x - fderiv 𝕜 f x (y - x) -
        (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) x (y - x) (y - x)) =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 :=
  have hf2 : ContDiffAt 𝕜 2 f x := hf.of_le hn
  isLittleO_sub_sub_sub_half_of_eventually_hasFDerivAt
    ((hf2.eventually (by simp)).mono fun _ hy ↦ (hy.differentiableAt two_ne_zero).hasFDerivAt)
    ((hf2.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero).hasFDerivAt

/-- **Taylor's theorem to second order** in one variable, `f : 𝕜 → F` of class `C^n`, `2 ≤ n`,
at `x`: the pointwise companion of `taylor_isLittleO` at `n = 2`, which asks for `ContDiffOn` on
a convex set and is stated with `taylorWithinEval`. The scalar shape
`deriv f x * (y - x) + iteratedDeriv 2 f x / 2 * (y - x) ^ 2` follows by
`Asymptotics.IsLittleO.congr_left` with `smul_eq_mul` and `ring`. -/
lemma ContDiffAt.isLittleO_sub_sub_smul_deriv_sub_smul_iteratedDeriv_two {n : WithTop ℕ∞}
    {f : 𝕜 → F} {x : 𝕜} (hf : ContDiffAt 𝕜 n f x) (hn : 2 ≤ n) :
    (fun y ↦ f y - f x - (y - x) • deriv f x - ((y - x) ^ 2 / 2) • iteratedDeriv 2 f x)
      =o[𝓝 x] fun y ↦ (y - x) ^ 2 := by
  have h2 : ∀ h : 𝕜, fderiv 𝕜 (fderiv 𝕜 f) x h h = h ^ 2 • iteratedDeriv 2 f x := by
    intro h
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply,
      show h = h • (1 : 𝕜) by rw [smul_eq_mul, mul_one]]
    simp only [map_smul, smul_apply, smul_smul]
    simp [pow_two]
  refine ((hf.isLittleO_sub_sub_sub_half hn).congr_left fun y ↦ ?_).trans_isBigO ?_
  · rw [fderiv_eq_smul_deriv, h2, smul_smul, div_eq_inv_mul]
  · exact IsBigO.of_bound 1 (Eventually.of_forall fun y ↦ by simp)

/-- **Taylor's theorem to second order in one variable (Peano remainder)**, with the derivatives as
data: if `f : 𝕜 → F` has derivative `f' x` near `a` and `f'` has derivative `c` at `a`, then
`f x = f a + (x - a) • f' a + ((x - a) ^ 2 / 2) • c + o((x - a) ^ 2)`. It is the one-variable case
of `isLittleO_sub_sub_sub_half_of_eventually_hasFDerivAt`, where `f'' h h = h ^ 2 • c`; unlike
`taylor_isLittleO` and `ContDiffAt.isLittleO_sub_sub_smul_deriv_sub_smul_iteratedDeriv_two`, no
`C²` hypothesis is needed. -/
lemma isLittleO_sub_sub_smul_sub_smul_of_eventually_hasDerivAt {f f' : 𝕜 → F} {a : 𝕜} {c : F}
    (hf : ∀ᶠ x in 𝓝 a, HasDerivAt f (f' x) x) (hf' : HasDerivAt f' c a) :
    (fun x ↦ f x - f a - (x - a) • f' a - ((x - a) ^ 2 / 2) • c) =o[𝓝 a]
      fun x ↦ (x - a) ^ 2 := by
  let L : F →L[𝕜] 𝕜 →L[𝕜] F :=
    (ContinuousLinearMap.toSpanSingletonCLE : F ≃L[𝕜] 𝕜 →L[𝕜] F).toContinuousLinearMap
  have hL (v : F) (r : 𝕜) : L v r = r • v := rfl
  have h := isLittleO_sub_sub_sub_half_of_eventually_hasFDerivAt (f' := fun x ↦ L (f' x))
    (hf.mono fun x hx ↦ hx.hasFDerivAt) (L.hasFDerivAt.comp a hf'.hasFDerivAt)
  refine (h.congr_left fun x ↦ ?_).trans_isBigO ?_
  · simp only [ContinuousLinearMap.comp_apply, hL, ContinuousLinearMap.toSpanSingleton_apply,
      smul_smul]
    rw [div_eq_inv_mul, sq]
  · exact IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by simp)

/-- The second-order difference quotient at a point: if `f : 𝕜 → F` has derivative `f' x`
near `a` and `f'` has derivative `c` at `a`, then
`((x - a) ^ 2)⁻¹ • (f x - f a - (x - a) • f' a) → 2⁻¹ • c` as `x → a`, `x ≠ a`. The limit form of
`isLittleO_sub_sub_smul_sub_smul_of_eventually_hasDerivAt`. -/
lemma tendsto_inv_sub_sq_smul_sub_sub_smul_of_eventually_hasDerivAt {f f' : 𝕜 → F} {a : 𝕜}
    {c : F} (hf : ∀ᶠ x in 𝓝 a, HasDerivAt f (f' x) x) (hf' : HasDerivAt f' c a) :
    Tendsto (fun x ↦ ((x - a) ^ 2)⁻¹ • (f x - f a - (x - a) • f' a)) (𝓝[≠] a)
      (𝓝 ((2 : 𝕜)⁻¹ • c)) := by
  have h := ((isLittleO_sub_sub_smul_sub_smul_of_eventually_hasDerivAt hf hf'
    ).tendsto_inv_smul_nhds_zero.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))).add_const
    ((2 : 𝕜)⁻¹ • c)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx2 : (x - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  rw [smul_sub, smul_smul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hx2, one_mul,
    sub_add_cancel]
