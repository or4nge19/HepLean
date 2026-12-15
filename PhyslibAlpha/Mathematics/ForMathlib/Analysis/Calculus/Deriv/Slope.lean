/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Difference quotients along a scaled direction

If `f` has derivative `f'` at `x`, then `(f (x + h z) - f x) / h → f' z` as `h → 0`, `h ≠ 0`,
for every fixed `z`: the difference quotient in the direction `z` at step `h`.

## i. Overview

This is the form in
which a rescaled variable `x = x₀ + √λ z` meets a smooth function in a blow-up limit.

Conversely, **Carathéodory's criterion**: if `f s = f x + (s - x) • φ s` near `x` with `φ`
continuous at `x`, then `f` has derivative `φ x` at `x`. It holds for every topological vector
space target, with Mathlib's topological little-o (`Asymptotics.IsLittleOTVS`), so it applies to
the fibres of a vector bundle, which carry no norm. An exact first-order expansion with a
continuous remainder is how first variations of geometric quantities are computed.

## ii. Key results

* `HasDerivAt.tendsto_sub_div_of_tendsto`: `(f (x + h z) - f x) / h → f' z` along any limit in
  which `h → 0` with `h ≠ 0`.
* `hasDerivAt_of_eventuallyEq_add_sub_smul`, `HasDerivAt.tendsto_slope'`: Carathéodory's
  characterization in a topological vector space.
* `HasDerivAt.deriv'`, `hasDerivAt_add_const_iff'`: uniqueness of the derivative and invariance
  under constants, in a topological vector space.
* `hasDerivAt_clm_of_forall_apply`: a family of linear maps between finite-dimensional spaces has a
  derivative as soon as its values on each vector do.
* `ContinuousLinearMap.comp_hasDerivAt`: a continuous linear map preserves derivatives, between
  topological vector spaces.
* `HasDerivAt.mem_of_forall_mem`: the derivative of a curve in a closed subspace lies in it.

## iii. Table of contents

- A. Difference quotients along a scaled direction

## iv. References

* `Mathlib.Analysis.Calculus.Deriv.Slope`
-/

/-!
## A. Difference quotients along a scaled direction
-/

public section

open Filter Topology

/-- Difference quotients along a scaled direction: if `f` has derivative `f'` at `x`, then
`(f (x + h z) - f x) / h → f' z` along any limit in which `h → 0` with `h ≠ 0`. For `z ≠ 0` it is
the slope form of the derivative (`hasDerivAt_iff_tendsto_slope_zero`) at the step `h z`,
times `z`; for `z = 0` both sides vanish. `h ≠ 0` is needed only through `𝓝[≠] 0`: at `h = 0` the
quotient is the junk value `x / 0 = 0`. -/
lemma HasDerivAt.tendsto_sub_div_of_tendsto {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    {ι : Type*} {l : Filter ι} {h : ι → ℝ} (hh : Tendsto h l (𝓝[≠] 0)) (z : ℝ) :
    Tendsto (fun i ↦ (f (x + h i * z) - f x) / h i) l (𝓝 (f' * z)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simpa using tendsto_const_nhds
  have hhz : Tendsto (fun i ↦ h i * z) l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((hh.mono_right nhdsWithin_le_nhds).mul_const z)
    · filter_upwards [hh.eventually self_mem_nhdsWithin] with i hi
      exact mul_ne_zero hi hz
  have h1 := ((hasDerivAt_iff_tendsto_slope_zero.1 hf).comp hhz).mul_const z
  refine h1.congr' ?_
  filter_upwards [hh.eventually self_mem_nhdsWithin] with i hi
  simp only [Function.comp_apply, smul_eq_mul]
  field_simp

/-- **Carathéodory's criterion for the derivative**: if `f s = f x + (s - x) • φ s` for `s` near
`x` and `φ` is continuous at `x`, then `f` has derivative `φ x` at `x`. The target is any
topological vector space: no norm is used, only the topological little-o of the definition. -/
lemma hasDerivAt_of_eventuallyEq_add_sub_smul {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] {f φ : 𝕜 → F} {x : 𝕜} (hφ : ContinuousAt φ x)
    (hf : ∀ᶠ s in 𝓝 x, f s = f x + (s - x) • φ s) : HasDerivAt f (φ x) x := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
  have h1 : (fun s ↦ φ s - φ x) =o[𝕜; 𝓝 x] (1 : 𝕜 → 𝕜) := by
    rw [Asymptotics.isLittleOTVS_one]
    have h : Tendsto (fun s ↦ φ s - φ x) (𝓝 x) (𝓝 (φ x - φ x)) := hφ.tendsto.sub_const _
    rwa [sub_self] at h
  refine (h1.smul_left fun s ↦ s - x).congr' ?_ (by simp)
  filter_upwards [hf] with s hs
  rw [hs, ContinuousLinearMap.toSpanSingleton_apply, smul_sub]
  abel

/-- Uniqueness of the derivative in a Hausdorff topological vector space: a function with
derivative `f'` at `x` has `deriv f x = f'`. -/
lemma HasDerivAt.deriv' {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    [T2Space F] {f : 𝕜 → F} {f' : F} {x : 𝕜} (hf : HasDerivAt f f' x) :
    _root_.deriv f x = f' := by
  rw [_root_.deriv, (hasDerivAt_iff_hasFDerivAt.1 hf).fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-- Adding a constant does not change the derivative, in every topological vector space. -/
lemma hasDerivAt_add_const_iff' {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F] {f : 𝕜 → F}
    {f' : F} {x : 𝕜} (c : F) : HasDerivAt (fun y ↦ f y + c) f' x ↔ HasDerivAt f f' x := by
  simp only [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS, add_sub_add_right_eq_sub]

/-- The slope of a differentiable function tends to its derivative, in every topological vector
space (the converse of Carathéodory's criterion). -/
lemma HasDerivAt.tendsto_slope' {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜} (hf : HasDerivAt f f' x) :
    Tendsto (slope f x) (𝓝[≠] x) (𝓝 f') := by
  have h := (hasFDerivAt_iff_isLittleOTVS.mp ((hasDerivAt_iff_hasFDerivAt).mp hf)).tendsto_inv_smul
  have h' : Tendsto (fun s ↦ (s - x)⁻¹ • (f s - f x - (s - x) • f') + f') (𝓝[≠] x) (𝓝 (0 + f')) :=
    (h.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - x ≠ 0 := sub_ne_zero.mpr hs
  simp only [smul_sub, smul_smul, inv_mul_cancel₀ hs', one_smul, sub_add_cancel, slope_def_module]

/-- A family of linear maps between finite-dimensional spaces is differentiable pointwise: if
each `s ↦ f s v` has derivative `f' v` at `x`, then `f` has derivative `f'` at `x`, for the native
topology of the space of maps. -/
lemma hasDerivAt_clm_of_forall_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E F : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]
    {f : 𝕜 → E →L[𝕜] F} {f' : E →L[𝕜] F} {x : 𝕜}
    (hf : ∀ v, HasDerivAt (fun s ↦ f s v) (f' v) x) : HasDerivAt f f' x := by
  classical
  let φ := Function.update (slope f x) x f'
  have hφ : ContinuousAt φ x := by
    rw [continuousAt_clm_apply_iff_of_finiteDimensional]
    intro v
    have hv : ContinuousAt (Function.update (slope (fun s ↦ f s v) x) x (f' v)) x :=
      continuousAt_update_same.mpr (hf v).tendsto_slope'
    refine hv.congr (Eventually.of_forall fun s ↦ ?_)
    rcases eq_or_ne s x with rfl | hs
    · simp [φ]
    · simp [φ, Function.update_of_ne hs, slope_def_module]
  have hφx : φ x = f' := by simp [φ]
  rw [← hφx]
  refine hasDerivAt_of_eventuallyEq_add_sub_smul hφ (Eventually.of_forall fun s ↦ ?_)
  rcases eq_or_ne s x with rfl | hs
  · simp
  · have hs' : s - x ≠ 0 := sub_ne_zero.mpr hs
    simp only [φ, Function.update_of_ne hs, slope_def_module, smul_smul, mul_inv_cancel₀ hs',
      one_smul, add_sub_cancel]

/-- A continuous linear map preserves derivatives, between topological vector spaces: if `f` has
derivative `f'` at `x` then `L ∘ f` has derivative `L f'`. -/
lemma ContinuousLinearMap.comp_hasDerivAt {𝕜 F G : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G] (L : F →L[𝕜] G) {f : 𝕜 → F} {f' : F} {x : 𝕜}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun s ↦ L (f s)) (L f') x := by
  classical
  let φ := Function.update (slope f x) x f'
  have hφ : ContinuousAt φ x := continuousAt_update_same.mpr hf.tendsto_slope'
  have hφx : L (φ x) = L f' := by simp [φ]
  rw [← hφx]
  refine hasDerivAt_of_eventuallyEq_add_sub_smul (L.continuous.continuousAt.comp hφ)
    (Eventually.of_forall fun s ↦ ?_)
  rcases eq_or_ne s x with rfl | hs
  · simp
  · have hs' : s - x ≠ 0 := sub_ne_zero.mpr hs
    simp only [Function.comp_apply, φ, Function.update_of_ne hs, slope_def_module, map_smul,
      map_sub, smul_smul, mul_inv_cancel₀ hs', one_smul, add_sub_cancel]

/-- The derivative of a curve in a closed subspace lies in it: if `f t ∈ S` for every `t` and
`S` is a closed submodule, then `f' ∈ S`, the limit of the slopes `(t - x)⁻¹ • (f t - f x) ∈ S`. It
is how a closed operator absorbs a derivative: a curve in its graph has its derivative in the
graph. -/
lemma HasDerivAt.mem_of_forall_mem {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Submodule 𝕜 E} (hS : IsClosed (S : Set E))
    {f : 𝕜 → E} {f' : E} {x : 𝕜} (hf : HasDerivAt f f' x) (h : ∀ t, f t ∈ S) : f' ∈ S :=
  hS.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hf) (Eventually.of_forall fun t ↦ by
    rw [slope_def_module]
    exact S.smul_mem _ (S.sub_mem (h t) (h x)))
