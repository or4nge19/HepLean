/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Deriv.Det
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Perturbing a nondegenerate form: inverse, metric traces and Gram determinants

Let `g` be a nondegenerate symmetric form on a finite-dimensional space `V`, of any signature, and
`h` any bilinear form.

## i. Overview

Read as maps `V →L V⋆`, `g + s h = g ∘ (1 + s ♯h)`, where `♯h = ♯ ∘ h` raises
the second slot of `h`. Hence:

* `g + s h` is nondegenerate for `s` near `0` (`eventually_isInvertible_flatEquiv_add_smul`), since
  invertibility is an open condition in finite dimension, for the native topology of `V`;
* its inverse `(g + s h)⁻¹ : V⋆ →L V` depends continuously on `s` and has derivative
  `-♯ h ♯` at `0` (`hasDerivAt_inverse_flatEquiv_add_smul`): the first variation of the inverse
  metric is `-h^{ab}`;
* the trace of a family of forms `k(s)` with respect to `g + s h` has first variation
  `-tr (h♯ ∘ k(0)♯) + tr_g k'(0)` (`hasDerivAt_trace_inverse_flatEquiv_add_smul_comp`), which is
  `-⟨h, k(0)⟩_g + tr_g k'(0)` when `h` or `k(0)` is symmetric
  (`PseudoInnerProductSpace.metricInner_eq_trace_sharpL`);
* in a basis, the Gram determinant has first variation `det G · tr_g h` and the volume density
  `√|det G|` has first variation `½ tr_g h · √|det G|` (`hasDerivAt_det_gram_flatEquiv_add_smul`,
  `hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`), by Jacobi's formula
  (`Matrix.hasDerivAt_det_of_isUnit`) and `tr (G⁻¹ H) = tr_g h`
  (`trace_inv_gram_mul_gram_eq_metricTrace`).

All derivatives are `HasDerivAt` in `s` at `s = 0`, with the native topologies of `V`, `V⋆` and
the spaces of maps; no norm is installed on `V`. The metric enters sums of bilinear forms as the
real bilinear map `((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ)`, the form `pseudoInnerSL` read through
the trivial conjugation of `ℝ`.

## ii. Key results

* `PseudoInnerProductSpace.isInvertible_flatEquiv`, `inverse_flatEquiv`: the metric as a real
  bilinear map is invertible, with inverse `♯`.
* `PseudoInnerProductSpace.flatEquiv_add_smul_eq_comp`: `g + s h = g ∘ (1 + s ♯h)`.
* `PseudoInnerProductSpace.eventually_isInvertible_flatEquiv_add_smul`: nondegeneracy of
  `g + s h` for small `|s|`.
* `PseudoInnerProductSpace.hasDerivAt_inverse_flatEquiv_add_smul`: the first variation of the
  inverse metric.
* `PseudoInnerProductSpace.hasDerivAt_trace_inverse_flatEquiv_add_smul_comp`,
  `hasDerivAt_trace_inverse_flatEquiv_add_smul_comp_of_hasDerivAt`: the first variation of a
  metric trace; `trace_inverse_comp_smulRight`: `tr (B⁻¹ ∘ (α ⊗ α)) = α (B⁻¹ α)`.
* `PseudoInnerProductSpace.sharpL_coord_eq_sum`, `trace_inv_gram_mul_gram_eq_metricTrace`: the
  inverse metric in a basis, and `tr_g h = tr (G⁻¹ H)`.
* `PseudoInnerProductSpace.hasDerivAt_det_gram_flatEquiv_add_smul`,
  `hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`: **Jacobi's formula** for the metric and the
  first variation of the volume density `√|det g|` in a basis;
  `hasDerivAt_inverse_flatEquiv_add_smul_mul_sqrt_abs_det_gram`: the first variation of
  `(½ g⁻¹(α, α) + c) √|det g|`.

## iii. Table of contents

- A. Perturbing a nondegenerate form

## iv. References

* Shlomo Sternberg, *Semi-Riemann Geometry and General Relativity*, lecture notes (2003).
* Arthur L. Besse, *Einstein Manifolds*, Springer (1987).
-/

/-!
## A. Perturbing a nondegenerate form
-/

public section

open Filter Topology Module

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

/-- The metric read as a real bilinear map `V →L V⋆` is `♭ = ♯⁻¹`; this is the form in which it
is added to other bilinear forms. -/
lemma coe_flatEquiv :
    ((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) = (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) :=
  rfl

/-- The metric read as a real bilinear map, evaluated. -/
lemma coe_flatEquiv_apply (v w : V) :
    ((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) v w = pseudoInner ℝ v w :=
  rfl

/-- The inverse of `♭` is `♯`. -/
@[simp]
lemma coe_flatEquiv_symm :
    ((sharpEquiv V : (V →L[ℝ] ℝ) ≃L[ℝ] V) : (V →L[ℝ] ℝ) →L[ℝ] V) = sharpL V :=
  rfl

/-- The metric is invertible as a map `V →L V⋆`. -/
lemma isInvertible_flatEquiv : ((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ).IsInvertible :=
  ⟨(sharpEquiv V).symm, rfl⟩

/-- The inverse of the metric is the musical isomorphism `♯`. -/
lemma inverse_flatEquiv : ((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ).inverse = sharpL V := by
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

/-- `♭ ∘ ♯ = 1` on `V⋆`. -/
lemma flatEquiv_comp_sharpL : ((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) ∘L sharpL V =
    ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ) := by
  ext ω v
  simp [pseudoInner_sharpL_left]

/-- A perturbed form factors through the metric: `g + s h = g ∘ (1 + s ♯h)`. -/
lemma flatEquiv_add_smul_eq_comp (h : V →L[ℝ] V →L[ℝ] ℝ) (s : ℝ) :
    ((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h = ((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) ∘L
      (ContinuousLinearMap.id ℝ V + s • (sharpL V ∘L h)) := by
  ext v w
  simp [pseudoInner_sharpL_left]

/-- `g + s h` depends continuously on `s`. -/
lemma continuous_flatEquiv_add_smul (h : V →L[ℝ] V →L[ℝ] ℝ) :
    Continuous fun s : ℝ ↦ ((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h := by
  refine continuous_iff_continuousAt.mpr fun s₀ ↦ ?_
  rw [continuousAt_clm_apply_iff_of_finiteDimensional]
  intro v
  simp only [add_apply, smul_apply]
  exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt

@[simp]
lemma flatEquiv_add_zero_smul (h : V →L[ℝ] V →L[ℝ] ℝ) :
    ((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + (0 : ℝ) • h = (sharpEquiv V).symm := by
  ext v w
  simp

/-- Small perturbations of a nondegenerate form are nondegenerate: `g + s h` is invertible as a
map `V →L V⋆` for all `s` near `0`, in every signature. -/
lemma eventually_isInvertible_flatEquiv_add_smul (h : V →L[ℝ] V →L[ℝ] ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).IsInvertible := by
  have hA := isInvertible_flatEquiv (V := V)
  rw [← flatEquiv_add_zero_smul h] at hA
  exact (continuous_flatEquiv_add_smul h).continuousAt.eventually
    hA.eventually_nhds_of_finiteDimensional

/-- The inverse of `g + s h` is continuous at `s = 0`. -/
lemma continuousAt_inverse_flatEquiv_add_smul (h : V →L[ℝ] V →L[ℝ] ℝ) :
    ContinuousAt (fun s : ℝ ↦ (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse) 0 := by
  refine (continuous_flatEquiv_add_smul h).continuousAt.inverse_of_finiteDimensional ?_
  rw [flatEquiv_add_zero_smul]
  exact isInvertible_flatEquiv

/-- The resolvent identity for the inverse metric: when `g + s h` is invertible,
`(g + s h)⁻¹ = ♯ - s (g + s h)⁻¹ ∘ h ∘ ♯`. -/
lemma inverse_flatEquiv_add_smul_eq {h : V →L[ℝ] V →L[ℝ] ℝ} {s : ℝ}
    (hs : (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).IsInvertible) :
    (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse =
      sharpL V - s • ((((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse ∘L h ∘L
        sharpL V) := by
  set Q := (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse
  have hQ : Q ∘L (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h) = ContinuousLinearMap.id ℝ V :=
    hs.inverse_comp_self
  have key : Q ∘L ((((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h) ∘L sharpL V) = sharpL V := by
    rw [← ContinuousLinearMap.comp_assoc, hQ, ContinuousLinearMap.id_comp]
  rw [ContinuousLinearMap.add_comp, flatEquiv_comp_sharpL, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul] at key
  ext ω
  have hω := congrArg (fun A : (V →L[ℝ] ℝ) →L[ℝ] V ↦ A ω) key
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply] at hω
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply]
  exact eq_sub_of_add_eq hω

/-- The first variation of the inverse metric: `d/ds (g + s h)⁻¹ = -♯ h ♯` at `s = 0`, i.e.
`δ g^{ab} = -h^{ab}`, in every signature. -/
lemma hasDerivAt_inverse_flatEquiv_add_smul (h : V →L[ℝ] V →L[ℝ] ℝ) :
    HasDerivAt (fun s : ℝ ↦ (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse)
      (-(sharpL V ∘L h ∘L sharpL V)) 0 := by
  let φ : ℝ → (V →L[ℝ] ℝ) →L[ℝ] V := fun s ↦
    (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse ∘L ((-h) ∘L sharpL V)
  have hφ : ContinuousAt φ 0 :=
    (ContinuousLinearMap.precomp V ((-h) ∘L sharpL V)).continuous.continuousAt.comp
      (continuousAt_inverse_flatEquiv_add_smul h)
  have hφ0 : φ 0 = -(sharpL V ∘L h ∘L sharpL V) := by
    ext ω
    simp [φ]
  rw [← hφ0]
  refine hasDerivAt_of_eventuallyEq_add_sub_smul hφ ?_
  filter_upwards [eventually_isInvertible_flatEquiv_add_smul h] with s hs
  ext ω
  rw [inverse_flatEquiv_add_smul_eq hs, flatEquiv_add_zero_smul, inverse_flatEquiv]
  simp [φ, sub_eq_add_neg]

omit [PseudoInnerProductSpace ℝ V] in
/-- The trace of endomorphisms is continuous, for the native topology of `V`. -/
lemma continuous_trace : Continuous fun A : V →L[ℝ] V ↦ LinearMap.trace ℝ V A.toLinearMap :=
  LinearMap.continuous_of_finiteDimensional
    ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ))

/-- The first variation of a metric trace: if `k(s)` is a family of bilinear forms whose values
`k(s)(v, w)` have derivatives `k'(v, w)` at `0`, its trace with respect to `g + s h` has derivative
`-tr (h♯ ∘ k(0)♯) + tr_g k'` at `0`, for any `h` and `k`. When `h` or `k(0)` is symmetric the first
term is `-⟨h, k(0)⟩_g` (`metricInner_eq_trace_sharpL`). With `k(s)` the Ricci tensor of `g + s h`
this is the first variation of scalar curvature. -/
lemma hasDerivAt_trace_inverse_flatEquiv_add_smul_comp (h : V →L[ℝ] V →L[ℝ] ℝ)
    {k : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {k' : V →L[ℝ] V →L[ℝ] ℝ}
    (hk : ∀ v w, HasDerivAt (fun s ↦ k s v w) (k' v w) 0) :
    HasDerivAt (fun s ↦ LinearMap.trace ℝ V
        (((((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse) ∘L k s).toLinearMap)
      (-LinearMap.trace ℝ V (((sharpL V) ∘L h) ∘L ((sharpL V) ∘L k 0)).toLinearMap +
        metricTrace k') 0 := by
  classical
  -- Carathéodory forms of the inverse metric and of `k`.
  let Q : ℝ → (V →L[ℝ] ℝ) →L[ℝ] V := fun s ↦
    (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse
  let φ : ℝ → (V →L[ℝ] ℝ) →L[ℝ] V := fun s ↦ Q s ∘L ((-h) ∘L sharpL V)
  let κ : ℝ → V →L[ℝ] V →L[ℝ] ℝ := Function.update (slope k 0) 0 k'
  have hQ : ContinuousAt Q 0 := continuousAt_inverse_flatEquiv_add_smul h
  have hκ : ContinuousAt κ 0 := by
    rw [continuousAt_clm_apply_iff_of_finiteDimensional]
    intro v
    rw [continuousAt_clm_apply_iff_of_finiteDimensional]
    intro w
    have hvw := continuousAt_update_same.mpr (hasDerivAt_iff_tendsto_slope.mp (hk v w))
    refine hvw.congr (Eventually.of_forall fun s ↦ ?_)
    rcases eq_or_ne s 0 with rfl | hs
    · simp [κ]
    · simp [κ, Function.update_of_ne hs, slope_def_module]
  have hk_eq (s : ℝ) (v : V) : k s v = k 0 v + s • κ s v := by
    ext w
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp only [κ, Function.update_of_ne hs, slope_def_module, sub_zero,
        add_apply, smul_apply,
        sub_apply, smul_eq_mul]
      field_simp
      ring
  have hkv (v : V) : ContinuousAt (fun s ↦ k s v) 0 := by
    have hc : ContinuousAt (fun s ↦ k 0 v + s • κ s v) 0 :=
      continuousAt_const.add (continuousAt_id.smul
        ((continuous_eval_const (F := V →L[ℝ] V →L[ℝ] ℝ) v).continuousAt.comp hκ))
    exact hc.congr (Eventually.of_forall fun s ↦ (hk_eq s v).symm)
  -- The remainder `Ψ` and its continuity.
  let Ψ : ℝ → ℝ := fun s ↦ LinearMap.trace ℝ V ((φ s ∘L k s) + sharpL V ∘L κ s).toLinearMap
  have hφ : ContinuousAt φ 0 :=
    (ContinuousLinearMap.precomp V ((-h) ∘L sharpL V)).continuous.continuousAt.comp hQ
  have hcomp : ContinuousAt (fun s ↦ φ s ∘L k s) 0 := by
    rw [continuousAt_clm_apply_iff_of_finiteDimensional]
    intro v
    exact hφ.clm_apply_of_finiteDimensional (hkv v)
  have hΨ : ContinuousAt Ψ 0 :=
    continuous_trace.continuousAt.comp
      (hcomp.add ((ContinuousLinearMap.postcomp V (sharpL V)).continuous.continuousAt.comp hκ))
  have hQ0 : Q 0 = sharpL V := by simp [Q]
  have hΨ0 : Ψ 0 = -LinearMap.trace ℝ V (((sharpL V) ∘L h) ∘L ((sharpL V) ∘L k 0)).toLinearMap +
      metricTrace k' := by
    have hA : φ 0 ∘L k 0 = -(((sharpL V) ∘L h) ∘L ((sharpL V) ∘L k 0)) := by
      ext v
      simp [φ, hQ0]
    have hκ0 : κ 0 = k' := by simp [κ]
    simp only [Ψ, hA, hκ0, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_neg,
      map_add, map_neg, metricTrace_eq_trace_sharpL]
  rw [← hΨ0]
  refine hasDerivAt_of_eventuallyEq_add_sub_smul hΨ ?_
  filter_upwards [eventually_isInvertible_flatEquiv_add_smul h] with s hs
  have hQs (α : V →L[ℝ] ℝ) : Q s α = sharpL V α + s • φ s α := by
    rw [show Q s = _ from inverse_flatEquiv_add_smul_eq hs]
    simp [φ, Q, sub_eq_add_neg]
  have hend : Q s ∘L k s = sharpL V ∘L k 0 + s • ((φ s ∘L k s) + sharpL V ∘L κ s) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, hQs]
    rw [hk_eq s v, map_add, map_smul, ← hk_eq s v]
    module
  change LinearMap.trace ℝ V (Q s ∘L k s).toLinearMap =
    LinearMap.trace ℝ V (Q 0 ∘L k 0).toLinearMap + (s - 0) • Ψ s
  rw [hQ0, sub_zero, hend, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.toLinearMap_smul, map_smul]

/-- The first variation of a metric trace, from the variation of the fixed trace: if `k(s)` is
a family of bilinear forms continuous at `0` (on each pair of vectors) and `tr_g k(s)` has
derivative `D` at `0`, then the trace of `k(s)` with respect to `g + s h` has derivative
`-tr (h♯ ∘ k(0)♯) + D`, which is `-⟨h, k(0)⟩_g + D` when `h` or `k(0)` is symmetric. -/
lemma hasDerivAt_trace_inverse_flatEquiv_add_smul_comp_of_hasDerivAt (h : V →L[ℝ] V →L[ℝ] ℝ)
    {k : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {D : ℝ} (hk : ∀ v w, ContinuousAt (fun s ↦ k s v w) 0)
    (hD : HasDerivAt (fun s ↦ metricTrace (k s)) D 0) :
    HasDerivAt (fun s ↦ LinearMap.trace ℝ V
        (((((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse) ∘L k s).toLinearMap)
      (-LinearMap.trace ℝ V (((sharpL V) ∘L h) ∘L ((sharpL V) ∘L k 0)).toLinearMap + D) 0 := by
  let Q : ℝ → (V →L[ℝ] ℝ) →L[ℝ] V := fun s ↦
    (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse
  let φ : ℝ → (V →L[ℝ] ℝ) →L[ℝ] V := fun s ↦ Q s ∘L ((-h) ∘L sharpL V)
  have hQ : ContinuousAt Q 0 := continuousAt_inverse_flatEquiv_add_smul h
  have hφ : ContinuousAt φ 0 :=
    (ContinuousLinearMap.precomp V ((-h) ∘L sharpL V)).continuous.continuousAt.comp hQ
  have hkv (v : V) : ContinuousAt (fun s ↦ k s v) 0 := by
    rw [continuousAt_clm_apply_iff_of_finiteDimensional]
    exact hk v
  have hcomp : ContinuousAt (fun s ↦ φ s ∘L k s) 0 := by
    rw [continuousAt_clm_apply_iff_of_finiteDimensional]
    intro v
    exact hφ.clm_apply_of_finiteDimensional (hkv v)
  let Ψ : ℝ → ℝ := fun s ↦ LinearMap.trace ℝ V (φ s ∘L k s).toLinearMap
  have hΨ : ContinuousAt Ψ 0 := continuous_trace.continuousAt.comp hcomp
  have hQ0 : Q 0 = sharpL V := by simp [Q]
  have hΨ0 : Ψ 0 = -LinearMap.trace ℝ V (((sharpL V) ∘L h) ∘L ((sharpL V) ∘L k 0)).toLinearMap := by
    have hA : φ 0 ∘L k 0 = -(((sharpL V) ∘L h) ∘L ((sharpL V) ∘L k 0)) := by
      ext v
      simp [φ, hQ0]
    simp only [Ψ, hA, ContinuousLinearMap.toLinearMap_neg, map_neg]
  -- The difference from the fixed trace, in Carathéodory form.
  have hdiff : HasDerivAt (fun s ↦ LinearMap.trace ℝ V (Q s ∘L k s).toLinearMap -
      metricTrace (k s))
      (-LinearMap.trace ℝ V (((sharpL V) ∘L h) ∘L ((sharpL V) ∘L k 0)).toLinearMap) 0 := by
    rw [← hΨ0]
    refine hasDerivAt_of_eventuallyEq_add_sub_smul hΨ ?_
    filter_upwards [eventually_isInvertible_flatEquiv_add_smul h] with s hs
    have hQs : Q s ∘L k s = sharpL V ∘L k s + s • (φ s ∘L k s) := by
      ext v
      rw [show Q s = _ from inverse_flatEquiv_add_smul_eq hs]
      simp [φ, Q, sub_eq_add_neg]
    rw [hQs, hQ0, ContinuousLinearMap.toLinearMap_add, map_add,
      ContinuousLinearMap.toLinearMap_smul, map_smul, sub_zero]
    simp only [metricTrace_eq_trace_sharpL, smul_eq_mul]
    ring
  refine (hdiff.add hD).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp [Q]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [PseudoInnerProductSpace ℝ V] in
/-- The trace of `B⁻¹ ∘ (α ⊗ α)` is `α (B⁻¹ α)`, for any form `B`. -/
lemma trace_inverse_comp_smulRight (B : V →L[ℝ] V →L[ℝ] ℝ) (α : V →L[ℝ] ℝ) :
    LinearMap.trace ℝ V ((B.inverse).comp (α.smulRight α)).toLinearMap = α (B.inverse α) := by
  have h : ((B.inverse).comp (α.smulRight α)).toLinearMap =
      α.toLinearMap.smulRight (B.inverse α) := by
    ext v
    simp
  rw [h, LinearMap.trace_smulRight]
  rfl

section Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- The Gram matrix of the metric in a basis is invertible. -/
lemma isUnit_det_gram :
    IsUnit (Matrix.of fun i j ↦ pseudoInner ℝ (b i) (b j) : Matrix ι ι ℝ).det := by
  have h := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
    (toBilinForm_nondegenerate (E := V))
  refine isUnit_iff_ne_zero.mpr (by
    convert! h using 2
    ext i j
    rw [Matrix.of_apply, LinearMap.BilinForm.toMatrix_apply]
    exact (pseudoInnerSL_apply (𝕜 := ℝ) _ _).symm)

/-- The inverse metric in a basis: the metric dual of the coordinate functional `bⁱ` is
`♯ bⁱ = ∑ⱼ (G⁻¹)ᵢⱼ bⱼ`, with `G` the Gram matrix. -/
lemma sharpL_coord_eq_sum (i : ι) :
    sharpL V (LinearMap.toContinuousLinearMap (b.coord i)) =
      ∑ j, (Matrix.of fun i j ↦ pseudoInner ℝ (b i) (b j) : Matrix ι ι ℝ)⁻¹ i j • b j := by
  set G : Matrix ι ι ℝ := Matrix.of fun i j ↦ pseudoInner ℝ (b i) (b j)
  have hG := isUnit_det_gram b
  -- Both sides pair with `b k` to `δᵢₖ`.
  have hk (k : ι) : pseudoInner ℝ (sharpL V (LinearMap.toContinuousLinearMap (b.coord i)) -
      ∑ j, G⁻¹ i j • b j) (b k) = 0 := by
    have h1 : pseudoInner ℝ (sharpL V (LinearMap.toContinuousLinearMap (b.coord i))) (b k) =
        (1 : Matrix ι ι ℝ) i k := by
      rw [pseudoInner_sharpL_left, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      simp only [eq_comm]
    have h2 : pseudoInner ℝ (∑ j, G⁻¹ i j • b j) (b k) = (1 : Matrix ι ι ℝ) i k := by
      rw [← Matrix.nonsing_inv_mul G hG, Matrix.mul_apply, ← pseudoInnerSL_apply (𝕜 := ℝ), map_sum,
        sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_apply, pseudoInnerSL_apply, smul_eq_mul]
      rfl
    rw [pseudoInner_sub_left, h1, h2, sub_self]
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  rw [← b.sum_repr w, ← pseudoInnerSL_apply (𝕜 := ℝ), map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, pseudoInnerSL_apply, hk k, smul_zero]

/-- The metric trace in a basis: `tr_g h = tr (G⁻¹ H)`, with `G` and `H` the Gram matrices of
the metric and of `h`. -/
lemma trace_inv_gram_mul_gram_eq_metricTrace (h : V →L[ℝ] V →L[ℝ] ℝ) :
    ((Matrix.of fun i j ↦ pseudoInner ℝ (b i) (b j) : Matrix ι ι ℝ)⁻¹ *
      Matrix.of fun i j ↦ h (b i) (b j)).trace = metricTrace h := by
  set G : Matrix ι ι ℝ := Matrix.of fun i j ↦ pseudoInner ℝ (b i) (b j)
  have hsymm : (G⁻¹).transpose = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    simp [G, real_pseudoInner_comm]
  rw [metricTrace_eq_sum b]
  simp only [sharpL_coord_eq_sum b, map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.transpose_apply G⁻¹ i j, hsymm]

/-- **Jacobi's formula for the metric**: in a basis, the Gram determinant of `g + s h` has
derivative `det G · tr_g h` at `s = 0`. -/
lemma hasDerivAt_det_gram_flatEquiv_add_smul (h : V →L[ℝ] V →L[ℝ] ℝ) :
    HasDerivAt (fun s : ℝ ↦
        (Matrix.of fun i j ↦ (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h) (b i) (b j)).det)
      ((Matrix.of fun i j ↦ pseudoInner ℝ (b i) (b j) : Matrix ι ι ℝ).det * metricTrace h) 0 := by
  have hA (i j : ι) : HasDerivAt
      (fun s : ℝ ↦
        (Matrix.of fun i j ↦ (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h) (b i) (b j)) i j)
      ((Matrix.of fun i j ↦ h (b i) (b j)) i j) 0 := by
    simp only [Matrix.of_apply, add_apply, smul_apply,
      smul_eq_mul]
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (h (b i) (b j)) |>.const_add
      (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) (b i) (b j))
  have h0 : (Matrix.of fun i j ↦ (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + (0 : ℝ) •
    h) (b i) (b j)) =
      Matrix.of fun i j ↦ pseudoInner ℝ (b i) (b j) := by
    ext i j
    simp
  have h' := Matrix.hasDerivAt_det_of_isUnit hA (by rw [h0]; exact isUnit_det_gram b)
  rw [h0, trace_inv_gram_mul_gram_eq_metricTrace] at h'
  exact h'

/-- The first variation of the volume density `√|det g|`: in a basis, `√|det G(s)|` for
`G(s)` the Gram matrix of `g + s h` has derivative `½ tr_g h · √|det G|` at `s = 0`, in every
signature (Sternberg (8.10): `∂G/∂g_{ij} = ½ G g^{ij}`). -/
lemma hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul (h : V →L[ℝ] V →L[ℝ] ℝ) :
    HasDerivAt (fun s : ℝ ↦ √|(Matrix.of fun i j ↦
        (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h) (b i) (b j)).det|)
      (2⁻¹ * metricTrace h *
        √|(Matrix.of fun i j ↦ pseudoInner ℝ (b i) (b j) : Matrix ι ι ℝ).det|) 0 := by
  set D := (Matrix.of fun i j ↦ pseudoInner ℝ (b i) (b j) : Matrix ι ι ℝ).det
  have hD : D ≠ 0 := (isUnit_det_gram b).ne_zero
  set f : ℝ → ℝ := fun s ↦
    (Matrix.of fun i j ↦ (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s •
      h) (b i) (b j)).det with hf
  have hf0 : f 0 = D := by
    simp only [f, D]
    congr 1
    ext i j
    simp
  have hdet : HasDerivAt f (D * metricTrace h) 0 := hasDerivAt_det_gram_flatEquiv_add_smul b h
  have habs : HasDerivAt (fun s ↦ |f s|) (SignType.sign D * (D * metricTrace h)) 0 := by
    have h1 := (hasDerivAt_abs (x := f 0) (by rw [hf0]; exact hD)).comp (0 : ℝ) hdet
    rw [hf0] at h1
    exact h1
  have hsqrt := habs.sqrt (by rw [hf0]; exact abs_ne_zero.mpr hD)
  refine hsqrt.congr_deriv ?_
  rw [hf0]
  have hpos : 0 < √|D| := Real.sqrt_pos.mpr (abs_pos.mpr hD)
  have hsq : √|D| * √|D| = |D| := Real.mul_self_sqrt (abs_nonneg D)
  rw [← mul_assoc, sign_mul_self, div_eq_iff (by positivity)]
  linear_combination (-metricTrace h) * hsq

/-- The first variation of a scalar-field Lagrangian density, in every signature: in a basis,
`(½ (g + s h)⁻¹(α, α) + c) √|det (g + s h)|` has derivative `-½ ⟨h, T⟩_g √|det g|` at `s = 0`,
with `T = α ⊗ α - (½ ⟪♯α, ♯α⟫ + c) g`: the inverse metric varies by `-h(♯α, ♯α)`
(`hasDerivAt_trace_inverse_flatEquiv_add_smul_comp`) and the volume by `½ tr_g h`
(`hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`). -/
lemma hasDerivAt_inverse_flatEquiv_add_smul_mul_sqrt_abs_det_gram (h : V →L[ℝ] V →L[ℝ] ℝ)
    (α : V →L[ℝ] ℝ) (c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (2⁻¹ * α ((((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s •
      h).inverse α) + c) *
        √|(Matrix.of fun i j ↦ (((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s •
          h) (b i) (b j)).det|)
      (-(2⁻¹ * metricInner h (α.smulRight α - ((pseudoInner ℝ (sharpL V α) (sharpL V α) / 2 + c) •
          pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ)) *
        √|(Matrix.of fun i j ↦ pseudoInner ℝ (b i) (b j) : Matrix ι ι ℝ).det|)) 0 := by
  have hL := (hasDerivAt_trace_inverse_flatEquiv_add_smul_comp h (k := fun _ ↦ α.smulRight α)
    (k' := 0) fun v w ↦ hasDerivAt_const _ _).const_mul 2⁻¹ |>.add_const c
  have h0 : (fun s : ℝ ↦ 2⁻¹ * LinearMap.trace ℝ V
      (((((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse) ∘L
        α.smulRight α).toLinearMap + c) =
      fun s ↦ 2⁻¹ * α ((((sharpEquiv V).symm : V →L[ℝ] V →L[ℝ] ℝ) + s • h).inverse α) + c := by
    funext s
    rw [trace_inverse_comp_smulRight]
  rw [h0] at hL
  refine (hL.mul (hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul b h)).congr_deriv ?_
  rw [flatEquiv_add_zero_smul, inverse_flatEquiv, metricInner_sub_right, metricInner_smul_right,
    metricInner_pseudoInnerSL, pseudoInner_sharpL_left,
    metricInner_eq_trace_sharpL h (k := α.smulRight α) ⟨fun a b ↦ by simp [mul_comm]⟩]
  simp only [metricTrace, map_zero, ContinuousLinearMap.toLinearMap_zero,
    ContinuousLinearMap.comp_zero, coe_flatEquiv_apply]
  ring

end Gram

end PseudoInnerProductSpace
