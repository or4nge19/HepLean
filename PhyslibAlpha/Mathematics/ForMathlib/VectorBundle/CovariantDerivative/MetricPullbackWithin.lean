/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurveWithin
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.ContMDiff.FiniteDimension

/-!
# Metric compatibility within a set

For a connection `∇` compatible with a pseudo-Riemannian metric on `V`, the pairing of two
sections `σ`, `τ` of `V` along any map `f : N → M` differentiates within any set `u` by the product
rule `d_u ⟪σ, τ⟫ = ⟪D σ, τ⟫ + ⟪σ, D τ⟫`, where `D` is the covariant derivative within `u`
(`CovariantDerivative.pullbackWithin`).

## i. Overview

Along a curve it reads
`(⟪σ, τ⟫)' = ⟪σ', τ⟫ + ⟪σ, τ'⟫` with derivatives within the parameter set, the form in which O'Neill
states metric compatibility (Proposition 3.18 (4)), here at the ends of closed intervals and at
corners as well.

**Implementation notes**

The proof reads the metric in the trivialization of `V` at `f x` as a field `B` of bilinear forms
on the model fibre, differentiable at `f x` by the finite-dimensional evaluation criterion, and
compatibility enters only through the sections constant in that trivialization. The statements
beat O'Neill's (smooth curves on open intervals, Levi-Civita connections of the tangent bundle) by
holding within any set of unique differentiability, along any map, in any signature, for every
metric connection on every finite-rank bundle.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.mvfderivWithin_inner_pullbackWithin`: the product
  rule along a map within a set.
* `CovariantDerivative.IsPseudoMetricCompatible.derivWithin_inner_covDerivWithin`: the product
  rule along a curve within a parameter set.

## iii. Table of contents

- A. Metric compatibility within a set

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 3.18.
-/

/-!
## A. Metric compatibility within a set
-/

public section

open Bundle Set Filter NormedSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [∀ y, PseudoInnerProductSpace ℝ (V y)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] [IsContMDiffPseudoRiemannianBundle I 1 F V]
  {cov : CovariantDerivative I F V}

/-- **Metric compatibility within a set.** For a metric connection, the pairing of two sections
along `f` that are differentiable within `u` at `x` satisfies the product rule within `u`. -/
lemma IsPseudoMetricCompatible.mvfderivWithin_inner_pullbackWithin
    (hcov : cov.IsPseudoMetricCompatible) {f : N → M} {u : Set N} {x : N}
    {σ τ : Π y, V (f y)} (hu : UniqueMDiffWithinAt J u x)
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(ℝ, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u x)
    (hτ : MDifferentiableWithinAt J (I.prod 𝓘(ℝ, F))
      (fun y ↦ (⟨f y, τ y⟩ : TotalSpace F V)) u x) (a : TangentSpace J x) :
    mvfderivWithin J (fun y ↦ pseudoInner ℝ (σ y) (τ y)) u x a =
      pseudoInner ℝ (cov.pullbackWithin J f u σ x a) (τ x) +
        pseudoInner ℝ (σ x) (cov.pullbackWithin J f u τ x a) := by
  have hx := FiberBundle.mem_baseSet_trivializationAt F V (f x)
  have hf : MDifferentiableWithinAt J I f u x :=
    ((mdifferentiableWithinAt_totalSpace I _).1 hσ).1
  have hφ :=
    Bundle.Trivialization.mdifferentiableWithinAt_continuousLinearMapAt_trivializationAt hσ
  have hψ :=
    Bundle.Trivialization.mdifferentiableWithinAt_continuousLinearMapAt_trivializationAt hτ
  -- the metric in the trivialization at `f x`
  let B : M → F →L[ℝ] F →L[ℝ] ℝ := fun q ↦ LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V q)
        ((trivializationAt F V (f x)).symmL ℝ q c)).comp ((trivializationAt F V (f x)).symmL ℝ q)
      map_add' := fun c c' ↦ by
        ext d
        simp only [map_add, add_apply, ContinuousLinearMap.comp_apply]
      map_smul' := fun r c ↦ by
        ext d
        simp only [map_smul, smul_apply, ContinuousLinearMap.comp_apply, RingHom.id_apply] }
  have hBapply (q : M) (c d : F) : B q c d =
      pseudoInner ℝ ((trivializationAt F V (f x)).symmL ℝ q c)
        ((trivializationAt F V (f x)).symmL ℝ q d) :=
    PseudoInnerProductSpace.pseudoInnerSL_apply _ _
  have hs (c : F) : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (T% (fun q ↦ (trivializationAt F V (f x)).symmL ℝ q c)) (f x) :=
    ((trivializationAt F V (f x)).contMDiffOn_symmL_const c).contMDiffAt
      ((trivializationAt F V (f x)).open_baseSet.mem_nhds hx)
  have hB : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) B (f x) := by
    refine (contMDiffAt_clm_apply.2 fun c ↦ contMDiffAt_clm_apply.2 fun d ↦ ?_).mdifferentiableAt
      one_ne_zero
    have hfun : (fun q ↦ B q c d) = fun q ↦ pseudoInner ℝ
        ((trivializationAt F V (f x)).symmL ℝ q c) ((trivializationAt F V (f x)).symmL ℝ q d) :=
      funext fun q ↦ hBapply q c d
    rw [hfun]
    exact (hs c).pseudoInner_bundle (hs d)
  -- compatibility on the sections constant in the trivialization
  have hmet (w : TangentSpace I (f x)) (c d : F) : mvfderiv I B (f x) w c d =
      pseudoInner ℝ (cov (fun q ↦ (trivializationAt F V (f x)).symmL ℝ q c) (f x) w)
          ((trivializationAt F V (f x)).symmL ℝ (f x) d) +
        pseudoInner ℝ ((trivializationAt F V (f x)).symmL ℝ (f x) c)
          (cov (fun q ↦ (trivializationAt F V (f x)).symmL ℝ q d) (f x) w) := by
    have h := hcov.mvfderiv_inner_eq (fun _ ↦ w) ((hs c).mdifferentiableAt one_ne_zero)
      ((hs d).mdifferentiableAt one_ne_zero)
    have hfun : (fun q ↦ pseudoInner ℝ ((trivializationAt F V (f x)).symmL ℝ q c)
        ((trivializationAt F V (f x)).symmL ℝ q d)) = fun q ↦ B q c d :=
      funext fun q ↦ (hBapply q c d).symm
    rw [hfun, mvfderiv_clm_apply_const (hB.clm_apply (mdifferentiableAt_const (c := c))) d,
      mvfderiv_clm_apply_const hB c] at h
    exact h
  -- the pairing of `σ` and `τ` in the trivialization
  have hev : (fun y ↦ pseudoInner ℝ (σ y) (τ y)) =ᶠ[𝓝[u] x] fun y ↦ B (f y)
      ((trivializationAt F V (f x)).continuousLinearMapAt ℝ (f y) (σ y))
      ((trivializationAt F V (f x)).continuousLinearMapAt ℝ (f y) (τ y)) := by
    filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin
      ((trivializationAt F V (f x)).open_baseSet.mem_nhds hx)] with y hy
    rw [hBapply, (trivializationAt F V (f x)).symmL_continuousLinearMapAt hy,
      (trivializationAt F V (f x)).symmL_continuousLinearMapAt hy]
  have hBf : MDifferentiableWithinAt J 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) (fun y ↦ B (f y)) u x :=
    hB.comp_mdifferentiableWithinAt x hf
  have hdB : mvfderivWithin J (fun y ↦ B (f y)) u x a = mvfderiv I B (f x)
      (mfderivWithin J I f u x a) := by
    exact DFunLike.congr_fun (mvfderiv_comp_mfderivWithin x hB hf hu) a
  rw [hev.mvfderivWithin_eq (by simp only [hBapply,
      (trivializationAt F V (f x)).symmL_continuousLinearMapAt hx]),
    mvfderivWithin_clm_apply hu (hBf.clm_apply hφ) hψ, mvfderivWithin_clm_apply hu hBf hφ, hdB,
    add_apply, hmet, hBapply (f x), hBapply (f x)]
  unfold pullbackWithin
  simp only [add_apply, ContinuousLinearMap.comp_apply, pseudoInner_add_left,
    pseudoInner_add_right,
    (trivializationAt F V (f x)).symmL_continuousLinearMapAt hx]
  abel

/-- **Metric compatibility along a curve within a parameter set.** For a metric connection, the
pairing of two sections along `γ` that are differentiable within `s` at `t` satisfies
`(⟪σ, τ⟫)' = ⟪σ', τ⟫ + ⟪σ, τ'⟫` with derivatives within `s`. -/
lemma IsPseudoMetricCompatible.derivWithin_inner_covDerivWithin
    (hcov : cov.IsPseudoMetricCompatible) {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    {σ τ : Π u, V (γ u)} (hs : UniqueDiffWithinAt ℝ s t)
    (hσ : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun u ↦ (⟨γ u, σ u⟩ : TotalSpace F V)) s t)
    (hτ : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun u ↦ (⟨γ u, τ u⟩ : TotalSpace F V)) s t) :
    derivWithin (fun u ↦ pseudoInner ℝ (σ u) (τ u)) s t =
      pseudoInner ℝ (cov.covDerivWithin γ s σ t) (τ t) +
        pseudoInner ℝ (σ t) (cov.covDerivWithin γ s τ t) := by
  have h := hcov.mvfderivWithin_inner_pullbackWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs) hσ hτ
    ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
  rw [mvfderivWithin_eq_fderivWithin] at h
  exact h

end CovariantDerivative
