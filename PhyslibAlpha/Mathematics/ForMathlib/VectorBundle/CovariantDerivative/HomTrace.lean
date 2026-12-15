/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LocalConnectionFormSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Trace

/-!
# The trace commutes with covariant differentiation

For any connection on a finite-rank bundle, the differential of the trace of an endomorphism
section is the trace of its derivative for the induced connection on `End V`.

## i. Overview

In a local frame
the induced derivative is the derivative of the coordinate matrix plus a commutator with the
connection coefficients, and commutators are traceless. No metric is involved.

This is the rule `C ∘ ∇ = d ∘ C` for the contraction `C`, which turns derivatives of Ricci and
scalar curvature into contractions of the derivative of curvature.

## ii. Key results

* `CovariantDerivative.mvfderiv_trace`: `d (tr A) (u) = tr (∇_u A)` for an endomorphism
  section `A` differentiable at the point.

## iii. Table of contents

- A. The trace commutes with covariant differentiation

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 2.11 (tensor derivations commute with contractions).
-/

/-!
## A. The trace commutes with covariant differentiation
-/

public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]

/-- The trace commutes with the induced connection on endomorphisms:
`d (tr A) (u) = tr (∇_u A)` for an endomorphism section differentiable at the point. -/
lemma mvfderiv_trace (cov : CovariantDerivative I F V) {A : Π x : M, V x →L[𝕜] V x}
    {x : M} (hA : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F)
      (E := fun y ↦ V y →L[𝕜] V y) y (A y)) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ LinearMap.trace 𝕜 (V y) (A y).toLinearMap) x u =
      LinearMap.trace 𝕜 (V x) ((cov.homBundle cov) A x u).toLinearMap := by
  classical
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x
  let Ã : M → F →L[𝕜] F := fun y ↦ ContinuousLinearMap.inCoordinates F V F V x y x y (A y)
  have hÃ : MDiffAt Ã x := ((mdifferentiableAt_hom_bundle _).mp hA).2
  let L : (F →L[𝕜] F) →L[𝕜] 𝕜 :=
    ((LinearMap.trace 𝕜 F).comp (ContinuousLinearMap.coeLM 𝕜)).toContinuousLinearMap
  let D : F →L[𝕜] F := mvfderiv I Ã x u
  -- The left side is the derivative of the coordinate trace.
  have hl : mvfderiv I (fun y ↦ LinearMap.trace 𝕜 (V y) (A y).toLinearMap) x u =
      LinearMap.trace 𝕜 F D.toLinearMap := by
    have hev : (fun y ↦ LinearMap.trace 𝕜 (V y) (A y).toLinearMap) =ᶠ[𝓝 x] (L ∘ Ã) := by
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      exact (ContinuousLinearMap.trace_inCoordinates hy (A y)).symm
    have hcongr : mvfderiv I (fun y ↦ LinearMap.trace 𝕜 (V y) (A y).toLinearMap) x =
        mvfderiv I (L ∘ Ã) x := by
      unfold mvfderiv
      rw [hev.mfderiv_eq, hev.self_of_nhds]
      rfl
    rw [hcongr, mvfderiv_comp_apply x L.mdifferentiableAt hÃ u, mvfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    rfl
  -- In the frame of `e`, the induced derivative is `D` plus a commutator.
  let Γu : V x →ₗ[𝕜] V x :=
    { toFun := fun v ↦ localConnectionForm I e cov.isCovariantDerivativeOn x v u
      map_add' := fun v w ↦ by simp
      map_smul' := fun c v ↦ by simp }
  have hr : ((cov.homBundle cov) A x u).toLinearMap =
      (e.symmL 𝕜 x).toLinearMap ∘ₗ D.toLinearMap ∘ₗ (e.continuousLinearMapAt 𝕜 x).toLinearMap +
        (Γu ∘ₗ (A x).toLinearMap - (A x).toLinearMap ∘ₗ Γu) := by
    ext v
    let Z : Π y : M, V y := fun y ↦ e.symmL 𝕜 y (e.continuousLinearMapAt 𝕜 x v)
    have hZ : MDiffAt (T% Z) x :=
      ((e.contMDiffOn_symmL_const (I := I) (n := 1) (e.continuousLinearMapAt 𝕜 x v)).contMDiffAt
        (e.open_baseSet.mem_nhds hx)).mdifferentiableAt one_ne_zero
    have hZx : Z x = v := e.symmL_continuousLinearMapAt hx v
    have hAZ : MDiffAt (T% (fun y ↦ A y (Z y))) x := hA.clm_bundle_apply hZ
    have h1 := cov.homBundle_apply cov hA hZ u
    have h2 := eq_flatCovariantDerivative_add_localConnectionForm e
      cov.isCovariantDerivativeOn hx hAZ
    have h3 := eq_flatCovariantDerivative_add_localConnectionForm e
      cov.isCovariantDerivativeOn hx hZ
    rw [e.flatCovariantDerivative_symmL_const _ hx, zero_add] at h3
    have hfun : (fun y ↦ e.continuousLinearMapAt 𝕜 y (A y (Z y))) =
        (ContinuousLinearMap.apply 𝕜 F (e.continuousLinearMapAt 𝕜 x v)) ∘ Ã := by
      funext y
      rfl
    have h4 : e.flatCovariantDerivative I (fun y ↦ A y (Z y)) x u =
        e.symmL 𝕜 x (D (e.continuousLinearMapAt 𝕜 x v)) := by
      simp only [Trivialization.flatCovariantDerivative, ContinuousLinearMap.comp_apply]
      rw [hfun, mvfderiv_comp_apply x
        (ContinuousLinearMap.apply 𝕜 F (e.continuousLinearMapAt 𝕜 x v)).mdifferentiableAt hÃ u,
        mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      rfl
    rw [hZx] at h1 h2 h3
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, LinearMap.coe_mk, AddHom.coe_mk, Γu]
    rw [h1, h2, h3, add_apply, h4]
    abel
  have : FiniteDimensional 𝕜 (V x) := VectorBundle.finiteDimensional 𝕜 F V x
  have hid : (e.continuousLinearMapAt 𝕜 x).toLinearMap ∘ₗ (e.symmL 𝕜 x).toLinearMap =
      LinearMap.id := by
    ext w
    exact e.continuousLinearMapAt_symmL hx w
  rw [hl, hr, map_add, map_sub, LinearMap.trace_comp_comm' (Γu) (A x).toLinearMap,
    sub_self, add_zero, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hid,
    LinearMap.comp_id]

end CovariantDerivative
