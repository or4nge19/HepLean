/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Lift

/-!
# Regularity of horizontal lifts

Let `U` assign to each point `v` of the total space of `V` a tangent vector at `π v`.

## i. Overview

If `U` is
`C^n` at `v₀` and the local connection form in the trivialization at `π v₀` is `C^n` at `π v₀`,
then the horizontal lift of `U` is a `C^n` vector field on the total space at `v₀`. Over `ℝ`, on
a finite-dimensional Hausdorff manifold, a `C^n` connection with `n + 1 ≤ ∞` has `C^n` local
connection forms, so horizontal lifts of `C^n` fields along the projection are `C^n`.

## ii. Key results

* `CovariantDerivative.contMDiffAt_horizontalLift_of_localConnectionForm`: regularity from that
  of the local connection form.
* `CovariantDerivative.contMDiffAt_horizontalLift`: regularity for a connection `C^n` on a
  trivialization domain.
* `CovariantDerivative.contMDiff_horizontalLift`: regularity for a `C^n` connection over `ℝ`.

## iii. Table of contents

- A. Regularity of horizontal lifts

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Lift`
-/

/-!
## A. Regularity of horizontal lifts
-/

public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] {n : ℕ∞ω}

local notation "TV" => TangentSpace (I.prod 𝓘(𝕜, F)) (M := TotalSpace F V)

namespace CovariantDerivative

/-- If `Γ` is a `C^n` section of `Hom(V, Hom(TM, V))` at `π v₀` and `U` is `C^n` along the
projection at `v₀`, the vertical lift of `Γ v (U v)` is a `C^n` vector field at `v₀`. -/
lemma contMDiffAt_verticalAt_apply (v₀ : TotalSpace F V)
    {Γ : Π x : M, V x →L[𝕜] TangentSpace I x →L[𝕜] V x}
    (hΓ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] E →L[𝕜] F)
        (E := fun x ↦ V x →L[𝕜] TangentSpace I x →L[𝕜] V x) x (Γ x)) v₀.proj)
    {U : Π v : TotalSpace F V, TangentSpace I v.proj}
    (hU : ContMDiffAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, E)) n
      (fun v ↦ TotalSpace.mk' E v.proj (U v)) v₀) :
    ContMDiffAt (I.prod 𝓘(𝕜, F)) ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, E × F)) n
      (fun v ↦ TotalSpace.mk' (E × F) (E := TV) v
        (verticalAt (IB := I) v (Γ v.proj v.2 (U v)))) v₀ :=
  (Bundle.contMDiffAt_verticalAt_iff_trivializationAt v₀).mpr (contMDiffAt_totalSpace_iff.mp
    ((hΓ.comp v₀ (contMDiffAt_proj V)).clm_bundle_apply contMDiffAt_id |>.clm_bundle_apply
      hU)).2

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  (cov : CovariantDerivative I F V)

/-- The horizontal lift of a field `U` along the projection is `C^n` at `v₀` when `U` is, and the
local connection form in the trivialization at `π v₀` is `C^n` at `π v₀`. -/
lemma contMDiffAt_horizontalLift_of_localConnectionForm (v₀ : TotalSpace F V)
    (hΓ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] E →L[𝕜] F)
        (E := fun x ↦ V x →L[𝕜] TangentSpace I x →L[𝕜] V x) x
        (localConnectionForm I (trivializationAt F V v₀.proj) cov.isCovariantDerivativeOn x))
      v₀.proj)
    {U : Π v : TotalSpace F V, TangentSpace I v.proj}
    (hU : ContMDiffAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, E)) n
      (fun v ↦ TotalSpace.mk' E v.proj (U v)) v₀) :
    ContMDiffAt (I.prod 𝓘(𝕜, F)) ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, E × F)) n
      (fun v ↦ TotalSpace.mk' (E × F) (E := TV) v (cov.horizontalLift v (U v))) v₀ := by
  refine ((Bundle.contMDiffAt_mfderiv_symmL_trivializationAt v₀ hU).sub_section
    (contMDiffAt_verticalAt_apply v₀ hΓ hU)).congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj F V).continuousAt.preimage_mem_nhds
    ((trivializationAt F V v₀.proj).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V v₀.proj))] with v hv
  exact congrArg (TotalSpace.mk' (E × F) (E := TV) v) (eq_sub_of_add_eq
    (cov.horizontalLift_add_verticalAt_difference _ hv (U v)))

/-- The horizontal lift of a field `U` along the projection is `C^n` at `v₀` when `U` is, and the
connection is `C^n` on the base set of the trivialization at `π v₀`. -/
lemma contMDiffAt_horizontalLift [ContMDiffVectorBundle (n + 1) F V I]
    (v₀ : TotalSpace F V)
    [ContMDiffCovariantDerivativeOn F n cov (trivializationAt F V v₀.proj).baseSet]
    {U : Π v : TotalSpace F V, TangentSpace I v.proj}
    (hU : ContMDiffAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, E)) n
      (fun v ↦ TotalSpace.mk' E v.proj (U v)) v₀) :
    ContMDiffAt (I.prod 𝓘(𝕜, F)) ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, E × F)) n
      (fun v ↦ TotalSpace.mk' (E × F) (E := TV) v (cov.horizontalLift v (U v))) v₀ :=
  cov.contMDiffAt_horizontalLift_of_localConnectionForm v₀
    (contMDiffAt_localConnectionForm I _ cov.isCovariantDerivativeOn
      (mem_baseSet_trivializationAt F V v₀.proj)) hU

end CovariantDerivative

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (n + 1) M]
  [ContMDiffVectorBundle (n + 1) F V I]

/-- For a `C^n` connection with `n + 1 ≤ ∞`, the horizontal lift of a `C^n` field along the
projection is `C^n`. -/
lemma CovariantDerivative.contMDiff_horizontalLift
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov n]
    (hn : n + 1 ≤ ∞) {U : Π v : TotalSpace F V, TangentSpace I v.proj}
    (hU : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E)) n
      (fun v ↦ TotalSpace.mk' E v.proj (U v))) :
    ContMDiff (I.prod 𝓘(ℝ, F)) ((I.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, E × F)) n
      (fun v ↦ TotalSpace.mk' (E × F) (E := TangentSpace (I.prod 𝓘(ℝ, F))) v
        (cov.horizontalLift v (U v))) := fun v₀ ↦
  cov.contMDiffAt_horizontalLift_of_localConnectionForm v₀
    (cov.contMDiffAt_localConnectionForm_of_contMDiff _ hn
      (mem_baseSet_trivializationAt F V v₀.proj)) (hU v₀)

end Real
