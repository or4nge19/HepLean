/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Pullback

/-!
# Composition of pullback connections

The local connection form of a pullback connection, in the trivialization at a point, is the
original local connection form composed with the derivative of the map.

## i. Overview

Hence pulling back along
`f` and then along `g` gives the same covariant derivative as pulling back along `f ∘ g`, on
every section; the fibres of the two pullback bundles agree, so no identification of their total
spaces is needed.

## ii. Key results

* `CovariantDerivative.localConnectionForm_pullback`: the local connection form of a pullback.
* `CovariantDerivative.pullback_comp_apply`: pullback along a composite.
* `CovariantDerivative.pullback_comp_apply_section`: the chain rule along a composite.

## iii. Table of contents

- A. Composition of pullback connections

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Pullback`
-/

/-!
## A. Composition of pullback connections
-/

public noncomputable section

open Bundle Set FiberBundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M'' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module 𝕜 (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul 𝕜 (V y)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I'']

/-- The local connection form of the pullback connection along `f` is the original one composed
with the derivative of `f`. -/
lemma localConnectionForm_pullback (cov : CovariantDerivative I'' F V)
    (f : C^1⟮I', M'; I'', M''⟯) (y : M') (v : ((f : M' → M'') *ᵖ V) y) :
    localConnectionForm I' (trivializationAt F ((f : M' → M'') *ᵖ V) y)
        (cov.pullback f).isCovariantDerivativeOn y v =
      (localConnectionForm I'' (trivializationAt F V (f y))
        cov.isCovariantDerivativeOn (f y) v).comp (mfderiv I' I'' f y) := by
  let σ : Π z, ((f : M' → M'') *ᵖ V) z := extend F v
  have hσ : MDifferentiableAt I' (I'.prod 𝓘(𝕜, F))
      (fun z ↦ (⟨z, σ z⟩ : TotalSpace F ((f : M' → M'') *ᵖ V))) y :=
    mdifferentiableAt_extend I' F v
  have hvalue : σ y = v := extend_apply_self F v
  rw [← hvalue, localConnectionForm_apply _ _ (mem_baseSet_trivializationAt _ _ _) hσ]
  rw [pullback_apply]
  abel

/-- Pulling back along `f ∘ g` agrees with pulling back along `f` and then along `g`, on every
section, differentiable or not. -/
lemma pullback_comp_apply (cov : CovariantDerivative I'' F V)
    (f : C^1⟮I', M'; I'', M''⟯) (g : C^1⟮I, M; I', M'⟯)
    (σ : Π x, (((f.comp g : C^1⟮I, M; I'', M''⟯) : M → M'') *ᵖ V) x) (x : M) :
    (cov.pullback f).pullback g (fun y ↦ σ y) x = cov.pullback (f.comp g) σ x := by
  let A : TangentSpace I x →L[𝕜] V (f (g x)) :=
    (trivializationAt F ((g : M → M') *ᵖ ((f : M' → M'') *ᵖ V)) x).flatCovariantDerivative
      I (fun y ↦ σ y) x
  let B : TangentSpace I x →L[𝕜] V (f (g x)) :=
    (trivializationAt F ((f.comp g : M → M'') *ᵖ V) x).flatCovariantDerivative I σ x
  have hflat : A = B := by
    ext u
    change (trivializationAt F ((g : M → M') *ᵖ ((f : M' → M'') *ᵖ V)) x).symmL 𝕜 x _ = _
    rw [Pullback.symmL_trivializationAt, Pullback.symmL_trivializationAt]
    change _ = (trivializationAt F ((f.comp g : M → M'') *ᵖ V) x).symmL 𝕜 x _
    rw [Pullback.symmL_trivializationAt]
    rfl
  change A + (show TangentSpace I x →L[𝕜] V (f (g x)) from
    (localConnectionForm I' (trivializationAt F ((f : M' → M'') *ᵖ V) (g x))
      (cov.pullback f).isCovariantDerivativeOn (g x) (σ x)).comp (mfderiv I I' g x)) =
    B + (localConnectionForm I'' (trivializationAt F V (f (g x)))
      cov.isCovariantDerivativeOn (f (g x)) (σ x)).comp (mfderiv I I'' (f ∘ g) x)
  rw [hflat]
  erw [localConnectionForm_pullback cov f (g x) (σ x)]
  rw [mfderiv_comp x (f.contMDiff.mdifferentiable (by simp) (g x))
    (g.contMDiff.mdifferentiable (by simp) x)]
  rfl

/-- Pulling back along the identity does not change the connection on sections differentiable
at the point. -/
lemma pullback_id_apply (cov : CovariantDerivative I'' F V) {σ : Π y, V y} {x : M''}
    (hσ : MDifferentiableAt I'' (I''.prod 𝓘(𝕜, F)) (T% σ) x) :
    cov.pullback (ContMDiffMap.id : C^1⟮I'', M''; I'', M''⟯) (fun y ↦ σ y) x =
      cov σ x := by
  calc
    _ = (cov σ x).comp (mfderiv I'' I'' id x) :=
      cov.pullback_apply_section (ContMDiffMap.id : C^1⟮I'', M''; I'', M''⟯) hσ
    _ = _ := by rw [mfderiv_id, ContinuousLinearMap.comp_id]

/-- The chain rule along `g` for a section of `f *ᵖ V` differentiable at `g x`, which need not be
of the form `σ ∘ f`. -/
lemma pullback_comp_apply_section (cov : CovariantDerivative I'' F V)
    (f : C^1⟮I', M'; I'', M''⟯) (g : C^1⟮I, M; I', M'⟯)
    {σ : Π y, ((f : M' → M'') *ᵖ V) y} {x : M}
    (hσ : MDifferentiableAt I' (I'.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨y, σ y⟩ : TotalSpace F ((f : M' → M'') *ᵖ V))) (g x)) :
    cov.pullback (f.comp g) (fun y ↦ σ (g y)) x =
      ((cov.pullback f) σ (g x)).comp (mfderiv I I' g x) :=
  (cov.pullback_comp_apply f g (fun y ↦ σ (g y)) x).symm.trans
    ((cov.pullback f).pullback_apply_section g hσ)

end CovariantDerivative
