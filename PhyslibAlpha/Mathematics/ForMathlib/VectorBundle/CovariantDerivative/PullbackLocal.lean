/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Pullback

/-!
# Pullback connections in any local frame

For a trivialization `e` of `V` in the atlas, the pullback connection along `f` is, on the
preimage of the base set of `e`, the flat derivative of the pulled-back trivialization plus the
local connection form of `e` composed with the derivative of `f`, on every section of `f *ᵖ V`
differentiable at the point (`CovariantDerivative.pullback_eq_flat_add_localConnectionForm`).

## i. Overview

Unlike the definition, which uses the trivialization at each point, this formula uses one
trivialization on an open set, as regularity proofs need.

## ii. Key results

* `Bundle.Trivialization.flatCovariantDerivative_pullback`
* `pullback_eq_flat_add_localConnectionForm`

## iii. Table of contents

- A. Pullback connections in any local frame

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Pullback`
-/

/-!
## A. Pullback connections in any local frame
-/

public noncomputable section

open Bundle FiberBundle Set
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module 𝕜 (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul 𝕜 (V y)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I']

omit [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul 𝕜 (V y)] in
/-- The flat derivative of a pulled-back trivialization satisfies the chain rule on sections
`σ ∘ f`. -/
lemma Bundle.Trivialization.flatCovariantDerivative_pullback
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (f : C^1⟮I, M; I', M'⟯) {x : M} (hx : f x ∈ e.baseSet)
    {σ : Π y, V y} (hσ : MDiffAt (T% σ) (f x)) :
    (e.pullback f).flatCovariantDerivative I (fun y ↦ σ (f y)) x =
      (e.flatCovariantDerivative I' σ (f x)).comp (mfderiv I I' f x) := by
  have hf := f.contMDiff.mdifferentiable (by simp) x
  have hd := e.mdifferentiableAt_continuousLinearMapAt_section hx hσ
  ext u
  change (e.pullback f).symmL 𝕜 x _ = _
  rw [Bundle.Trivialization.pullback_symmL]
  exact congrArg (fun L ↦ e.symmL 𝕜 (f x) (L u)) (mvfderiv_comp x hd hf)

namespace CovariantDerivative

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

/-- The pullback connection in a trivialization `e` of the atlas: the flat derivative of the
pulled-back trivialization plus the local connection form of `e` composed with the derivative of
`f`, on every section of `f *ᵖ V` differentiable at `x`. -/
lemma pullback_eq_flat_add_localConnectionForm (cov : CovariantDerivative I' F V)
    (f : C^1⟮I, M; I', M'⟯) (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {x : M} (hx : f x ∈ e.baseSet) {σ : Π y, ((f : M → M') *ᵖ V) y}
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨y, σ y⟩ : TotalSpace F ((f : M → M') *ᵖ V))) x) :
    cov.pullback f σ x = (e.pullback f).flatCovariantDerivative I σ x +
      (show TangentSpace I x →L[𝕜] ((f : M → M') *ᵖ V) x from
        (localConnectionForm I' e cov.isCovariantDerivativeOn (f x) (σ x)).comp
          (mfderiv I I' f x)) := by
  let τ := extend F (show V (f x) from σ x)
  have hτ : MDiffAt (T% τ) (f x) := mdifferentiableAt_extend I' F _
  have hf := f.contMDiff.mdifferentiable (by simp) x
  have hτf := hτ.pullback_section hf
  have hvalue : (show ((f : M → M') *ᵖ V) x from τ (f x)) = σ x :=
    extend_apply_self F (show V (f x) from σ x)
  have hcov := (cov.pullback f).isCovariantDerivativeOn
    (s := (e.pullback f).baseSet)
  have hflat := (e.pullback f).isCovariantDerivativeOn_flatCovariantDerivative (I := I)
  let D := hcov.difference hflat x
  have hDτ := hcov.difference_apply hflat hx hτf
  have hDσ := hcov.difference_apply hflat hx hσ
  have hchain := cov.pullback_apply_section f hτ
  have hflatChain := e.flatCovariantDerivative_pullback f hx hτ
  have hform := localConnectionForm_apply e cov.isCovariantDerivativeOn hx hτ
  have hD : (show TangentSpace I x →L[𝕜] V (f x) from D (τ (f x))) =
      (localConnectionForm I' e cov.isCovariantDerivativeOn (f x) (τ (f x))).comp
        (mfderiv I I' f x) := by
    refine hDτ.trans ?_
    exact (congrArg₂ (fun (a b : TangentSpace I x →L[𝕜] V (f x)) ↦ a - b)
      hchain hflatChain).trans
      ((ContinuousLinearMap.sub_comp _ _ _).symm.trans
        (congrArg (fun L ↦ L.comp (mfderiv I I' f x)) hform.symm))
  have hDvalue := congrArg D hvalue
  have hformValue := congrArg (fun v : V (f x) ↦
    (localConnectionForm I' e cov.isCovariantDerivativeOn (f x) v).comp
      (mfderiv I I' f x)) hvalue
  have hsub := hDσ.symm.trans (hDvalue.symm.trans (hD.trans hformValue))
  exact (sub_eq_iff_eq_add.mp hsub).trans (add_comm _ _)

end CovariantDerivative
