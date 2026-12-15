/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Pullback
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LocalConnectionForm

/-!
# Pullback connections

A connection on a finite-rank vector bundle `V → M'` pulls back along a `C¹` map `f : M → M'` to
a connection on the pullback bundle `f *ᵖ V`.

## i. Overview

In the trivialization at `x` it differentiates the
coordinates of the section and adds the local connection form of the original connection
composed with the derivative of `f`. It acts on all sections of `f *ᵖ V`, not only on those of
the form `σ ∘ f`; on those it satisfies the chain rule `∇^f (σ ∘ f) = ∇σ ∘ df`, which
characterizes it on differentiable sections.

* `CovariantDerivative.pullback`: the pullback connection.

**Implementation notes**

The finite rank of `V` and the completeness of `𝕜` are the hypotheses of
`IsCovariantDerivativeOn.difference`, which defines the local connection form; neither base
needs to be finite-dimensional.

## ii. Key results

* `CovariantDerivative.pullback_apply_section`: the chain rule.
* `CovariantDerivative.pullback_eq_of_apply_section`: the chain rule characterizes the pullback
  connection on differentiable sections.

## iii. Table of contents

- A. Pullback connections

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Pullback`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LocalConnectionForm`
-/

/-!
## A. Pullback connections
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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module 𝕜 (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul 𝕜 (V y)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I']

/-- The *pullback* of a connection along a `C¹` map, a connection on the pullback bundle. -/
@[expose]
def pullback (cov : CovariantDerivative I' F V) (f : C^1⟮I, M; I', M'⟯) :
    CovariantDerivative I F ((f : M → M') *ᵖ V) where
  toFun σ x :=
    let A : TangentSpace I x →L[𝕜] ((f : M → M') *ᵖ V) x :=
      (localConnectionForm I' (trivializationAt F V (f x))
        cov.isCovariantDerivativeOn (f x) (σ x)).comp (mfderiv I I' f x)
    (trivializationAt F ((f : M → M') *ᵖ V) x).flatCovariantDerivative I σ x + A
  isCovariantDerivativeOnUniv := by
    constructor
    · intro σ τ x hσ hτ _
      have hflat :=
        Bundle.Trivialization.isCovariantDerivativeOn_flatCovariantDerivative_trivializationAt
          x |>.add hσ hτ (mem_singleton x)
      have hform := map_add (localConnectionForm I' (trivializationAt F V (f x))
        cov.isCovariantDerivativeOn (f x)) (σ x) (τ x)
      refine (congrArg₂ (fun (a : TangentSpace I x →L[𝕜] V (f x)) b ↦
        a + b.comp (mfderiv I I' f x)) hflat hform).trans ?_
      rw [ContinuousLinearMap.add_comp]
      exact add_add_add_comm _ _ _ _
    · intro σ g x hσ hg _
      have hflat :=
        Bundle.Trivialization.isCovariantDerivativeOn_flatCovariantDerivative_trivializationAt
          x |>.leibniz hσ hg (mem_singleton x)
      have hform := map_smul (localConnectionForm I' (trivializationAt F V (f x))
        cov.isCovariantDerivativeOn (f x)) (g x) (σ x)
      refine (congrArg₂ (fun (a : TangentSpace I x →L[𝕜] V (f x)) b ↦
        a + b.comp (mfderiv I I' f x)) hflat hform).trans ?_
      rw [ContinuousLinearMap.smul_comp]
      let v : V (f x) := σ x
      exact (add_right_comm _ _ _).trans
        (congrArg (· + (mvfderiv I g x).smulRight v) (smul_add _ _ _).symm)

/-- The pullback connection in the trivialization at `x`. -/
lemma pullback_apply (cov : CovariantDerivative I' F V) (f : C^1⟮I, M; I', M'⟯)
    (σ : Π x, ((f : M → M') *ᵖ V) x) (x : M) :
    cov.pullback f σ x =
      (trivializationAt F ((f : M → M') *ᵖ V) x).flatCovariantDerivative I σ x
      + (show TangentSpace I x →L[𝕜] ((f : M → M') *ᵖ V) x from
      (localConnectionForm I' (trivializationAt F V (f x))
          cov.isCovariantDerivativeOn (f x) (σ x)).comp (mfderiv I I' f x)) := rfl

omit [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul 𝕜 (V y)]
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I'] in
/-- The flat derivative of the pulled-back trivialization satisfies the chain rule. -/
lemma flatCovariantDerivative_pullback_section (f : C^1⟮I, M; I', M'⟯)
    {σ : Π y, V y} {x : M} (hσ : MDiffAt (T% σ) (f x)) :
    (trivializationAt F ((f : M → M') *ᵖ V) x).flatCovariantDerivative I
        (fun y ↦ σ (f y)) x =
      ((trivializationAt F V (f x)).flatCovariantDerivative I' σ (f x)).comp
        (mfderiv I I' f x) := by
  have hf := f.contMDiff.mdifferentiable (by simp) x
  have hd := Bundle.Trivialization.mdifferentiableAt_continuousLinearMapAt_trivializationAt hσ
  change ((trivializationAt F ((f : M → M') *ᵖ V) x).symmL 𝕜 x).comp
      (mvfderiv I (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜
        (f y) (σ (f y))) x) = _
  ext u
  change (trivializationAt F ((f : M → M') *ᵖ V) x).symmL 𝕜 x _ = _
  rw [Bundle.Pullback.symmL_trivializationAt]
  exact congrArg (fun L ↦ (trivializationAt F V (f x)).symmL 𝕜 (f x) (L u))
    (mvfderiv_comp x hd hf)

/-- The chain rule: on `σ ∘ f`, for `σ` differentiable at `f x`, the pullback connection is the
original connection composed with the derivative of `f`. -/
lemma pullback_apply_section (cov : CovariantDerivative I' F V) (f : C^1⟮I, M; I', M'⟯)
    {σ : Π y, V y} {x : M} (hσ : MDiffAt (T% σ) (f x)) :
    cov.pullback f (fun y ↦ σ (f y)) x =
      (cov σ (f x)).comp (mfderiv I I' f x) := by
  have hflat := flatCovariantDerivative_pullback_section f hσ
  have hform := localConnectionForm_apply (trivializationAt F V (f x))
    cov.isCovariantDerivativeOn (FiberBundle.mem_baseSet_trivializationAt F V (f x)) hσ
  exact (congrArg₂ (fun (a : TangentSpace I x →L[𝕜] V (f x))
      (b : TangentSpace I' (f x) →L[𝕜] V (f x)) ↦ a + b.comp (mfderiv I I' f x))
    hflat hform).trans (by simp only [ContinuousLinearMap.sub_comp]; abel)

/-- A connection on `f *ᵖ V` satisfying the chain rule on sections `σ ∘ f` at `x` agrees with
the pullback connection at `x` on every section of `f *ᵖ V` differentiable at `x`. A connection is
not determined on non-differentiable sections, so the equality is stated on differentiable
ones. -/
lemma pullback_eq_of_apply_section (cov : CovariantDerivative I' F V)
    (f : C^1⟮I, M; I', M'⟯) (cov' : CovariantDerivative I F ((f : M → M') *ᵖ V))
    {x : M} (h : ∀ (σ : Π y, V y), MDiffAt (T% σ) (f x) →
      cov' (fun y ↦ σ (f y)) x = (cov σ (f x)).comp (mfderiv I I' f x))
    {τ : Π y, ((f : M → M') *ᵖ V) y} (hτ : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨y, τ y⟩ : TotalSpace F ((f : M → M') *ᵖ V))) x) :
    cov' τ x = cov.pullback f τ x := by
  let σ := extend F (show V (f x) from τ x)
  have hσ : MDiffAt (T% σ) (f x) := mdifferentiableAt_extend I' F _
  have hf := f.contMDiff.mdifferentiable (by simp) x
  have hσf := hσ.pullback_section hf
  let D := cov'.isCovariantDerivativeOnUniv.difference
    (cov.pullback f).isCovariantDerivativeOnUniv x
  have hvalue : (show ((f : M → M') *ᵖ V) x from σ (f x)) = τ x :=
    extend_apply_self F (show V (f x) from τ x)
  have hD : D (τ x) = 0 := by
    rw [← hvalue]
    change cov'.isCovariantDerivativeOnUniv.difference
      (cov.pullback f).isCovariantDerivativeOnUniv x (σ (f x)) = 0
    have heval := cov'.isCovariantDerivativeOnUniv.difference_apply
      (cov.pullback f).isCovariantDerivativeOnUniv (mem_univ x) hσf
    refine heval.trans ?_
    exact sub_eq_zero.mpr ((h σ hσ).trans (cov.pullback_apply_section f hσ).symm)
  exact sub_eq_zero.mp <| (cov'.isCovariantDerivativeOnUniv.difference_apply
    (cov.pullback f).isCovariantDerivativeOnUniv (mem_univ x) hτ).symm.trans hD

end CovariantDerivative
