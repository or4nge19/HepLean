/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Sharp
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Pullback

/-!
# Pseudo-Riemannian metrics on pullback bundles

The fibres of a pullback bundle `f *ᵖ V` carry the pseudo-inner products of the fibres of `V`, and
pulling back along a `C^n` map preserves a `C^n` pseudo-Riemannian structure, for every `n`, `∞`
and `ω` included.

## i. Overview

The fibres need not be normed or finite-dimensional.

## ii. Key results

* `IsContMDiffPseudoRiemannianBundle.pullback_of_contMDiff`

## iii. Table of contents

- A. Pseudo-Riemannian metrics on pullback bundles

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Sharp`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Pullback`
-/

/-!
## A. Pseudo-Riemannian metrics on pullback bundles
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace Bundle.Pullback

/-- The pseudo-inner product on a pullback fibre is the original fibre's structure. -/
instance instPseudoInnerProductSpace {𝕜 B B' : Type*} [RCLike 𝕜]
    (V : B → Type*) (f : B' → B) [∀ y, AddCommGroup (V y)] [∀ y, Module 𝕜 (V y)]
    [∀ y, TopologicalSpace (V y)] [∀ y, PseudoInnerProductSpace 𝕜 (V y)] (x : B') :
    PseudoInnerProductSpace 𝕜 ((f *ᵖ V) x) :=
  inferInstanceAs <| PseudoInnerProductSpace 𝕜 (V (f x))

end Bundle.Pullback

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, TopologicalSpace (V y)] [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, PseudoInnerProductSpace ℝ (V y)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [h : IsContMDiffPseudoRiemannianBundle I' n F V]

/-- Pulling back along a `C^n` map, in any continuous map class, preserves a `C^n`
pseudo-Riemannian structure. -/
lemma IsContMDiffPseudoRiemannianBundle.pullback_of_contMDiff
    {K : Type*} [FunLike K M M'] [ContinuousMapClass K M M'] (f : K)
    (hf : ContMDiff I I' n f) :
    IsContMDiffPseudoRiemannianBundle I n F ((f : M → M') *ᵖ V) := by
  obtain ⟨g, hg, hg_inner⟩ := h.exists_contMDiff
  let gp : ∀ x, ((f : M → M') *ᵖ V) x →L[ℝ] ((f : M → M') *ᵖ V) x →L[ℝ] ℝ :=
    fun x ↦ g (f x)
  refine ⟨gp, fun x ↦ ?_, fun x v w ↦ hg_inner (f x) v w⟩
  have hs := (hg (f x)).comp x (hf x)
  rw [contMDiffAt_totalSpace_iff] at hs
  rw [contMDiffAt_section_iff]
  refine hs.2.congr_of_eventuallyEq ?_
  filter_upwards [(hf x).continuousAt.preimage_mem_nhds
    ((trivializationAt F V (f x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V (f x)))] with y hy
  have hyp : y ∈ (trivializationAt F ((f : M → M') *ᵖ V) x).baseSet := hy
  ext v w
  simp only [hom_trivializationAt_apply]
  dsimp only [Function.comp_apply]
  rw [inCoordinates_apply_eq₂ hyp hyp (by trivial),
    inCoordinates_apply_eq₂ (𝕜 := ℝ) (E₃ := fun _ : M' ↦ ℝ) (F₃ := ℝ)
      (ϕ := g (f y)) hy hy (by trivial)]
  rw [← (trivializationAt F ((f : M → M') *ᵖ V) x).symmL_apply (R := ℝ) hyp v,
    ← (trivializationAt F ((f : M → M') *ᵖ V) x).symmL_apply (R := ℝ) hyp w,
    Bundle.Pullback.symmL_trivializationAt, Bundle.Pullback.symmL_trivializationAt,
    (trivializationAt F V (f x)).symmL_apply (R := ℝ) hy v,
    (trivializationAt F V (f x)).symmL_apply (R := ℝ) hy w]
  simp [gp, Trivial.trivialization]
  rfl

/-- Pulling back along a `C^n` map preserves a `C^n` pseudo-Riemannian structure. -/
instance IsContMDiffPseudoRiemannianBundle.pullback (f : C^n⟮I, M; I', M'⟯) :
    IsContMDiffPseudoRiemannianBundle I n F ((f : M → M') *ᵖ V) :=
  IsContMDiffPseudoRiemannianBundle.pullback_of_contMDiff f f.contMDiff
