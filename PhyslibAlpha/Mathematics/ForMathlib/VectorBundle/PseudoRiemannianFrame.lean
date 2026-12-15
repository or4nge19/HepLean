/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Sharp
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Smoothness detected by metric pairings with a frame

Let `E` be a real vector bundle of finite rank with a `C^n` pseudo-Riemannian metric, of any
signature.

## i. Overview

A section of `E` is `C^n` on an open subset of a frame domain exactly when its metric
pairings with the local frame are: the pairings give a `C^n` covector section, and the inverse
metric recovers the section. A bundled `C^n` metric `g : ContMDiffPseudoRiemannianMetric IB n F E`
makes `E` a `C^n` pseudo-Riemannian bundle for the fibrewise pseudo-inner products it defines.

**Implementation notes**

`Bundle.ContMDiffPseudoRiemannianMetric.isContMDiffPseudoRiemannianBundle` is a theorem and not an
instance: it is stated for the fibrewise structure
`Bundle.ContMDiffPseudoRiemannianMetric.toPseudoInnerProductSpace`, and `g` does not appear in its
conclusion, so instance search cannot find it.

## ii. Key results

* `Bundle.Trivialization.contMDiffOn_section_iff_inner_symmL`,
  `Bundle.Trivialization.contMDiffOn_section_iff_inner_symmL_of_subset`: a section is `C^n` on a
  frame domain exactly when its pairings with the frame are.
* `Bundle.ContMDiffPseudoRiemannianMetric.isContMDiffPseudoRiemannianBundle`: a bundled `C^n`
  metric is a `C^n` pseudo-Riemannian bundle structure.

## iii. Table of contents

- A. Smoothness detected by metric pairings with a frame

## iv. References

* `Mathlib.Topology.VectorBundle.FiniteDimensional`
-/

/-!
## A. Smoothness detected by metric pairings with a frame
-/

public section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Bundle.Trivialization

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB]
  [IsContMDiffPseudoRiemannianBundle IB n F E]

/-- Metric pairings with the frame detect smoothness on an open subset of a frame domain.
Nondegeneracy suffices: the inverse metric recovers the section from its metric dual. -/
lemma contMDiffOn_section_iff_inner_symmL_of_subset (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] {s : Set B} (hs : IsOpen s) (hse : s ⊆ e.baseSet)
    (V : ∀ x, E x) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun x ↦ TotalSpace.mk' F x (V x)) s ↔
      ∀ w : F, ContMDiffOn IB 𝓘(ℝ, ℝ) n
        (fun x ↦ pseudoInner ℝ (V x) (e.symmL ℝ x w)) s := by
  refine ⟨fun h w ↦ h.pseudoInner_bundle ((e.contMDiffOn_symmL_const w).mono hse), fun h ↦ ?_⟩
  have : ∀ x, T2Space (E x) := fun x ↦ FiberBundle.t2Space F E x
  have : ∀ x, FiniteDimensional ℝ (E x) := fun x ↦ VectorBundle.finiteDimensional ℝ F E x
  have hflat : ContMDiffOn IB (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ E x →L[ℝ] ℝ) x
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (V x))) s := by
    refine e.contMDiffOn_hom_section_of_symmL_of_subset (F₂ := ℝ)
      (E₂ := Bundle.Trivial B ℝ) hs hse _ fun w x hx ↦ ?_
    rw [Bundle.contMDiffWithinAt_totalSpace_iff]
    exact ⟨contMDiffWithinAt_id, by
      simpa [PseudoInnerProductSpace.pseudoInnerSL_apply] using h w x hx⟩
  simpa only [PseudoInnerProductSpace.sharpL_pseudoInnerSL] using hflat.sharpL_bundle

/-- Metric pairings with a local frame detect smoothness on the frame domain, in every signature.
-/
lemma contMDiffOn_section_iff_inner_symmL (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] (V : ∀ x, E x) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun x ↦ TotalSpace.mk' F x (V x)) e.baseSet ↔
      ∀ w : F, ContMDiffOn IB 𝓘(ℝ, ℝ) n
        (fun x ↦ pseudoInner ℝ (V x) (e.symmL ℝ x w)) e.baseSet :=
  e.contMDiffOn_section_iff_inner_symmL_of_subset e.open_baseSet subset_rfl V

end Bundle.Trivialization

namespace Bundle.ContMDiffPseudoRiemannianMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- A bundled `C^n` metric is a `C^n` pseudo-Riemannian bundle for the fibrewise pseudo-inner
products it defines. Use it after `letI := g.toPseudoInnerProductSpace`: instance search cannot
find it, since `g` is not determined by the goal. -/
lemma isContMDiffPseudoRiemannianBundle (g : ContMDiffPseudoRiemannianMetric IB n F E) :
    letI : ∀ b : B, PseudoInnerProductSpace ℝ (E b) := g.toPseudoInnerProductSpace
    IsContMDiffPseudoRiemannianBundle IB n F E :=
  letI : ∀ b : B, PseudoInnerProductSpace ℝ (E b) := g.toPseudoInnerProductSpace
  ⟨g.pseudoInner, g.contMDiff, fun _ _ _ ↦ rfl⟩

end Bundle.ContMDiffPseudoRiemannianMetric
