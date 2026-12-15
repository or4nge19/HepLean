/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.CauchyHyperbolic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CausalPlain

/-!
# Cauchy hypersurfaces of Lipschitz Lorentzian metrics give global hyperbolicity

For a Lorentzian metric whose components are Lipschitz near the centre of every chart, on a
paracompact Hausdorff manifold without boundary, the cone structure of a time orientation with a
Cauchy hypersurface is globally hyperbolic.

## i. Overview

The metric is causally plain
(`PseudoRiemannian.TimeOrientation.isCausallyPlain_coneStructure_of_locallyLipschitz`) and its cone
structure continuous, so `ConeStructure.IsCauchyHypersurface.isGloballyHyperbolic` applies with no
further hypothesis.

## ii. Key results

* `PseudoRiemannian.TimeOrientation.isGloballyHyperbolic_of_isCauchyHypersurface`: O'Neill,
  Corollary 14.39, converse half.

O'Neill's Corollary 14.39 is stated for smooth metrics and piecewise smooth causal curves; here the
metric components are Lipschitz, the model is any model with corners without boundary points, and
causal curves are locally Lipschitz (their comparison with O'Neill's is not proved here).

## iii. Table of contents

- A. Cauchy hypersurfaces of Lipschitz Lorentzian metrics give global hyperbolicity

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Definition 14.28, p. 415; Corollary 14.39, p. 422.
-/

/-!
## A. Cauchy hypersurfaces of Lipschitz Lorentzian metrics give global hyperbolicity
-/

@[expose] public section

open Set Filter Manifold
open scoped Topology Manifold

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsLorentzian I M] [BoundarylessManifold I M] [T2Space M] [ParacompactSpace M]

/-- **A Cauchy hypersurface gives global hyperbolicity** for a Lorentzian metric with components
Lipschitz near the centre of every chart (O'Neill, Corollary 14.39, converse half, for smooth
metrics): the cone structure of a time orientation is continuous and causally plain. -/
lemma TimeOrientation.isGloballyHyperbolic_of_isCauchyHypersurface (o : TimeOrientation I M)
    (hg : ∀ x : M, ∃ K, ∃ U ∈ 𝓝 (extChartAt I x x), LipschitzOnWith K (metricInChart I x) U)
    {S : Set M} (hS : o.coneStructure.IsCauchyHypersurface S) :
    o.coneStructure.IsGloballyHyperbolic := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · exact ⟨fun p ↦ isEmptyElim p, fun _ _ _ _ ↦ (Set.toFinite _).isCompact⟩
  have := finiteDimensional_of_isLorentzian (I := I) x
  have := isContMDiffPseudoRiemannianBundle_zero_of_continuousWithinAt (I := I) (M := M)
    fun y ↦ by
      obtain ⟨K, U, hU, hK⟩ := hg y
      exact (hK.continuousOn.continuousAt hU).continuousWithinAt
  exact hS.isGloballyHyperbolic o.isContinuous_coneStructure.toIsProper
    (o.isCausallyPlain_coneStructure_of_locallyLipschitz hg)

end PseudoRiemannian
