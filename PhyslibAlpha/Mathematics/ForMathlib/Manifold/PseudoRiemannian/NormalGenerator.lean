/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TrappedSurface
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Exponential

/-!
# Rescaling normal geodesics by the initial expansion

The time parameter of a maximal geodesic must belong to its domain.

## i. Overview

Outside the domain the
maximal geodesic returns its initial point. Rescaling the initial normal by a positive factor
and the parameter by its reciprocal preserves both domain membership and the endpoint.

## ii. Key results

* `CovariantDerivative.isGeodesicOn_maximalGeodesic_Icc` restricts the maximal solution
  to a nontrivial closed interval and identifies its initial velocity within that interval.
* `PseudoRiemannian.TimeOrientation.exists_normalized_generator_of_isFutureNullNormal`
  places the initial vector of a normal ray of negative expansion in the normalized set.

## iii. Table of contents

- A. Rescaling normal geodesics by the initial expansion

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TrappedSurface`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Exponential`
-/

/-!
## A. Rescaling normal geodesics by the initial expansion
-/

public section

open Bundle Set Filter Module MeasureTheory
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {s : Set ℝ} {a b : ℝ}

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- Every positive time in the maximal domain determines a closed geodesic segment
with the prescribed initial velocity, computed within the closed interval. -/
lemma CovariantDerivative.isGeodesicOn_maximalGeodesic_Icc {v : TangentBundle I M}
    (hb : 0 < b) (hdom : b ∈ cov.geodesicDomain v) :
    cov.IsGeodesicOn (cov.maximalGeodesic v) (Icc 0 b) ∧
      velocityWithin I (cov.maximalGeodesic v) (Icc 0 b) 0 = v := by
  have h0 := cov.zero_mem_geodesicDomain v
  have hs : Icc 0 b ⊆ cov.geodesicDomain v :=
    (cov.ordConnected_geodesicDomain v).out h0 hdom
  obtain ⟨hg, hv⟩ := cov.isGeodesicOn_maximalGeodesic v ⟨0, h0, b, hdom, hb.ne⟩
  have hu := uniqueDiffOn_Icc hb
  exact ⟨hg.mono hs hu, (velocityWithin_subset hs (hu 0 (left_mem_Icc.mpr hb.le))
    (hg.mdifferentiableWithinAt h0)).trans hv⟩

namespace PseudoRiemannian.TimeOrientation

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [IsLorentzian I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {ι : N → M} {o : TimeOrientation I M} {p : N} {k : TangentSpace I (ι p)}

/-- Normalize the initial velocity of a future null normal geodesic of negative expansion.
The endpoint and the positivity of its parameter are preserved. -/
lemma exists_normalized_generator_of_isFutureNullNormal
    [∀ x : N, PseudoInnerProductSpace ℝ (TangentSpace J x)]
    (h : IsIsometricImmersion J I 2 ι) (hk : o.IsFutureNullNormal J ι p k)
    (hθ : h.nullExpansion cov p k < 0) (hb : 0 < b)
    (hdom : b ∈ cov.geodesicDomain ⟨ι p, k⟩) :
    ∃ (l : TangentSpace I (ι p)) (t : ℝ),
      (⟨p, l⟩ : TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))) ∈
        o.normalizedFutureNullNormals h cov ∧
      0 < t ∧ t ∈ cov.geodesicDomain ⟨ι p, l⟩ ∧
      cov.maximalGeodesic ⟨ι p, l⟩ t = cov.maximalGeodesic ⟨ι p, k⟩ b := by
  obtain ⟨r, ⟨hr, hz⟩, -⟩ := existsUnique_pos_smul_mem_normalizedFutureNullNormals h cov hk hθ
  have hmul := mul_div_cancel₀ b hr.ne'
  have ht : r * (b / r) ∈ cov.geodesicDomain ⟨ι p, k⟩ := hmul.symm ▸ hdom
  obtain ⟨ht', he⟩ := cov.maximalGeodesic_smul ht
  rw [hmul] at he
  exact ⟨r • k, b / r, hz, div_pos hb hr, ht', he⟩

local notation "Dg" => pseudoLeviCivitaConnection I M

/-- On a closed future trapped surface any normal geodesic segment of positive duration admits
an expansion-normalized representation in the maximal domain. -/
lemma IsClosedFutureTrappedSurface.exists_normalized_generator
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    [ContMDiffCovariantDerivative Dg 1]
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hk : o.IsFutureNullNormal J ι p k) (hb : 0 < b)
    (hdom : b ∈ (Dg).geodesicDomain ⟨ι p, k⟩) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg,
      ∃ t : ℝ, 0 < t ∧ t ∈ (Dg).geodesicDomain ⟨ι z.proj, z.2⟩ ∧
        (Dg).maximalGeodesic ⟨ι z.proj, z.2⟩ t = (Dg).maximalGeodesic ⟨ι p, k⟩ b := by
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  obtain ⟨l, t, hz, ht, hd, he⟩ := exists_normalized_generator_of_isFutureNullNormal Dg
    (hi.isIsometricImmersion one_le_two) hk (hP.nullExpansion_neg hi hk) hb hdom
  exact ⟨⟨p, l⟩, hz, t, ht, hd, he⟩

end PseudoRiemannian.TimeOrientation
