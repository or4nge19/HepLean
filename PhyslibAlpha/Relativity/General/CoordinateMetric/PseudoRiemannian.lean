/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Coordinates
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Lorentzian
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic

/-!
# Coordinate and pseudo-Riemannian metrics

The correspondence between spacetime tensors and tangent-space pairings.

## i. Overview

A coordinate metric gives a metric on the tangent bundle of every open subset of its
regular domain. Conversely an intrinsic metric gives a coordinate metric on the full
target of an extended chart, including boundary points.

## ii. Key results

- `CoordinateMetric.isContMDiffPseudoRiemannianBundle_iff` characterizes smoothness by the
  covariant components alone.
- `CoordinateMetric.metricForm_ofChart` recovers the intrinsic form in the chart frame.
- `CoordinateMetric.contDiffOn_ofChart_gComp` transfers regularity to the components.
- `CoordinateMetric.ofChart_tangentPseudoInner` recovers the original metric and inverse
  on the patch.

## iii. Table of contents

- A. The tangent bundle of a regular patch
- B. Reading a pseudo-Riemannian metric in coordinates

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Chapter 3,
  Metric Tensors. [ref: oneill_1983_semi_riemannian]

-/

@[expose] public section

open scoped Manifold ContDiff Topology
open Lorentz.Vector (basis)
open PseudoRiemannian

namespace GeneralRelativity.CoordinateMetric

variable {d : ℕ}

/-!

## A. The tangent bundle of a regular patch

-/

section Patch

variable (C : CoordinateMetric d) {U : TopologicalSpace.Opens (SpaceTime d)}
  (hU : (U : Set (SpaceTime d)) ⊆ C.domain)

/-- The metric on each tangent space of the patch. Keeping this local allows the same
patch to carry different spacetime metrics. -/
noncomputable abbrev tangentPseudoInner (x : U) :
    PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, SpaceTime d) x) where
  pseudoInnerSL := C.metricForm x
  pseudoInner_conj_symm v w := C.metricForm_symm x w v
  pseudoInner_nondegenerate :=
    (ContinuousLinearMap.isInvertible_iff_nondegenerate _).mp (C.metricForm_isInvertible (hU x.2))

/-- Smoothness of the metric section on a regular patch is equivalent to componentwise
smoothness, with no regularity assumption on the inverse components. -/
lemma isContMDiffPseudoRiemannianBundle_iff {n : ℕ∞ω} :
    letI := C.tangentPseudoInner hU
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, SpaceTime d) n (SpaceTime d)
      (TangentSpace 𝓘(ℝ, SpaceTime d) : U → Type _) ↔
      ∀ i j, ContDiffOn ℝ n (fun x ↦ C.gComp x i j) U := by
  let _ := C.tangentPseudoInner hU
  constructor
  · intro h i j x hx
    have hg := contMDiff_pseudoInnerSL 𝓘(ℝ, SpaceTime d) n (SpaceTime d)
      (TangentSpace 𝓘(ℝ, SpaceTime d) : U → Type _)
    have hreg := (TopologicalSpace.Opens.contMDiffAt_bilinearForm_iff
      (g := C.metricForm) (x₀ := (⟨x, hx⟩ : U))).mp (hg _)
    exact (C.contDiffAt_metricForm_iff.mp hreg i j).contDiffWithinAt
  · intro h
    refine ⟨fun x ↦ C.metricForm x, fun x ↦ ?_, fun _ _ _ ↦ rfl⟩
    exact (TopologicalSpace.Opens.contMDiffAt_bilinearForm_iff (g := C.metricForm)
      (x₀ := x)).mpr (C.contDiffAt_metricForm_iff.mpr fun i j ↦
        (h i j x x.2).contDiffAt (U.isOpen.mem_nhds x.2))

end Patch

/-- The pairing induced by the flat coordinate metric is the Minkowski product in every
spatial dimension. -/
lemma metricForm_minkowski (x : SpaceTime d) :
    (minkowski d).metricForm x = Lorentz.Vector.minkowskiProduct := by
  apply (metricForm_eq_iff _ _).mpr
  intro i j
  rw [Lorentz.Vector.minkowskiProduct_basis_left, Lorentz.Vector.basis_apply]
  simp only [gComp, minkowski, const, ofInvLeft,
    realLorentzTensor.coMetric_repr_apply_eq_minkowskiMatrix]
  by_cases h : i = j
  · simp [h]
  · simp [Ne.symm h, minkowskiMatrix.off_diag_zero h]

/-- On every open patch of flat spacetime the induced metric is the standard Lorentzian
metric. Its index and coindex are therefore those of the Minkowski product. -/
lemma tangentPseudoInner_minkowski {U : TopologicalSpace.Opens (SpaceTime d)} (x : U) :
    (minkowski d).tangentPseudoInner (U := U) (Set.subset_univ _) x =
      Lorentz.Vector.minkowskiPseudoInner d := by
  apply PseudoInnerProductSpace.ext
  exact metricForm_minkowski x.val

/-!

## B. Reading a pseudo-Riemannian metric in coordinates

-/

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (SpaceTime d) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] {p : M} {z : SpaceTime d}

variable (I) in
/-- The coordinate metric induced by a pseudo-Riemannian metric in the chart at `p`. -/
noncomputable def ofChart (p : M) : CoordinateMetric d :=
  ofMetricForm (metricInChart I p) (extChartAt I p).target
    (fun _ hz ↦ metricInChart_comm hz) (fun _ hz ↦ isInvertible_metricInChart hz)

@[simp]
lemma ofChart_domain : (ofChart I p).domain = (extChartAt I p).target := rfl

/-- On the full chart target the coordinate metric recovers the intrinsic pairing. -/
lemma metricForm_ofChart (hz : z ∈ (extChartAt I p).target) :
    (ofChart I p).metricForm z = metricInChart I p z :=
  metricForm_ofMetricForm _ _ _ _ hz

/-- The components are pairings of coordinate vectors. -/
lemma ofChart_gComp (hz : z ∈ (extChartAt I p).target) (i j : Fin 1 ⊕ Fin d) :
    (ofChart I p).gComp z i j = metricInChart I p z (basis i) (basis j) := by
  rw [← metricForm_basis, metricForm_ofChart hz]

/-- On manifolds with corners, regularity holds within the entire chart target. -/
lemma contDiffOn_ofChart_gComp {n : ℕ∞ω} [IsManifold I n M]
    [ContMDiffVectorBundle n (SpaceTime d) (TangentSpace I : M → Type _) I]
    [IsContMDiffPseudoRiemannianBundle I n (SpaceTime d) (TangentSpace I : M → Type _)]
    (p : M) (i j : Fin 1 ⊕ Fin d) :
    ContDiffOn ℝ n (fun z ↦ (ofChart I p).gComp z i j) (extChartAt I p).target := by
  have hg := contDiffOn_metricInChart_of_contMDiffVectorBundle (I := I) (n := n) p
  exact ((hg.clm_apply (contDiffOn_const (c := basis i))).clm_apply
    (contDiffOn_const (c := basis j))).congr fun _ hz ↦ ofChart_gComp hz i j

/-- Starting with a regular open patch, passing to its tangent metric and reading it
in the canonical chart recovers both tensors at every point of the patch. -/
lemma ofChart_tangentPseudoInner (C : CoordinateMetric d)
    {U : TopologicalSpace.Opens (SpaceTime d)} (hU : (U : Set (SpaceTime d)) ⊆ C.domain)
    (x y : U) :
    letI := C.tangentPseudoInner hU
    let D := ofChart 𝓘(ℝ, SpaceTime d) x
    D.g y = C.g y ∧ D.ginv y = C.ginv y := by
  let _ := C.tangentPseudoInner hU
  have hy : y ∈ (chartAt (SpaceTime d) x).source := by trivial
  have hz : y.val ∈ (extChartAt 𝓘(ℝ, SpaceTime d) x).target :=
    (extChartAt 𝓘(ℝ, SpaceTime d) x).map_source (by rwa [extChartAt_source])
  refine (metricForm_eq_iff_tensors _ hz (hU y.2)).mp ?_
  rw [metricForm_ofChart hz]
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  exact (metricInChart_apply (I := 𝓘(ℝ, SpaceTime d)) hy v w).trans (by
    rw [TopologicalSpace.Opens.symmL_trivializationAt_apply,
      TopologicalSpace.Opens.symmL_trivializationAt_apply]
    rfl)

end GeneralRelativity.CoordinateMetric
