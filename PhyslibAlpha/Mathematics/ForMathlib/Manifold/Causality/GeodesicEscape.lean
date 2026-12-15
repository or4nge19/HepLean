/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.CauchyHyperbolic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.GeodesicEscape
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Escape of a causal geodesic at a finite endpoint

A finite excluded affine endpoint gives a future inextendible curve.

## i. Overview

Global hyperbolicity
then forces escape from the causal past of every compact set, even if the connection is
unrelated to the cone structure.

## ii. Key results

* `CovariantDerivative.isFutureInextendibleOn_maximalGeodesic`
* `eventually`
* `Manifold.ConeStructure.IsGloballyHyperbolic.eventually_notMem_causalPast_of_geodesic`

## iii. Table of contents

- A. Escape of a causal geodesic at a finite endpoint

## iv. References

* `Mathlib.Topology.Order.AtTopBotIxx`
-/

/-!
## A. Escape of a causal geodesic at a finite endpoint
-/

public section

open Set Filter Manifold CovariantDerivative
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [BoundarylessManifold I M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]
  {v : TangentBundle I M} {b : ℝ}

/-- No endpoint in the manifold exists at a finite excluded upper end of affine time. -/
lemma CovariantDerivative.isFutureInextendibleOn_maximalGeodesic
    (hb : 0 < b) (he : cov.geodesicDomain v ∩ Ici 0 = Ico 0 b) :
    IsFutureInextendibleOn (cov.maximalGeodesic v) (Ico 0 b) := by
  intro p _ hp
  have hm : map ((↑) : Ico (0 : ℝ) b → ℝ) atTop = 𝓝[<] b :=
    map_coe_atTop_of_Ioo_subset Ico_subset_Iio_self fun _ _ ↦ ⟨0, hb, Ioo_subset_Ico_self⟩
  have ht : Tendsto (cov.maximalGeodesic v) (𝓝[<] b) (𝓝 p) := by
    rw [← hm, tendsto_map'_iff]
    exact hp
  have hd := cov.mem_geodesicDomain_of_tendsto_nhdsLT (v := v)
    BoundarylessManifold.isInteriorPoint
    (mem_of_superset (Ico_mem_nhdsLT hb) (he ▸ inter_subset_left)) ht
  have h : b ∈ cov.geodesicDomain v ∩ Ici 0 := ⟨hd, hb.le⟩
  rw [he] at h
  exact h.2.false

/-- At a finite excluded affine endpoint a causal geodesic in a globally hyperbolic cone
structure eventually cannot send a causal signal to any point of a given compact set. -/
lemma Manifold.ConeStructure.IsGloballyHyperbolic.eventually_notMem_causalPast_of_geodesic
    {C : ConeStructure I M} (h : C.IsGloballyHyperbolic)
    (hb : 0 < b) (he : cov.geodesicDomain v ∩ Ici 0 = Ico 0 b)
    (hγ : C.IsCausalCurveOn (cov.maximalGeodesic v) (Ico 0 b)) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ t in 𝓝[<] b, cov.maximalGeodesic v t ∉ C.causalPast K := by
  have hm : map ((↑) : Ico (0 : ℝ) b → ℝ) atTop = 𝓝[<] b :=
    map_coe_atTop_of_Ioo_subset Ico_subset_Iio_self fun _ _ ↦ ⟨0, hb, Ioo_subset_Ico_self⟩
  rw [← hm, eventually_map]
  exact h.eventually_notMem_causalPast hK hγ (isFutureInextendibleOn_maximalGeodesic hb he)
