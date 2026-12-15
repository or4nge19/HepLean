/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Compactness.Paracompact
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.BumpFunction
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Defs

/-!
# Timelike vector fields of finite regularity

A cone structure whose timelike cones are nonempty carries a timelike vector field of every
finite regularity the manifold allows: on a Hausdorff `C^{n+1}` manifold with σ-compact components
and finite-dimensional model there is a `C^n` tangent field with values in the timelike
cones (`ConeStructure.exists_contMDiffSection_mem_timelike`).

## i. Overview

Near each point a timelike vector,
constant in a trivialization of the tangent bundle, stays timelike, because the timelike cones are
the interior of the cone bundle; a bump covering subordinate to these neighbourhoods glues them.
The sum of the nonnegative bump multiples needs no normalisation: convex cones are closed under
positive scaling and addition, and some summand is nonzero at every point.

**Implementation notes**

The smooth-atlas construction, Mathlib's `exists_contMDiffSection_forall_mem_convex_of_local`,
asks for a `C^∞` manifold, through smooth partitions of unity. Bump functions in coordinates have
the regularity of the atlas (`SmoothBumpFunction.contMDiff_of_le`), and the tangent bundle of a
`C^{n+1}` manifold is a `C^n` vector bundle, so the selection holds at finite regularity.

## ii. Key results

* `AddMemClass.finsum_mem`: finitely supported sums in sets closed under addition.
* `ConeStructure.exists_contMDiffSection_mem_timelike`: a `C^n` timelike vector field on a
  `C^{n+1}` manifold, corners included.

## iii. Table of contents

- A. Timelike vector fields of finite regularity

## iv. References

* `Mathlib.Geometry.Manifold.PartitionOfUnity`
* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
-/

/-!
## A. Timelike vector fields of finite regularity
-/

@[expose] public section

open Set Function Bundle
open scoped Manifold ContDiff Topology

/-- A set closed under addition contains a finitely supported sum of vectors that lie in it
wherever they are nonzero, when it contains `0` or one of the vectors is nonzero. A blunt convex
cone is such a set without `0`. -/
lemma AddMemClass.finsum_mem {S M ι : Type*} [AddCommMonoid M] [SetLike S M] [AddMemClass S M]
    {K : S} {g : ι → M} (hfin : (support g).Finite) (hg : ∀ i, g i ≠ 0 → g i ∈ K)
    (hne : (0 : M) ∈ K ∨ (support g).Nonempty) : ∑ᶠ i, g i ∈ K := by
  rw [finsum_eq_sum g hfin]
  rcases hfin.toFinset.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]
    refine hne.resolve_right fun ⟨i, hi⟩ ↦ ?_
    have hi' : i ∈ hfin.toFinset := hfin.mem_toFinset.2 hi
    simp [h] at hi'
  exact Finset.sum_induction_nonempty _ (· ∈ K) (fun _ _ ↦ add_mem) h
    fun i hi ↦ hg i (hfin.mem_toFinset.1 hi)

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {C : ConeStructure I M}

/-- On a finite-dimensional Hausdorff manifold with σ-compact components, nonempty
timelike cones admit a global timelike field of the regularity of the tangent bundle.
The component condition is equivalent to paracompactness in this setting. -/
lemma exists_contMDiffSection_mem_timelike [FiniteDimensional ℝ E] [T2Space M]
    {n : ℕ∞} [IsManifold I (n + 1) M]
    (hσ : ∀ x : M, IsSigmaCompact (connectedComponent x))
    (hne : haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
      ∀ x, (C.timelike.cone x : Set (TangentSpace I x)).Nonempty) :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    ∃ V : Cₛ^n⟮I; E, TangentSpace I⟯, ∀ x, V x ∈ C.timelike.cone x := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  have : IsManifold I n M := .of_le (n := n + 1) le_self_add
  have := (Manifold.paracompactSpace_iff_isSigmaCompact_connectedComponent I M).2 hσ
  choose w hw using hne
  set e : M → Trivialization E (TotalSpace.proj : TangentBundle I M → M) :=
    fun y ↦ trivializationAt E (TangentSpace I) y
  set s : M → Π z : M, TangentSpace I z := fun y z ↦ (e y).symm z (e y ⟨y, w y⟩).2
  have hs : ∀ y, ContMDiffOn I (I.prod 𝓘(ℝ, E)) n (fun z ↦ TotalSpace.mk' E z (s y z))
      (e y).baseSet := fun y ↦
    (e y).contMDiffOn_section_baseSet_iff.2 (contMDiffOn_const.congr fun z hz ↦ by
      simp only [s]
      rw [(e y).apply_mk_symm hz])
  have hy : ∀ y, y ∈ (e y).baseSet := fun y ↦ FiberBundle.mem_baseSet_trivializationAt' y
  have hU : ∀ y, {z | z ∈ (e y).baseSet ∧ s y z ∈ C.timelike.cone z} ∈ 𝓝 y := fun y ↦ by
    have hc : ContinuousAt (fun z ↦ (⟨z, s y z⟩ : TangentBundle I M)) y :=
      (hs y).continuousOn.continuousAt ((e y).open_baseSet.mem_nhds (hy y))
    have hsy : s y y = w y := (e y).symm_apply_apply_mk (hy y) (w y)
    have hint : (⟨y, s y y⟩ : TangentBundle I M) ∈ interior C.totalSet := by
      rw [hsy]
      exact hw y
    filter_upwards [hc.preimage_mem_nhds (isOpen_interior.mem_nhds hint),
      (e y).open_baseSet.mem_nhds (hy y)] with z hz hz'
    exact ⟨hz', hz⟩
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨ι, c, f, hsub, hcov, hfin⟩ :=
    refinement_of_locallyCompact_paracompact_of_nhds_basis_set isClosed_univ
      fun y _ ↦ SmoothBumpFunction.nhds_basis_support (I := I) (hU y)
  have hf (i : ι) : tsupport (f i) ⊆
      {z | z ∈ (e (c i)).baseSet ∧ s (c i) z ∈ C.timelike.cone z} := (hsub i).2
  refine ⟨⟨fun z ↦ ∑ᶠ i, f i z • s (c i) z, ContMDiff.finsum_section_of_locallyFinite
    (hfin.subset fun i z hz ↦ mem_support.2 fun h0 ↦ hz (by simp [h0]))
    fun i ↦ ContMDiffOn.smul_section_of_tsupport
      ((f i).contMDiff_of_le (n := n) (WithTop.coe_le_coe.2 le_top)).contMDiffOn
      (e (c i)).open_baseSet
      ((hf i).trans fun z hz ↦ hz.1) (hs (c i))⟩, fun z ↦ ?_⟩
  have hcone (i : ι) (hi : z ∈ support (f i)) : f i z • s (c i) z ∈ C.timelike.cone z :=
    (C.timelike.cone z).smul_mem ((f i).nonneg.lt_of_ne' hi)
      ((hf i) (subset_tsupport _ hi)).2
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (mem_univ z))
  refine AddMemClass.finsum_mem ((hfin.point_finite z).subset fun i hi ↦
    mem_support.2 fun h0 ↦ hi (by simp [h0])) (fun i hi ↦ hcone i ?_)
    (Or.inr ⟨j, fun h0 ↦ C.timelike.blunt z (h0 ▸ hcone j hj)⟩)
  exact mem_support.2 fun h0 ↦ hi (by simp [h0])

end Manifold.ConeStructure
