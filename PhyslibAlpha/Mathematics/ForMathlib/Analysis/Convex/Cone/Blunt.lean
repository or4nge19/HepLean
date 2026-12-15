/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Functionals positive on a blunt cone

Let `C` be a convex cone in a real normed space that does not contain `0` (a blunt cone) and that
becomes closed once `0` is added, such as a future causal cone of a closed cone structure.

## i. Overview

Every
vector outside `insert 0 C` is made negative by a continuous functional that is nonnegative on `C`
(Hahn–Banach). In finite dimension there is a continuous functional strictly positive on `C`, and
every vector outside `insert 0 C` is made negative by such a functional: `insert 0 C` is the
intersection of the half-spaces `{l ≥ 0}` of the functionals `l` strictly positive on `C`.

## ii. Key results

* `ConvexCone.insertZero` adjoins the origin as a pointed cone.
* `ConvexCone.convex_insert_zero` gives convexity of its carrier.
* `ConvexCone.exists_nonneg_and_neg_of_notMem`: separation from `insert 0 C`.
* `ConvexCone.exists_pos`: a functional strictly positive on a blunt cone, in finite dimension.
* `ConvexCone.exists_mul_norm_le_of_pos`: such a functional is bounded below by a positive
  multiple of the norm on the cone.
* `ConvexCone.exists_pos_and_neg_of_notMem`: separation by a functional strictly positive on the
  cone, in finite dimension.

## iii. Table of contents

- A. Functionals positive on a blunt cone

## iv. References

* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) 1930001, arXiv:1709.06494, Section 2.1 (closed sharp cones and their dual cones).
-/

/-!
## A. Functionals positive on a blunt cone
-/

public section

open Set

namespace ConvexCone

section InsertZero

variable {R E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid E] [Module R E] (C : ConvexCone R E)

/-- The pointed cone obtained by adjoining the origin to a convex cone. -/
@[expose] def insertZero : PointedCone R E :=
  let D : ConvexCone R E :=
    { carrier := insert (0 : E) (C : Set E)
      smul_mem' := by
        rintro a ha x (rfl | hx)
        · simp
        · exact Or.inr (C.smul_mem ha hx)
      add_mem' := by
        rintro x (rfl | hx) y hy
        · rwa [zero_add]
        rcases hy with rfl | hy
        · exact Or.inr (by rwa [add_zero])
        · exact Or.inr (C.add_mem hx hy) }
  D.toPointedCone (mem_insert _ _)

/-- The carrier of the pointed cone is obtained by inserting zero. -/
@[simp, norm_cast]
lemma coe_insertZero : (C.insertZero : Set E) = insert (0 : E) (C : Set E) := rfl

/-- A convex cone with `0` added is convex. -/
lemma convex_insert_zero : Convex R (insert (0 : E) (C : Set E)) :=
  C.insertZero.convex

end InsertZero

section Separation

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (C : ConvexCone ℝ E)

/-- A vector outside `insert 0 C`, a closed set, is made negative by a continuous functional
nonnegative on `C`. -/
lemma exists_nonneg_and_neg_of_notMem (hC : IsClosed (insert (0 : E) (C : Set E))) {v : E}
    (hv : v ∉ insert (0 : E) (C : Set E)) :
    ∃ μ : StrongDual ℝ E, (∀ a ∈ C, 0 ≤ μ a) ∧ μ v < 0 := by
  let D : ProperCone ℝ E := ⟨C.insertZero, hC⟩
  obtain ⟨μ, hμ, hμv⟩ := D.hyperplane_separation_point (x₀ := v) hv
  exact ⟨μ, fun a ha ↦ hμ a (mem_insert_of_mem _ ha), hμv⟩

end Separation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ConvexCone ℝ E)
  [FiniteDimensional ℝ E]

/-- In finite dimension the unit vectors of a cone that is closed with `0` added form a compact
set. -/
lemma isCompact_inter_sphere (hC : IsClosed (insert (0 : E) (C : Set E))) :
    IsCompact ((C : Set E) ∩ Metric.sphere 0 1) := by
  have h : (C : Set E) ∩ Metric.sphere 0 1 = insert (0 : E) (C : Set E) ∩ Metric.sphere 0 1 := by
    ext v
    refine ⟨fun h ↦ ⟨Or.inr h.1, h.2⟩, fun h ↦ ⟨h.1.resolve_left ?_, h.2⟩⟩
    rintro rfl
    simpa using h.2
  rw [h]
  exact (isCompact_sphere 0 1).inter_left hC

/-- In finite dimension a functional strictly positive on a cone that is closed with `0` added is
bounded below on it by a positive multiple of the norm. -/
lemma exists_mul_norm_le_of_pos (hC : IsClosed (insert (0 : E) (C : Set E)))
    {l : StrongDual ℝ E} (hl : ∀ v ∈ C, 0 < l v) : ∃ c > 0, ∀ v ∈ C, c * ‖v‖ ≤ l v := by
  have hunit : ∀ v ∈ C, ‖v‖⁻¹ • v ∈ (C : Set E) ∩ Metric.sphere 0 1 ∧ 0 < ‖v‖ := by
    intro v hv
    have hn : 0 < ‖v‖ := norm_pos_iff.2 fun h ↦ (hl v hv).ne' (by simp [h])
    exact ⟨⟨C.smul_mem (inv_pos.2 hn) hv, by simp [norm_smul, hn.ne']⟩, hn⟩
  rcases ((C : Set E) ∩ Metric.sphere 0 1).eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun v hv ↦ ?_⟩
    have h := (hunit v hv).1
    rw [hS] at h
    exact absurd h (notMem_empty _)
  obtain ⟨w₀, hw₀, hmin⟩ := (C.isCompact_inter_sphere hC).exists_isMinOn hS
    l.continuous.continuousOn
  refine ⟨l w₀, hl w₀ hw₀.1, fun v hv ↦ ?_⟩
  obtain ⟨hu, hn⟩ := hunit v hv
  have h := isMinOn_iff.1 hmin _ hu
  rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ hn] at h
  linarith

/-- In finite dimension a blunt convex cone that is closed with `0` added carries a continuous
functional strictly positive on it. The unit vectors of the cone form a compact set, each of them
is made positive by a functional nonnegative on the cone, and finitely many suffice. -/
lemma exists_pos (hb : C.Blunt) (hC : IsClosed (insert (0 : E) (C : Set E))) :
    ∃ ω : StrongDual ℝ E, ∀ v ∈ C, 0 < ω v := by
  have hS := C.isCompact_inter_sphere hC
  have key : ∀ w ∈ (C : Set E) ∩ Metric.sphere 0 1,
      ∃ μ : StrongDual ℝ E, (∀ a ∈ C, 0 ≤ μ a) ∧ 0 < μ w := by
    intro w hw
    have hnw : -w ∉ insert (0 : E) (C : Set E) := by
      rintro (h | h)
      · have h1 : ‖w‖ = 1 := by simpa using hw.2
        rw [neg_eq_zero.1 h, norm_zero] at h1
        exact zero_ne_one h1
      · exact hb (by simpa using C.add_mem hw.1 h)
    obtain ⟨μ, hμ, hμw⟩ := C.exists_nonneg_and_neg_of_notMem hC hnw
    exact ⟨μ, hμ, by simpa using hμw⟩
  choose! μ hμ hμw using key
  obtain ⟨t, htS, hcover⟩ := hS.elim_nhds_subcover (fun w ↦ {v | 0 < μ w v})
    fun w hw ↦ (isOpen_lt continuous_const (μ w).continuous).mem_nhds (hμw w hw)
  refine ⟨∑ w ∈ t, μ w, fun v hv ↦ ?_⟩
  have hv0 : v ≠ 0 := fun h ↦ hb (h ▸ hv)
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hu : ‖v‖⁻¹ • v ∈ (C : Set E) ∩ Metric.sphere 0 1 :=
    ⟨C.smul_mem (inv_pos.2 hn) hv, by simp [norm_smul, hn.ne']⟩
  obtain ⟨w, hwt, hw⟩ := mem_iUnion₂.1 (hcover hu)
  have hsum : (∑ w ∈ t, μ w) v = ∑ w ∈ t, μ w v := by simp
  rw [hsum]
  refine Finset.sum_pos' (fun i hi ↦ hμ i (htS i hi) v hv) ⟨w, hwt, ?_⟩
  have hw' : 0 < ‖v‖⁻¹ * μ w v := by simpa using hw
  exact pos_of_mul_pos_right hw' (inv_pos.2 hn).le

/-- In finite dimension a vector outside `insert 0 C`, for a blunt cone `C` closed with `0` added,
is made negative by a continuous functional strictly positive on `C`. -/
lemma exists_pos_and_neg_of_notMem (hb : C.Blunt) (hC : IsClosed (insert (0 : E) (C : Set E)))
    {v : E} (hv : v ∉ insert (0 : E) (C : Set E)) :
    ∃ l : StrongDual ℝ E, (∀ a ∈ C, 0 < l a) ∧ l v < 0 := by
  obtain ⟨μ, hμ, hμv⟩ := C.exists_nonneg_and_neg_of_notMem hC hv
  obtain ⟨ω, hω⟩ := C.exists_pos hb hC
  have hε : 0 < -μ v / (|ω v| + 1) := div_pos (neg_pos.2 hμv) (by positivity)
  refine ⟨μ + (-μ v / (|ω v| + 1)) • ω, fun a ha ↦ ?_, ?_⟩
  · have happ : (μ + (-μ v / (|ω v| + 1)) • ω) a = μ a + (-μ v / (|ω v| + 1)) * ω a := by simp
    rw [happ]
    exact add_pos_of_nonneg_of_pos (hμ a ha) (mul_pos hε (hω a ha))
  · have h1 : (-μ v / (|ω v| + 1)) * ω v ≤ (-μ v / (|ω v| + 1)) * |ω v| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
    have h2 : (-μ v / (|ω v| + 1)) * |ω v| < -μ v := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg (ω v)]
    have happ : (μ + (-μ v / (|ω v| + 1)) • ω) v = μ v + (-μ v / (|ω v| + 1)) * ω v := by simp
    rw [happ]
    linarith

end ConvexCone
