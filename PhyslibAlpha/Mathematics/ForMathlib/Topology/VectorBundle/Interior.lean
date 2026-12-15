/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.VectorBundle.Basic

/-!
# Interiors of fibrewise cones in a vector bundle

Trivializations detect interior points of the total space of a family of cones.

## i. Overview

A point of the source of a trivialization is interior to a subset `S` of the total space iff `S`
contains the inverse images of all points near its image (`Trivialization.mem_interior_iff`).
Fibrewise scaling is continuous on the total space of a topological vector bundle, so the interior
of a subset whose fibres are stable under scaling by `c ≠ 0` has the same property; and if the
fibres of `S` are closed under addition, so are those of its interior. Hence the fibres of the
interior of a subset with convex-cone fibres are convex cones: the timelike cones of a cone
structure on a manifold.

## ii. Key results

* `Bundle.Trivialization.mem_interior_iff`: interior points in a trivialization.
* `Bundle.continuous_fiberSMul`: fibrewise scaling is continuous.
* `Bundle.mk_smul_mem_interior`, `Bundle.mk_add_mem_interior`: the fibres of the interior of a
  set with fibrewise scaling- and addition-stable fibres are stable too.

## iii. Table of contents

- A. Interiors of fibrewise cones in a vector bundle

## iv. References

* `Mathlib.Topology.VectorBundle.Basic`
-/

/-!
## A. Interiors of fibrewise cones in a vector bundle
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology

namespace Bundle

/-- A point `z` of the source of a trivialization `e` is interior to `S` iff `e.symm` maps every
point near `e z` into `S`. -/
lemma Trivialization.mem_interior_iff {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] (e : Trivialization F (π F E))
    {S : Set (TotalSpace F E)} {z : TotalSpace F E} (hz : z ∈ e.source) :
    z ∈ interior S ↔ ∀ᶠ p in 𝓝 (e z), e.toOpenPartialHomeomorph.symm p ∈ S := by
  rw [mem_interior_iff_mem_nhds, ← e.toOpenPartialHomeomorph.symm_map_nhds_eq hz]
  exact Iff.rfl

variable {R : Type*} [NontriviallyNormedField R]
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace R F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- In a linear trivialization, fibrewise scaling is scaling of the fibre coordinate. -/
lemma Trivialization.apply_mk_smul (e : Trivialization F (π F E)) [e.IsLinear R]
    {v : TotalSpace F E} (hv : v ∈ e.source) (c : R) : (e ⟨v.1, c • v.2⟩).2 = c • (e v).2 := by
  have hb : v.1 ∈ e.baseSet := e.mem_source.1 hv
  have h₁ : e.linearMapAt R v.1 (c • v.2) = (e ⟨v.1, c • v.2⟩).2 := by
    rw [e.coe_linearMapAt_of_mem hb]
  have h₂ : e.linearMapAt R v.1 v.2 = (e v).2 := by
    rw [e.coe_linearMapAt_of_mem hb]
  rw [← h₁, ← h₂, map_smul]

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle R F E]

variable (F E) in
/-- Fibrewise scaling is continuous on the total space of a vector bundle. -/
lemma continuous_fiberSMul (c : R) :
    Continuous fun v : TotalSpace F E ↦ (⟨v.1, c • v.2⟩ : TotalSpace F E) := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ (FiberBundle.continuousAt_totalSpace F _).2
    ⟨(FiberBundle.continuous_proj F E).continuousAt, ?_⟩
  have hsrc : (trivializationAt F E v₀.1).source ∈ 𝓝 v₀ :=
    (trivializationAt F E v₀.1).open_source.mem_nhds FiberBundle.mem_trivializationAt_proj_source
  refine ((continuous_const_smul c).continuousAt.comp (continuous_snd.continuousAt.comp
    ((trivializationAt F E v₀.1).toOpenPartialHomeomorph.continuousAt
      (mem_of_mem_nhds hsrc)))).congr ?_
  filter_upwards [hsrc] with v hv
  exact ((trivializationAt F E v₀.1).apply_mk_smul hv c).symm

/-- If the fibres of `S` are stable under scaling by `c ≠ 0`, so are those of its interior:
fibrewise scaling by `c` is a homeomorphism. -/
lemma mk_smul_mem_interior {S : Set (TotalSpace F E)} {c : R} (hc : c ≠ 0)
    (hS : ∀ (b : B) (v : E b), TotalSpace.mk' F b v ∈ S → TotalSpace.mk' F b (c • v) ∈ S)
    {b : B} {v : E b} (hv : TotalSpace.mk' F b v ∈ interior S) :
    TotalSpace.mk' F b (c • v) ∈ interior S := by
  have hsub : (fun w : TotalSpace F E ↦ (⟨w.1, c⁻¹ • w.2⟩ : TotalSpace F E)) ⁻¹' S ⊆ S :=
    fun w hw ↦ by simpa [smul_smul, mul_inv_cancel₀ hc] using hS _ _ hw
  refine interior_mono hsub (preimage_interior_subset_interior_preimage
    (continuous_fiberSMul F E c⁻¹) ?_)
  simpa [smul_smul, inv_mul_cancel₀ hc] using hv

include R in
/-- If the fibres of `S` are closed under addition, so are those of its interior. In a
trivialization near `b`, a point near `v + w` is a point near `v` plus the coordinate of `w`. -/
lemma mk_add_mem_interior {S : Set (TotalSpace F E)}
    (hS : ∀ (b : B) (v w : E b), TotalSpace.mk' F b v ∈ S → TotalSpace.mk' F b w ∈ S →
      TotalSpace.mk' F b (v + w) ∈ S)
    {b : B} {v w : E b} (hv : TotalSpace.mk' F b v ∈ interior S)
    (hw : TotalSpace.mk' F b w ∈ interior S) : TotalSpace.mk' F b (v + w) ∈ interior S := by
  set e := trivializationAt F E b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt F E b
  have hsrc : ∀ u : E b, TotalSpace.mk' F b u ∈ e.source := fun _ ↦ e.mem_source.2 hb
  have he : ∀ u : E b, e (TotalSpace.mk' F b u) = (b, e.linearMapAt R b u) := fun u ↦
    Prod.ext (e.coe_fst (hsrc u)) (by rw [e.coe_linearMapAt_of_mem hb])
  set a := e.linearMapAt R b w
  have hv' := (e.mem_interior_iff (hsrc v)).1 hv
  have hw' := (e.mem_interior_iff (hsrc w)).1 hw
  rw [he] at hv' hw'
  refine (e.mem_interior_iff (hsrc (v + w))).2 ?_
  rw [he, map_add]
  have h₁ : Tendsto (fun p : B × F ↦ (p.1, p.2 - a)) (𝓝 (b, e.linearMapAt R b v + a))
      (𝓝 (b, e.linearMapAt R b v)) :=
    (continuous_fst.prodMk (continuous_snd.sub continuous_const)).tendsto' _ _
      (Prod.ext rfl (add_sub_cancel_right (e.linearMapAt R b v) a))
  have h₂ : Tendsto (fun p : B × F ↦ (p.1, a)) (𝓝 (b, e.linearMapAt R b v + a)) (𝓝 (b, a)) :=
    (continuous_fst.prodMk continuous_const).tendsto _
  filter_upwards [h₁.eventually hv', h₂.eventually hw',
    (continuous_fst.tendsto _).eventually (e.open_baseSet.mem_nhds hb)] with p hp₁ hp₂ hp
  rw [← e.mk_symm hp] at hp₁ hp₂ ⊢
  have hsum : e.symm p.1 p.2 = e.symm p.1 (p.2 - a) + e.symm p.1 a := by
    rw [← e.symmₗ_apply (R := R) hp, ← e.symmₗ_apply (R := R) hp, ← e.symmₗ_apply (R := R) hp,
      ← map_add, sub_add_cancel]
  rw [hsum]
  exact hS _ _ _ hp₁ hp₂

end Bundle
