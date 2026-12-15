/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Pointwise tensoriality without bundle smoothness

The preferred trivialization of a vector bundle is a differentiable coordinate system at its
centre even when the bundle is only continuous.

## i. Overview

Expanding a section in its frame shows that, over a
complete field and on a finite-rank bundle, an operation satisfying `TensorialAt` depends only on
the value at the point of a section differentiable there. Unlike `TensorialAt.pointwise`, this
asks no smoothness of the bundle; the model of the base need not be finite-dimensional either.

## ii. Key results

* `eq_zero_of_finiteDimensional_fibre`
* `pointwise_of_finiteDimensional_fibre`

## iii. Table of contents

- A. Pointwise tensoriality without bundle smoothness

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.Tensoriality`
* `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`
-/

/-!
## A. Pointwise tensoriality without bundle smoothness
-/

public section

open Bundle Set Module
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {A : Type*} [AddCommGroup A] [Module 𝕜 A]

namespace TensorialAt

/-- Over a finite-dimensional fibre, an operation tensorial at `x` vanishes on a section
differentiable at `x` that vanishes at `x`, with no smoothness of the bundle: expand the section in
the frame of the preferred trivialization at `x`. -/
lemma eq_zero_of_finiteDimensional_fibre [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {Φ : (Π x : M, V x) → A} {x : M} (hΦ : TensorialAt I F Φ x) {τ : Π x : M, V x}
    (hτ : MDiffAt (T% τ) x) (hτx : τ x = 0) : Φ τ = 0 := by
  have hx := FiberBundle.mem_baseSet_trivializationAt F V x
  have ha (i : Fin (finrank 𝕜 F)) : MDiffAt (fun y => (finBasis 𝕜 F).equivFun
      ((trivializationAt F V x) ⟨y, τ y⟩).2 i) x :=
    (ContinuousLinearMap.proj i ∘L
      (finBasis 𝕜 F).equivFun.toContinuousLinearEquiv.toContinuousLinearMap).mdifferentiableAt.comp
      x ((mdifferentiableAt_section I τ).1 hτ)
  have hs (i : Fin (finrank 𝕜 F)) :
      MDiffAt (T% fun y => (trivializationAt F V x).symmL 𝕜 y (finBasis 𝕜 F i)) x := by
    refine (mdifferentiableAt_section _ _).2 ((mdifferentiableAt_const :
      MDifferentiableAt I 𝓘(𝕜, F) (fun _ : M => finBasis 𝕜 F i) x).congr_of_eventuallyEq ?_)
    filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds hx] with y hy
    rw [(trivializationAt F V x).symmL_apply hy, (trivializationAt F V x).apply_mk_symm hy]
  refine (hΦ.local hτ (MDifferentiableAt.sum_section (s := Finset.univ) fun i _ =>
    (ha i).smul_section (hs i)) ?_).trans ((hΦ.sum _ fun i _ => (ha i).smul_section (hs i)).trans
      (Finset.sum_eq_zero fun i _ => (hΦ.smul (ha i) (hs i)).trans ?_))
  · filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds hx] with y hy
    calc τ y = (trivializationAt F V x).symmL 𝕜 y ((trivializationAt F V x) ⟨y, τ y⟩).2 := by
          rw [(trivializationAt F V x).symmL_apply hy,
            (trivializationAt F V x).symm_apply_apply_mk hy]
      _ = _ := by
          conv_lhs => rw [← (finBasis 𝕜 F).sum_equivFun ((trivializationAt F V x) ⟨y, τ y⟩).2]
          simp only [map_sum, map_smul, Pi.smul_apply']
  · rw [hτx, ((trivializationAt F V x).linear 𝕜 hx).map_zero, map_zero, Pi.zero_apply, zero_smul]

/-- A tensorial operation on a finite-rank continuous bundle depends only on the value of a
section differentiable at the point. No smooth bundle atlas is required. -/
lemma pointwise_of_finiteDimensional_fibre [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {Φ : (Π x : M, V x) → A} {x : M} (hΦ : TensorialAt I F Φ x) {σ σ' : Π x : M, V x}
    (hσ : MDiffAt (T% σ) x) (hσ' : MDiffAt (T% σ') x) (hσσ' : σ x = σ' x) :
    Φ σ = Φ σ' := by
  rw [← add_sub_cancel σ' σ, hΦ.add hσ' (mdifferentiableAt_sub_section hσ hσ'),
    hΦ.eq_zero_of_finiteDimensional_fibre (mdifferentiableAt_sub_section hσ hσ')
      (by rw [Pi.sub_apply, hσσ', sub_self]), add_zero]

end TensorialAt
