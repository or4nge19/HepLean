/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Sharp
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Perturbing a metric by a symmetric field of forms

A `C^n` metric `g` on a vector bundle plus a symmetric `C^n` field `h` of bilinear forms is again a
`C^n` metric wherever the sum stays nondegenerate (`Bundle.ContMDiffPseudoRiemannianMetric.add`).

## i. Overview

For a positive definite `g` with `|h(v, v)| ≤ C g(v, v)`, the sum `g + q h` is positive definite,
hence nondegenerate, for `|q| C < 1` (`Bundle.ContMDiffPseudoRiemannianMetric.add_smul_pos`). On a
compact space, a continuous family of bilinear forms on a fixed normed space is bounded by
`C ‖v‖²` (`ContinuousLinearMap.exists_abs_apply_self_le`).

* `Bundle.ContMDiffPseudoRiemannianMetric.add`: the metric `g + h`, given its nondegeneracy.

## ii. Key results

* `Bundle.ContMDiffPseudoRiemannianMetric.add_metric`: the form of the metric `g + h` is the sum
  of the forms.
* `Bundle.ContMDiffPseudoRiemannianMetric.nondegenerate_of_pos`: positive definite forms are
  nondegenerate.
* `Bundle.ContMDiffPseudoRiemannianMetric.add_smul_pos`: `g + q h` is positive definite for
  `|q| C < 1`.
* `ContinuousLinearMap.exists_abs_apply_self_le`: a continuous family `T` of bilinear forms on a
  compact space satisfies `|T x v v| ≤ C * ‖v‖ ^ 2` for some `C`.

## iii. Table of contents

- A. Perturbing a metric by a symmetric field of forms

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
-/

/-!
## A. Perturbing a metric by a symmetric field of forms
-/

public section

open scoped Manifold ContDiff

/-- A continuous family of bilinear forms on a compact space is uniformly bounded:
`|T x v v| ≤ C * ‖v‖ ^ 2`. -/
lemma ContinuousLinearMap.exists_abs_apply_self_le {X V : Type*} [TopologicalSpace X]
    [CompactSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : X → V →L[ℝ] V →L[ℝ] ℝ} (hT : Continuous T) :
    ∃ C, 0 ≤ C ∧ ∀ x v, |T x v v| ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn (f := T) isCompact_univ
    hT.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x v ↦ ?_⟩
  calc |T x v v| = ‖T x v v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖T x‖ * ‖v‖ * ‖v‖ := (T x).le_opNorm₂ v v
    _ ≤ max C 0 * ‖v‖ ^ 2 := by
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right ((hC x (Set.mem_univ x)).trans (le_max_left _ _))
        (sq_nonneg _)

open Bundle

namespace Bundle.ContMDiffPseudoRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

@[expose] public section

/-- The `C^n` metric `b ↦ g.pseudoInner b + h b`, for a symmetric `C^n` field `h` of bilinear forms
such that the sum is nondegenerate. -/
noncomputable def add
    (g : ContMDiffPseudoRiemannianMetric IB n F E)
    (h : Π b : B, E b →L[ℝ] E b →L[ℝ] ℝ) (hsymm : ∀ b v w, h b v w = h b w v)
    (hh : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (h b)))
    (hnd : ∀ b (v : E b), (∀ w, g.pseudoInner b v w + h b v w = 0) → v = 0) :
    ContMDiffPseudoRiemannianMetric IB n F E where
  pseudoInner b := g.pseudoInner b + h b
  symm b v w := by
    simp only [add_apply]
    rw [g.symm, hsymm]
  nondegenerate b v hv := hnd b v fun w ↦ by simpa using hv w
  contMDiff := g.contMDiff.add_section hh

end

variable {g : ContMDiffPseudoRiemannianMetric IB n F E} {h : Π b : B, E b →L[ℝ] E b →L[ℝ] ℝ}

@[simp]
lemma add_metric [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    (hsymm : ∀ b v w, h b v w = h b w v)
    (hh : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (h b)))
    (hnd : ∀ b (v : E b), (∀ w, g.pseudoInner b v w + h b v w = 0) → v = 0) (b : B) :
    (g.add h hsymm hh hnd).pseudoInner b = g.pseudoInner b + h b :=
  rfl

/-- A positive definite form is nondegenerate. -/
lemma nondegenerate_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {A : V →L[ℝ] V →L[ℝ] ℝ} (hA : ∀ v, v ≠ 0 → 0 < A v v) (v : V) (hv : ∀ w, A v w = 0) :
    v = 0 := by
  by_contra h0
  exact (hA v h0).ne' (hv v)

/-- A small multiple of a bounded field of forms keeps a metric positive definite: if `g` is
positive definite at `b` and `|h b v v| ≤ C * g.pseudoInner b v v`, then `g.pseudoInner b + q • h b`
is positive definite for `|q| * C < 1`. -/
lemma add_smul_pos {b : B} (hg : ∀ v : E b, v ≠ 0 → 0 < g.pseudoInner b v v) {C q : ℝ}
    (hC : ∀ v : E b, |h b v v| ≤ C * g.pseudoInner b v v) (hq : |q| * C < 1) (v : E b) (hv : v ≠
      0) :
    0 < (g.pseudoInner b + q • h b) v v := by
  have hgv := hg v hv
  have h1 : |q * h b v v| ≤ |q| * C * g.pseudoInner b v v := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC v) (abs_nonneg q)
  have h2 : -(q * h b v v) ≤ |q| * C * g.pseudoInner b v v := (neg_le_abs _).trans h1
  simp only [add_apply, smul_apply, smul_eq_mul]
  nlinarith

end Bundle.ContMDiffPseudoRiemannianMetric
