/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Maximal
public import Mathlib.Dynamics.Flow

/-!
# The flow of a complete vector field

A vector field `v` on a manifold `M` is *complete* (`IsMComplete v`) when through every point
there passes an integral curve defined for all time.

## i. Overview

For a `C¹` field on a Hausdorff manifold,
boundary and corners allowed, the maximal integral curves `t ↦ maximalIntegralCurve v x t` of a
complete field are then an additive action of `ℝ` on `M` (`IsMComplete.addAction`): each time-`t`
map is a bijection with inverse the time-`(-t)` map, and an orbit that revisits a point is
periodic. On a manifold modelled on a Banach space they are Mathlib's continuous flow
`IsMComplete.toFlow`, corners allowed.

* `IsMComplete.addAction`: the maximal flow of a complete field as an `AddAction ℝ M`.
* `IsMComplete.flowEquiv`, `IsMComplete.flowHom`: the time-`t` bijection and the permutation
  representation, read off from `IsMComplete.addAction`.
* `IsMComplete.toFlow`: the maximal flow of a complete field as Mathlib's `Flow ℝ M`.

**Implementation notes**

The maximal integral curve involves no choice once integral curves are unique, which holds for a
`C¹` field on a Hausdorff manifold with corners (`isMIntegralCurveOn_eqOn_of_contMDiffAt`); so the
group law, the action and periodicity hold with corners, where Mathlib's
`IsMIntegralCurve.periodic_of_eq` asks for no boundary. `IsMComplete.toFlow` needs joint
continuity of the flow (`continuousOn_maximalIntegralCurve`), which holds with corners for fields
tangent to the boundary; completeness forces tangency
(`Manifold.isTangentToBoundary_of_isMComplete`). That continuity is proved on Banach manifolds
only, so `IsMComplete.addAction`, `IsMComplete.flowEquiv` and `IsMComplete.flowHom` give the
algebraic flow without `CompleteSpace E`; on a Banach manifold they are the readouts of
`IsMComplete.toFlow` (`IsMComplete.toFlow_toAddAction`,
`IsMComplete.toEquiv_toHomeomorph_toFlow`).

## ii. Key results

* `maximalIntegralCurve_eq_of_isMIntegralCurve`: the maximal integral curve agrees with every
  global integral curve through the base point.
* `IsMComplete.maximalIntegralCurve_add`: the group law `φ_{s + t} = φ_s ∘ φ_t`.
* `IsMComplete.forall_maximalIntegralCurve_eq_self_iff`: the fixed points of the flow are the
  zeros of `v`.
* `IsMComplete.periodic_maximalIntegralCurve_of_eq`: an orbit that revisits a point is periodic.
* `IsMComplete.toFlow_neg`: the flow of `-v` is the reversed flow.
* `exist_isMIntegralCurve_of_compactSpace`, `exist_global_flow_of_compactSpace`: fields on compact
  manifolds are complete, with the statements of Mathlib PR #26395.

## iii. Table of contents

- A. The flow of a complete vector field

## iv. References

* [J. M. Lee, *Introduction to Smooth Manifolds*][lee2012]
* Serge Lang, *Differential and Riemannian Manifolds*, Springer (1995), Chapter IV, §2.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, §16 A (the phase flow).
-/

/-!
## A. The flow of a complete vector field
-/

@[expose] public noncomputable section

open Set Function Manifold
open scoped Manifold Topology

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x}

/-- A constant curve is an integral curve of `v` exactly when its value is a zero of `v`; the
reverse direction is `isMIntegralCurve_const`. -/
lemma isMIntegralCurve_const_iff {x₀ : M} :
    IsMIntegralCurve (fun _ : ℝ ↦ x₀) v ↔ v x₀ = 0 := by
  refine ⟨fun h => ?_, isMIntegralCurve_const⟩
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ)) I (fun _ : ℝ ↦ x₀) 0 0 := hasMFDerivAt_const ..
  have he : ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((fun _ : ℝ ↦ x₀) 0))) = 0 :=
    (h 0).mfderiv.symm.trans h2.mfderiv
  simpa using congrArg (fun L => L (1 : ℝ)) he

section Unique

variable [IsManifold I 1 M] [T2Space M]

/-- The maximal integral curve agrees with every global integral curve through the base point. -/
lemma maximalIntegralCurve_eq_of_isMIntegralCurve (hv : CMDiff 1 (T% v)) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ v) {x : M} (h0 : γ 0 = x) (t : ℝ) :
    maximalIntegralCurve v x t = γ t :=
  (eqOn_maximalIntegralCurve hv isPreconnected_univ (mem_univ 0) h0
    (hγ.isMIntegralCurveOn _)).2 (mem_univ t)

namespace IsMComplete

/-- Each maximal integral curve of a complete field is a global integral curve. -/
lemma isMIntegralCurve_maximalIntegralCurve (hc : IsMComplete v) (hv : CMDiff 1 (T% v))
    (x : M) : IsMIntegralCurve (maximalIntegralCurve v x) v :=
  isMIntegralCurve_iff_isMIntegralCurveOn.2
    (hc.maximalIntegralCurveDomain_eq_univ x ▸ isMIntegralCurveOn_maximalIntegralCurve hv x)

/-- The fixed points of the flow of a complete field are exactly the zeros of `v`. -/
lemma forall_maximalIntegralCurve_eq_self_iff (hc : IsMComplete v) (hv : CMDiff 1 (T% v))
    {x₀ : M} : (∀ t, maximalIntegralCurve v x₀ t = x₀) ↔ v x₀ = 0 := by
  refine ⟨fun h ↦ isMIntegralCurve_const_iff.1 ?_, fun h t ↦ ?_⟩
  · exact (funext h : maximalIntegralCurve v x₀ = fun _ ↦ x₀) ▸
      hc.isMIntegralCurve_maximalIntegralCurve hv x₀
  · exact maximalIntegralCurve_eq_of_isMIntegralCurve hv (isMIntegralCurve_const_iff.2 h) rfl t

/-- A zero of `v` is fixed by every time-`t` map. -/
lemma maximalIntegralCurve_eq_self_of_eq_zero (hc : IsMComplete v) (hv : CMDiff 1 (T% v))
    {x₀ : M} (h : v x₀ = 0) (t : ℝ) : maximalIntegralCurve v x₀ t = x₀ :=
  (hc.forall_maximalIntegralCurve_eq_self_iff hv).2 h t

/-- The group law of the flow of a complete field, `φ_{s + t} = φ_s ∘ φ_t`, pointwise. -/
lemma maximalIntegralCurve_add (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) (s t : ℝ) (x : M) :
    maximalIntegralCurve v x (s + t) = maximalIntegralCurve v (maximalIntegralCurve v x t) s := by
  rw [add_comm, (_root_.maximalIntegralCurve_add hv
    (hc.maximalIntegralCurveDomain_eq_univ x ▸ mem_univ t)
    (hc.maximalIntegralCurveDomain_eq_univ _ ▸ mem_univ s)).2]

/-- The time-`(-t)` map is a left inverse of the time-`t` map. -/
lemma maximalIntegralCurve_neg_left (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) (t : ℝ)
    (x : M) : maximalIntegralCurve v (maximalIntegralCurve v x t) (-t) = x := by
  rw [← hc.maximalIntegralCurve_add hv, neg_add_cancel, maximalIntegralCurve_zero]

/-- The time-`(-t)` map is a right inverse of the time-`t` map. -/
lemma maximalIntegralCurve_neg_right (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) (t : ℝ)
    (x : M) : maximalIntegralCurve v (maximalIntegralCurve v x (-t)) t = x := by
  rw [← hc.maximalIntegralCurve_add hv, add_neg_cancel, maximalIntegralCurve_zero]

/-- The flow of a complete `C¹` field as an additive action of `ℝ` on `M`, corners allowed. It is
a definition rather than an instance, as `Flow.toAddAction` is, since it depends on `hc` and
`hv`. -/
@[implicit_reducible]
def addAction (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) : AddAction ℝ M where
  vadd t x := maximalIntegralCurve v x t
  add_vadd s t x := hc.maximalIntegralCurve_add hv s t x
  zero_vadd := maximalIntegralCurve_zero v

/-- The time-`t` flow as a bijection `M ≃ M`, read off from the additive action
(`AddAction.toPerm`); its inverse is the time-`(-t)` flow. -/
def flowEquiv (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) (t : ℝ) : M ≃ M :=
  letI := hc.addAction hv
  AddAction.toPerm t

@[simp] lemma flowEquiv_apply (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) (t : ℝ) (x : M) :
    hc.flowEquiv hv t x = maximalIntegralCurve v x t := rfl

@[simp] lemma flowEquiv_symm_apply (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) (t : ℝ)
    (x : M) : (hc.flowEquiv hv t).symm x = maximalIntegralCurve v x (-t) := rfl

/-- The inverse of the time-`t` map is the time-`(-t)` map. -/
lemma flowEquiv_neg (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) (t : ℝ) :
    hc.flowEquiv hv (-t) = (hc.flowEquiv hv t).symm :=
  Equiv.ext fun _ ↦ rfl

@[simp] lemma flowEquiv_zero (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) :
    hc.flowEquiv hv 0 = Equiv.refl M :=
  Equiv.ext (maximalIntegralCurve_zero v)

/-- The group law `φ_{s + t} = φ_s ∘ φ_t` for the time-`t` bijections. -/
lemma flowEquiv_add (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) (s t : ℝ) :
    hc.flowEquiv hv (s + t) = (hc.flowEquiv hv t).trans (hc.flowEquiv hv s) :=
  Equiv.ext (hc.maximalIntegralCurve_add hv s t)

/-- The permutation representation of the flow, the additive hom
`ℝ →+ Additive (Equiv.Perm M)` attached to the action (`AddAction.toPermHom`). -/
def flowHom (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) : ℝ →+ Additive (Equiv.Perm M) :=
  letI := hc.addAction hv
  AddAction.toPermHom ℝ M

@[simp] lemma flowHom_apply (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) (t : ℝ) (x : M) :
    hc.flowHom hv (Multiplicative.ofAdd t) x = maximalIntegralCurve v x t := rfl

/-- If the orbit of `x` revisits a point, it is periodic, corners allowed. Beats Mathlib's
`IsMIntegralCurve.periodic_of_eq` (no boundary) by allowing the boundary. -/
lemma periodic_maximalIntegralCurve_of_eq (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) {x : M}
    {a b : ℝ} (h : maximalIntegralCurve v x a = maximalIntegralCurve v x b) :
    Function.Periodic (maximalIntegralCurve v x) (a - b) := fun t ↦ by
  have hγ := hc.isMIntegralCurve_maximalIntegralCurve hv x
  exact isMIntegralCurveOn_eqOn_of_contMDiffAt isPreconnected_univ (mem_univ b)
    (fun _ _ ↦ hv _) ((hγ.comp_add (a - b)).isMIntegralCurveOn univ) (hγ.isMIntegralCurveOn univ)
    (by simpa only [comp_apply, add_sub_cancel] using h) (mem_univ t)

/-- If the orbit of `x` returns to `x` at time `S`, it is periodic with period `S`. -/
lemma periodic_maximalIntegralCurve_of_eq_self (hc : IsMComplete v) (hv : CMDiff 1 (T% v))
    {x : M} {S : ℝ} (h : maximalIntegralCurve v x S = x) :
    Function.Periodic (maximalIntegralCurve v x) S := by
  have h0 : maximalIntegralCurve v x S = maximalIntegralCurve v x 0 := by
    rw [maximalIntegralCurve_zero, h]
  simpa using hc.periodic_maximalIntegralCurve_of_eq hv h0

/-- The maximal flow of a complete `C¹` field on a Hausdorff Banach manifold with corners, as
Mathlib's continuous flow `Flow ℝ M`. Completeness forces tangency to the boundary
(`Manifold.isTangentToBoundary_of_isMComplete`), which gives continuity
(`continuousOn_maximalIntegralCurve`). TauCeti's `globalFlow`, which asks for no boundary, is the
boundaryless instance. -/
def toFlow [CompleteSpace E] (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) : Flow ℝ M where
  toFun t x := maximalIntegralCurve v x t
  cont' := by
    have h := continuousOn_maximalIntegralCurve hv (isTangentToBoundary_of_isMComplete hv hc)
    have hD : {q : ℝ × M | q.1 ∈ maximalIntegralCurveDomain v q.2} = univ :=
      eq_univ_of_forall fun q ↦ (hc.maximalIntegralCurveDomain_eq_univ q.2 ▸ mem_univ q.1 :
        q.1 ∈ maximalIntegralCurveDomain v q.2)
    rw [hD] at h
    exact continuousOn_univ.1 h
  map_add' := hc.maximalIntegralCurve_add hv
  map_zero' := maximalIntegralCurve_zero v

@[simp] lemma toFlow_apply [CompleteSpace E] (hc : IsMComplete v) (hv : CMDiff 1 (T% v))
    (t : ℝ) (x : M) : hc.toFlow hv t x = maximalIntegralCurve v x t := rfl

/-- The additive action of the flow is `IsMComplete.addAction`. -/
lemma toFlow_toAddAction [CompleteSpace E] (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) :
    (hc.toFlow hv).toAddAction = hc.addAction hv :=
  rfl

/-- The time-`t` homeomorphism of the flow is the time-`t` bijection `IsMComplete.flowEquiv`. -/
lemma toEquiv_toHomeomorph_toFlow [CompleteSpace E] (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v)) (t : ℝ) :
    ((hc.toFlow hv).toHomeomorph t).toEquiv = hc.flowEquiv hv t :=
  rfl

/-- **The reversed flow is the flow of `-v`.** -/
lemma toFlow_neg [CompleteSpace E] (hc : IsMComplete v) (hv : CMDiff 1 (T% v)) :
    hc.neg.toFlow hv.neg_section = (hc.toFlow hv).reverse :=
  Flow.ext fun t x ↦ maximalIntegralCurve_neg hv x t

end IsMComplete

/-- A `C¹` field on a compact Hausdorff Banach manifold without boundary has a global integral
curve through every point: the statement of Mathlib PR #26395, here the compact case of
`isMComplete_of_hasCompactSupport`. -/
lemma exist_isMIntegralCurve_of_compactSpace [CompleteSpace E] [BoundarylessManifold I M]
    [CompactSpace M] (hv : CMDiff 1 (T% v)) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
  isMComplete_of_hasCompactSupport hv (isTangentToBoundary_of_boundaryless v) isCompact_univ
    (fun y hy ↦ absurd (mem_univ y) hy) x

/-- A `C¹` field on a compact Hausdorff Banach manifold without boundary has a global flow: the
statement of Mathlib PR #26395, whose flow is here the maximal integral curve. -/
lemma exist_global_flow_of_compactSpace [CompleteSpace E] [BoundarylessManifold I M]
    [CompactSpace M] (hv : CMDiff 1 (T% v)) :
    ∃ γ : ℝ → M → M, ∀ x, γ 0 x = x ∧ IsMIntegralCurve (γ · x) v :=
  ⟨fun t x ↦ maximalIntegralCurve v x t, fun x ↦ ⟨maximalIntegralCurve_zero v x,
    IsMComplete.isMIntegralCurve_maximalIntegralCurve
      (exist_isMIntegralCurve_of_compactSpace hv) hv x⟩⟩

end Unique
