/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Flow

/-!
# Smooth dependence of the flow of a complete vector field

The flow `(t, x) ↦ φ_t x` of a complete vector field of class `C^n` (`1 ≤ n ≤ ∞`) on a Hausdorff
manifold without boundary, modelled on a Banach space, is jointly `C^n`
(`IsMComplete.contMDiff_maximalIntegralCurve`): its maximal integral curves are defined for all
time, and the maximal flow is `C^n` on its domain (`contMDiffOn_maximalIntegralCurve`).

## i. Overview

Its
time-`t` maps are `C^n` diffeomorphisms (`IsMComplete.flowDiffeomorph`) obeying the group law
`IsMComplete.maximalIntegralCurve_add`, and they preserve the generator
(`IsMComplete.mfderiv_maximalIntegralCurve_generator`).

* `IsMComplete.flowDiffeomorph`: the time-`t` flow map as a `C^n` diffeomorphism.

## ii. Key results

* `IsMComplete.contMDiff_maximalIntegralCurve`: joint smoothness of the flow.
* `IsMComplete.contMDiff_maximalIntegralCurve_apply`: every time-`t` map is `C^n`.
* `IsMComplete.mfderiv_maximalIntegralCurve_generator`: the flow preserves its generator.

## iii. Table of contents

- A. Smooth dependence of the flow of a complete vector field

## iv. References

* Serge Lang, *Differential and Riemannian Manifolds*, Springer (1995), Chapter IV, §2
  (Theorems 2.6 and 2.9).
-/

/-!
## A. Smooth dependence of the flow of a complete vector field
-/

@[expose] public section

open Set Function Filter Manifold
open scoped Manifold Topology ContDiff

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

namespace IsMComplete

variable [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] {n : ℕ∞} [IsManifold I n M]

/-- Joint smoothness of the flow of a complete `C^n` field (`1 ≤ n ≤ ∞`): `(t, x) ↦ φ_t x` is
`C^n` on `ℝ × M`. -/
lemma contMDiff_maximalIntegralCurve (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I n fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1 := by
  have h := contMDiffOn_maximalIntegralCurve hn hv
  have hD : {q : ℝ × M | q.1 ∈ maximalIntegralCurveDomain v q.2} = univ :=
    eq_univ_of_forall fun q ↦ (hc.maximalIntegralCurveDomain_eq_univ q.2 ▸ mem_univ q.1 :
      q.1 ∈ maximalIntegralCurveDomain v q.2)
  rw [hD] at h
  exact contMDiffOn_univ.1 h

/-- The time-`t` map of the flow of a complete `C^n` field (`1 ≤ n ≤ ∞`) is `C^n`. -/
lemma contMDiff_maximalIntegralCurve_apply (hc : IsMComplete v) (hn : 1 ≤ n)
    (hv : CMDiff n (T% v)) (t : ℝ) : ContMDiff I I n fun x ↦ maximalIntegralCurve v x t :=
  (hc.contMDiff_maximalIntegralCurve hn hv).comp (contMDiff_const.prodMk contMDiff_id)

/-- The time-`t` flow map of a complete `C^n` vector field (`1 ≤ n ≤ ∞`), as a `C^n`
diffeomorphism with inverse the time-`(-t)` map. -/
noncomputable def flowDiffeomorph (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v))
    (t : ℝ) : M ≃ₘ^n⟮I, I⟯ M where
  toEquiv := hc.flowEquiv (hv.of_le (by exact_mod_cast hn)) t
  contMDiff_toFun := hc.contMDiff_maximalIntegralCurve_apply hn hv t
  contMDiff_invFun := hc.contMDiff_maximalIntegralCurve_apply hn hv (-t)

@[simp] lemma flowDiffeomorph_apply (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v))
    (t : ℝ) (x : M) : hc.flowDiffeomorph hn hv t x = maximalIntegralCurve v x t := rfl

@[simp] lemma flowDiffeomorph_symm_apply (hc : IsMComplete v) (hn : 1 ≤ n)
    (hv : CMDiff n (T% v)) (t : ℝ) (x : M) :
    (hc.flowDiffeomorph hn hv t).symm x = maximalIntegralCurve v x (-t) := rfl

/-- The underlying bijection of the time-`t` diffeomorphism is the time-`t` bijection. -/
@[simp] lemma toEquiv_flowDiffeomorph (hc : IsMComplete v) (hn : 1 ≤ n)
    (hv : CMDiff n (T% v)) (t : ℝ) :
    (hc.flowDiffeomorph hn hv t).toEquiv = hc.flowEquiv (hv.of_le (by exact_mod_cast hn)) t :=
  rfl

@[simp] lemma flowDiffeomorph_zero (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v)) :
    hc.flowDiffeomorph hn hv 0 = Diffeomorph.refl I M n :=
  Diffeomorph.ext (maximalIntegralCurve_zero v)

/-- The group law `φ_{s + t} = φ_s ∘ φ_t` for the time-`t` diffeomorphisms. -/
lemma flowDiffeomorph_add (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v)) (s t : ℝ) :
    hc.flowDiffeomorph hn hv (s + t) =
      (hc.flowDiffeomorph hn hv t).trans (hc.flowDiffeomorph hn hv s) :=
  Diffeomorph.ext (hc.maximalIntegralCurve_add (hv.of_le (by exact_mod_cast hn)) s t)

/-- The flow preserves its own generator: the derivative of `φ_s` at `x` maps `v x` to
`v (φ_s x)`. Both sides are the `t`-derivative at `0` of the shifted orbit `t ↦ φ_{t + s} x`, once
as an integral curve and once by the chain rule through the group law. -/
lemma mfderiv_maximalIntegralCurve_generator (hc : IsMComplete v) (hn : 1 ≤ n)
    (hv : CMDiff n (T% v)) (s : ℝ) (x : M) :
    mfderiv I I (fun y ↦ maximalIntegralCurve v y s) x (v x) = v (maximalIntegralCurve v x s) := by
  have hv1 : CMDiff 1 (T% v) := hv.of_le (by exact_mod_cast hn)
  have hγ := hc.isMIntegralCurve_maximalIntegralCurve hv1 x
  have hne : ((n : ℕ∞ω)) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn).ne'
  have hδ := (hγ.comp_add s) 0
  have hdiff : MDifferentiableAt I I (fun y ↦ maximalIntegralCurve v y s)
      (maximalIntegralCurve v x 0) :=
    (hc.contMDiff_maximalIntegralCurve_apply hn hv s _).mdifferentiableAt hne
  have hcomp := hdiff.hasMFDerivAt.comp 0 (hγ 0)
  have hfun : maximalIntegralCurve v x ∘ (· + s) =
      (fun y ↦ maximalIntegralCurve v y s) ∘ maximalIntegralCurve v x :=
    funext fun t ↦ by rw [comp_apply, comp_apply, add_comm, hc.maximalIntegralCurve_add hv1 s t x]
  rw [hfun] at hδ
  have happ := DFunLike.congr_fun (hasMFDerivAt_unique hδ hcomp) (1 : ℝ)
  rw [← maximalIntegralCurve_zero v x]
  have hG : ((1 : ℝ →L[ℝ] ℝ).smulRight (v (maximalIntegralCurve v x 0))) 1 =
      v (maximalIntegralCurve v x 0) := by
    simp
  calc (mfderiv I I (fun y ↦ maximalIntegralCurve v y s) (maximalIntegralCurve v x 0))
        (v (maximalIntegralCurve v x 0))
      = (mfderiv I I (fun y ↦ maximalIntegralCurve v y s) (maximalIntegralCurve v x 0))
          (((1 : ℝ →L[ℝ] ℝ).smulRight (v (maximalIntegralCurve v x 0))) 1) := by rw [hG]
    _ = ((1 : ℝ →L[ℝ] ℝ).smulRight
          (v (maximalIntegralCurve v (maximalIntegralCurve v x 0) s))) 1 := happ.symm
    _ = v (maximalIntegralCurve v (maximalIntegralCurve v x 0) s) := by simp

end IsMComplete
