/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.HomTrace
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Ricci
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Divergence

/-!
# The Raychaudhuri identity

Let `∇` be a `C¹` connection on `TM`, torsion-free at `x`, and `X` a vector field `C²` at `x`.

## i. Overview

With `B = ∇X` and `a = ∇_X X`, commuting the two covariant derivatives of `X` gives
`(∇_X B) v = ∇_v a - B² v - R(v, X) X`, and taking the trace gives
`X (div X) = div a - tr (B²) - Ric(X, X)`. When `a` vanishes near `x`, so that the integral
curves of `X` are geodesics, this is the Raychaudhuri equation for the expansion `div X` of the
congruence. No metric is used: R is `CovariantDerivative.curvatureTensor` and Ric is
`CovariantDerivative.ricci`.

## ii. Key results

* `CovariantDerivative.hessian_self_eq_covariantDerivative_acceleration`: the identity before
  the trace.
* `CovariantDerivative.mvfderiv_divergence_self`: the Raychaudhuri identity.
* `CovariantDerivative.mvfderiv_divergence_self_of_geodesic`: the case of a geodesic vector
  field.

## iii. Table of contents

- A. The Raychaudhuri identity

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.HomTrace`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Ricci`
-/

/-!
## A. The Raychaudhuri identity
-/

public section

open Bundle FiberBundle Filter
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]
  {X : Π x : M, TangentSpace I x} {x : M}

local instance : IsManifold I (1 + 1) M := by norm_num; infer_instance

local instance : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
  norm_num
  infer_instance

/-- For a connection torsion-free at `x`, `(∇_X ∇X) v = ∇_v (∇_X X) - (∇X)² v - R(v, X) X`. -/
lemma hessian_self_eq_covariantDerivative_acceleration
    (ht : cov.torsion x = 0) (hX : CMDiffAt 2 (T% X) x) (v : TangentSpace I x) :
    cov.hessian cov X x (X x) v =
      cov (fun y ↦ cov X y (X y)) x v - cov X x (cov X x v) -
        cov.curvatureTensor x v (X x) (X x) := by
  have hreg : (1 + 1 : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)
  have hB := (cov.contMDiffAt (n := 1) hX hreg).mdifferentiableAt one_ne_zero
  have hd := hX.mdifferentiableAt (by norm_num)
  let V := extend E v
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend ..
  have h := cov.hessian_sub_hessian_eq_curvature_sub_torsion cov X hB hV hd
  rw [← cov.curvatureTensor_apply hV hd hX, ht, zero_apply,
    zero_apply, map_zero, sub_zero,
    cov.hessian_apply cov X hB hd] at h
  simp only [V, extend_apply_self] at h
  rw [← h]
  abel

/-- The **Raychaudhuri identity** `X (div X) = div (∇_X X) - tr ((∇X)²) - Ric(X, X)`, for a
connection torsion-free at `x`. -/
lemma mvfderiv_divergence_self (ht : cov.torsion x = 0) (hX : CMDiffAt 2 (T% X) x) :
    mvfderiv I (cov.divergence X) x (X x) =
      cov.divergence (fun y ↦ cov X y (X y)) x -
        LinearMap.trace ℝ _ ((cov X x).toLinearMap ^ 2) - cov.ricci x (X x) (X x) := by
  have hreg : (1 + 1 : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)
  have hB := (cov.contMDiffAt (n := 1) hX hreg).mdifferentiableAt one_ne_zero
  change mvfderiv I (fun y ↦ LinearMap.trace ℝ _ (cov X y).toLinearMap) x (X x) = _
  rw [cov.mvfderiv_trace hB, divergence_apply, ricci_apply, ← map_sub, ← map_sub]
  congr 1
  ext v
  exact cov.hessian_self_eq_covariantDerivative_acceleration ht hX v

/-- The Raychaudhuri identity for a vector field with `∇_X X = 0` near `x`:
`X (div X) = -tr ((∇X)²) - Ric(X, X)`. -/
lemma mvfderiv_divergence_self_of_geodesic (ht : cov.torsion x = 0)
    (hX : CMDiffAt 2 (T% X) x) (hgeo : ∀ᶠ y in 𝓝 x, cov X y (X y) = 0) :
    mvfderiv I (cov.divergence X) x (X x) =
      -LinearMap.trace ℝ _ ((cov X x).toLinearMap ^ 2) - cov.ricci x (X x) (X x) := by
  rw [cov.mvfderiv_divergence_self ht hX]
  have hreg : (1 + 1 : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)
  have hB := (cov.contMDiffAt (n := 1) hX hreg).mdifferentiableAt one_ne_zero
  have h := cov.divergence_congr_of_eventuallyEq
    (hB.clm_bundle_apply (hX.mdifferentiableAt (by norm_num)))
    (mdifferentiableAt_zeroSection ..) (Y := 0) hgeo
  simp [h]

end CovariantDerivative
