/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.OpticalFunction
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.RoughLaplacian

/-!
# Weitzenböck identity for gradient fields

For a vector field with self-adjoint covariant derivative the metric transpose moves the
second slot of the Hessian onto a test vector.

## i. Overview

Commuting the two differentiations then
produces Ricci curvature. The calculation uses self-adjointness near the evaluation point
and vanishing torsion only at that point.

## ii. Key results

* `CovariantDerivative.IsPseudoMetricCompatible.inner_roughLaplacian_of_symmetric` gives the
  identity paired with an arbitrary vector, including for fields without a global potential.
* `PseudoRiemannian.roughLaplacian_gradient` gives the commutator of the gradient and the
  Laplacian in every signature.

## iii. Table of contents

- A. Weitzenböck identity for gradient fields

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.OpticalFunction`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.RoughLaplacian`
-/

/-!
## A. Weitzenböck identity for gradient fields
-/

open Bundle FiberBundle Filter Module PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff Topology

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

namespace CovariantDerivative.IsPseudoMetricCompatible

variable [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {x : M}

variable {X : Π y, TangentSpace I y} (hm : cov.IsPseudoMetricCompatible)
  (hX : CMDiffAt 2 (T% X) x)
  (hs : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
    pseudoInner ℝ (cov X y v) w = pseudoInner ℝ (cov X y w) v)

include hm hX hs

/-- Differentiating a symmetric first derivative preserves symmetry in its last two slots. -/
lemma inner_hessian_symmetric (u v w : TangentSpace I x) :
    pseudoInner ℝ (cov.hessian cov X x u v) w = pseudoInner ℝ (cov.hessian cov X x u w) v := by
  have hv := mdifferentiableAt_extend I E v
  have hw := mdifferentiableAt_extend I E w
  have hd := cov.mdifferentiableAt_covariantDerivative hX
  have he : (fun y ↦ pseudoInner ℝ (cov X y (extend E v y)) (extend E w y)) =ᶠ[𝓝 x]
      fun y ↦ pseudoInner ℝ (cov X y (extend E w y)) (extend E v y) :=
    hs.mono fun _ hy ↦ hy _ _
  have hl := hm.mvfderiv_inner_eq (extend E u) (cov.mdifferentiableAt_apply hX hv) hw
  have hr := hm.mvfderiv_inner_eq (extend E u) (cov.mdifferentiableAt_apply hX hw) hv
  rw [he.mvfderiv_eq, hr] at hl
  simp only [extend_apply_self] at hl
  rw [hs.self_of_nhds w (cov (extend E v) x u), hs.self_of_nhds v (cov (extend E w) x u)] at hl
  rw [hessian_apply_eq_extend cov cov X hd, hessian_apply_eq_extend cov cov X hd,
    pseudoInner_sub_left, pseudoInner_sub_left]
  linarith

/-- The commutator with torsion retained. The correction contracts
`v ↦ ∇_{T(v,w)} X`, using the same trace convention as the Ricci term. -/
lemma inner_roughLaplacian_of_symmetric_sub_torsion (w : TangentSpace I x) :
    pseudoInner ℝ (cov.roughLaplacian cov X x) w =
      mvfderiv I (cov.divergence X) x w + cov.ricci x w (X x) -
        LinearMap.trace ℝ _ ((cov X x).toLinearMap.comp
          ((cov.torsion x).toLinearMap₁₂.flip w)) := by
  classical
  let b := finBasis ℝ (TangentSpace I x)
  have hd := cov.mdifferentiableAt_covariantDerivative hX
  have hdv : mvfderiv I (cov.divergence X) x w =
      LinearMap.trace ℝ _ (cov.hessian cov X x w).toLinearMap :=
    cov.mvfderiv_trace hd w
  rw [real_pseudoInner_comm, ← real_pseudoInnerSL_apply, cov.roughLaplacian_eq_sum cov b,
    map_sum, hdv, ricci_apply, trace_eq_sum_inner b, trace_eq_sum_inner b, trace_eq_sum_inner b,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := cov.hessian_sub_hessian_eq_curvatureTensor_sub_torsion cov hX (b i) w
  rw [sub_eq_iff_eq_add', eq_comm] at h
  simp only [real_pseudoInnerSL_apply, sharpL_coord_eq_dualBasis, ContinuousLinearMap.coe_coe,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [real_pseudoInner_comm _ w, hm.inner_hessian_symmetric hX hs,
    ← h, real_pseudoInner_comm, pseudoInner_add_right, pseudoInner_sub_right, ← add_sub_assoc]
  rfl

/-- Weitzenböck's identity for a field with symmetric derivative, in weak pairing form.
The two derivative slots contract against the inverse metric, with no positivity assumption. -/
lemma inner_roughLaplacian_of_symmetric (ht : cov.torsion x = 0) (w : TangentSpace I x) :
    pseudoInner ℝ (cov.roughLaplacian cov X x) w =
      mvfderiv I (cov.divergence X) x w + cov.ricci x w (X x) := by
  rw [hm.inner_roughLaplacian_of_symmetric_sub_torsion hX hs]
  have h : (cov.torsion x).toLinearMap₁₂.flip w = 0 := by rw [ht]; rfl
  rw [h, LinearMap.comp_zero, map_zero, sub_zero]

end CovariantDerivative.IsPseudoMetricCompatible

namespace PseudoRiemannian

variable [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {x : M}

local notation "D" => pseudoLeviCivitaConnection I M

/-- The rough Laplacian of a gradient is the gradient of the Laplacian plus raised Ricci.
The covector being raised sends `w` to `Ric(w, grad f)`. -/
lemma roughLaplacian_gradient {f : M → ℝ} (hf : CMDiffAt 3 f x) :
    (D).roughLaplacian (D) (gradient I f) x =
      gradient I (laplacian I f) x +
        sharpL (TangentSpace I x)
          (LinearMap.toContinuousLinearMap (((D).ricci x).toBilinForm.flip (gradient I f x))) := by
  have hm := isPseudoMetricCompatible_pseudoLeviCivitaConnection (M := M) I
  have ht (y : M) : (D).torsion y = 0 := congrFun (torsion_pseudoLeviCivitaConnection_eq_zero I) y
  refine ext_pseudoInner_right (𝕜 := ℝ) fun w ↦ ?_
  rw [pseudoInner_add_left, inner_gradient_left, pseudoInner_sharpL_left]
  refine hm.inner_roughLaplacian_of_symmetric (hf.gradient (n := 2)) ?_ (ht x) w
  have h2 := hf.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp h2] with y hy
  exact hm.cov_gradient_symmetric (ht y) hy

end PseudoRiemannian
