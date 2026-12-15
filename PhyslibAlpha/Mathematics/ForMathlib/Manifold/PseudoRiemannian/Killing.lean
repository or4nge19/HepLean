/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LieDerivative
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian.Function
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.Trace
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDivergence

/-!
# Killing fields in arbitrary signature

A Killing field is a differentiable vector field `X` whose metric Lie derivative vanishes,
`𝓛_X g = 0` (O'Neill, Definition 9.22), in any signature.

## i. Overview

Differentiability is part of the
predicate, so the junk value `0` of the derivative at points of non-differentiability cannot make
a field Killing. No connection enters the definition.

For a torsion-free metric connection, `X` is Killing iff `∇X` is skew-adjoint (O'Neill,
Proposition 9.25), and Killing fields are divergence-free. A gradient is Killing iff its
covariant Hessian vanishes. For a symmetric field `T` of bilinear forms and any field `X`,
`div ((T(X, ·))♯) = (div T)(X) + ½ ⟨T, 𝓛_X g⟩`; for a Killing field the last term vanishes, so a
divergence-free `T` gives a divergence-free current `(T(X, ·))♯`. In general relativity, with `T`
the stress-energy tensor, this is the conservation of the energy or momentum of a Killing
symmetry. Along a geodesic `⟪X, γ'⟫` is constant
(`PseudoRiemannian.IsKilling.inner_velocity_eq_of_acceleration_eq_zero`, O'Neill, Lemma 9.26).

* `PseudoRiemannian.IsKilling I X`: `X` is a differentiable Killing field.

## ii. Key results

* `PseudoRiemannian.isKilling_iff_cov`: `∇X` is skew-adjoint (O'Neill, Proposition 9.25).
* `PseudoRiemannian.IsKilling.divergence_eq_zero`: Killing fields are divergence-free.
* `PseudoRiemannian.IsKilling.divergence_sharpL`, `IsKilling.divergence_sharpL_eq_zero`: the
  current `(T(X, ·))♯` of a Killing field has divergence `(div T)(X)`.
* `PseudoRiemannian.divergence_sharpL_eq_add_metricInner_lieDerivativeMetric`: for any field `X`
  and symmetric `T`, `div ((T(X, ·))♯) = (div T)(X) + ½ ⟨T, 𝓛_X g⟩`.
* `PseudoRiemannian.lieDerivativeMetric_gradient`, `isKilling_gradient_iff`: `𝓛_{grad f} g` is
  twice the Hessian of `f`, so `grad f` is Killing iff the Hessian vanishes.

## iii. Table of contents

- A. Killing fields in arbitrary signature

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 9.22, Proposition 9.25 and Lemma 9.26.
-/

/-!
## A. Killing fields in arbitrary signature
-/

public section

open Bundle (TotalSpace mdifferentiable_zeroSection)
open NormedSpace
open scoped Manifold ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {X Y : ∀ x : M, TangentSpace I x}

/-- A vector field `X` is a _Killing field_ if it is differentiable and its metric Lie derivative
`𝓛_X g` vanishes. -/
@[expose] def IsKilling (I : ModelWithCorners ℝ E H)
    [IsManifold I 2 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (X : ∀ x : M, TangentSpace I x) : Prop :=
  MDifferentiable I I.tangent (T% X) ∧ lieDerivativeMetric I X = 0

lemma IsKilling.mdifferentiable (hX : IsKilling I X) :
    MDifferentiable I I.tangent (T% X) := hX.1

lemma IsKilling.lieDerivativeMetric_eq_zero (hX : IsKilling I X) :
    lieDerivativeMetric I X = 0 := hX.2

@[simp] lemma isKilling_zero : IsKilling I (0 : ∀ x : M, TangentSpace I x) :=
  ⟨mdifferentiable_zeroSection ℝ (TangentSpace I), lieDerivativeMetric_zero⟩

lemma IsKilling.add (hX : IsKilling I X) (hY : IsKilling I Y) :
    IsKilling I (X + Y) := by
  refine ⟨fun x ↦ mdifferentiableAt_add_section (hX.1 x) (hY.1 x), funext fun x ↦ ?_⟩
  rw [lieDerivativeMetric_add (hX.1 x) (hY.1 x), hX.2, hY.2]
  ext u v
  simp

lemma IsKilling.const_smul (hX : IsKilling I X) (c : ℝ) : IsKilling I (c • X) := by
  refine ⟨fun x ↦ mdifferentiableAt_const.smul_section (hX.1 x), funext fun x ↦ ?_⟩
  rw [lieDerivativeMetric_const_smul c (hX.1 x), hX.2]
  ext u v
  simp

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The Killing equation is the skew-adjointness of the covariant derivative for any
torsion-free metric connection (O'Neill, Proposition 9.25). -/
lemma isKilling_iff_cov (hcov : cov.IsPseudoMetricCompatible) (hT : cov.torsion = 0) :
    IsKilling I X ↔ MDifferentiable I I.tangent (T% X) ∧
      ∀ x (u v : TangentSpace I x),
        pseudoInner ℝ (cov X x u) v + pseudoInner ℝ u (cov X x v) = 0 := by
  constructor
  · intro hX
    refine ⟨hX.1, fun x u v ↦ ?_⟩
    rw [← lieDerivativeMetric_eq_cov hcov hT (hX.1 x), hX.2]
    rfl
  · rintro ⟨hX, h⟩
    refine ⟨hX, ?_⟩
    ext x u v
    rw [lieDerivativeMetric_eq_cov hcov hT (hX x)]
    exact h x u v

/-- Killing fields have zero divergence for a torsion-free metric connection in every signature. -/
lemma IsKilling.divergence_eq_zero (hX : IsKilling I X)
    (hcov : cov.IsPseudoMetricCompatible) (hT : cov.torsion = 0) : cov.divergence X = 0 := by
  funext x
  have h := ((isKilling_iff_cov hcov hT).mp hX).2 x
  have hskew :
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
        TangentSpace I x)).toBilinForm.IsSkewAdjoint
        (cov X x).toLinearMap := by
    intro u v
    change PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (cov X x u) v =
      PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) u (-cov X x v)
    rw [map_neg, PseudoInnerProductSpace.pseudoInnerSL_apply,
      PseudoInnerProductSpace.pseudoInnerSL_apply]
    exact eq_neg_of_add_eq_zero_left (h u v)
  exact hskew.trace_eq_zero PseudoInnerProductSpace.toBilinForm_nondegenerate (by norm_num)

/-- The current of a Killing field: for a symmetric field `T` of bilinear forms and a Killing
field `X`, `div ((T(X, ·))♯) = (div T)(X)` for a torsion-free metric connection, in every
signature; the term `tr_g T(∇X, ·) = ⟨T, ∇X♭⟩_g` of `IsPseudoMetricCompatible.divergence_sharpL`
pairs a symmetric with an antisymmetric form. -/
lemma IsKilling.divergence_sharpL (hX : IsKilling I X) (hcov : cov.IsPseudoMetricCompatible)
    (hT : cov.torsion = 0) {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsymm : ∀ x u v, T x u v = T x v u) {x : M}
    (hTd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (T y)) x) :
    cov.divergence (fun y ↦ PseudoInnerProductSpace.sharpL (TangentSpace I y) (T y (X y))) x =
      cov.divergenceBilin T x (X x) := by
  rw [hcov.divergence_sharpL hTd (hX.1 x),
    ← PseudoInnerProductSpace.metricInner_pseudoInnerSL_comp_of_symm_left ⟨hsymm x⟩,
    PseudoInnerProductSpace.metricInner_eq_zero_of_symm_of_antisymm ⟨hsymm x⟩ fun u w ↦ ?_,
    add_zero]
  have h := ((isKilling_iff_cov hcov hT).mp hX).2 x u w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    PseudoInnerProductSpace.pseudoInnerSL_apply, PseudoInnerProductSpace.pseudoInnerSL_apply,
    real_pseudoInner_comm (cov X x w) u] at *
  linarith

/-- A Killing field makes a divergence-free symmetric field of bilinear forms into a
divergence-free current: `div T = 0` at `x` gives `div ((T(X, ·))♯) = 0` at `x`. -/
lemma IsKilling.divergence_sharpL_eq_zero (hX : IsKilling I X)
    (hcov : cov.IsPseudoMetricCompatible)
    (hT : cov.torsion = 0) {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsymm : ∀ x u v, T x u v = T x v u) {x : M}
    (hTd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (T y)) x)
    (hdiv : cov.divergenceBilin T x = 0) :
    cov.divergence (fun y ↦ PseudoInnerProductSpace.sharpL (TangentSpace I y) (T y (X y))) x =
      0 := by
  rw [hX.divergence_sharpL hcov hT hsymm hTd, hdiv, zero_apply]

/-- The divergence of the current of a symmetric tensor along any field: for a symmetric field
`T` of bilinear forms and a field `X`, both differentiable at `x`,
`div ((T(X, ·))♯) = (div T)(X) + ½ ⟨T, 𝓛_X g⟩` for a torsion-free metric connection, in every
signature. The term `tr_g T(∇X, ·) = ⟨T, ∇X♭⟩_g` of `IsPseudoMetricCompatible.divergence_sharpL`
sees only the symmetric part `½ 𝓛_X g` of `∇X♭` (`lieDerivativeMetric_eq_cov`). For a Killing field
it vanishes (`IsKilling.divergence_sharpL`); for `T = 𝓛_X g` it is `½ |T|²`. -/
lemma divergence_sharpL_eq_add_metricInner_lieDerivativeMetric
    (hcov : cov.IsPseudoMetricCompatible) (hT : cov.torsion = 0)
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsymm : ∀ x u v, T x u v = T x v u) {x : M}
    (hTd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (T y)) x)
    (hX : MDiffAt (T% X) x) :
    cov.divergence (fun y ↦ PseudoInnerProductSpace.sharpL (TangentSpace I y) (T y (X y))) x =
      cov.divergenceBilin T x (X x) +
        2⁻¹ * PseudoInnerProductSpace.metricInner (T x) (lieDerivativeMetric I X x) := by
  set A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    (PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) ∘L
      cov X x with hA
  have hL : PseudoInnerProductSpace.metricInner (T x) (lieDerivativeMetric I X x) =
      2 * PseudoInnerProductSpace.metricInner (T x) A := by
    have h0 := PseudoInnerProductSpace.metricInner_eq_zero_of_symm_of_antisymm ⟨hsymm x⟩
      (k := (2 : ℝ) • A - lieDerivativeMetric I X x) fun u w ↦ by
        rw [sub_apply, sub_apply, sub_apply, sub_apply, smul_apply, smul_apply, smul_apply,
          smul_apply, lieDerivativeMetric_eq_cov hcov hT hX,
          lieDerivativeMetric_eq_cov hcov hT hX, hA,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          PseudoInnerProductSpace.pseudoInnerSL_apply, PseudoInnerProductSpace.pseudoInnerSL_apply,
          smul_eq_mul, smul_eq_mul, real_pseudoInner_comm (cov X x w) u,
          real_pseudoInner_comm (cov X x u) w]
        ring
    rw [PseudoInnerProductSpace.metricInner_sub_right,
      PseudoInnerProductSpace.metricInner_smul_right] at h0
    linarith
  rw [hcov.divergence_sharpL hTd hX,
    ← PseudoInnerProductSpace.metricInner_pseudoInnerSL_comp_of_symm_left ⟨hsymm x⟩, ← hA, hL]
  ring

/-- The metric Lie derivative along a gradient is twice its Hessian,
`𝓛_{grad f} g = 2 Hess f`, for a torsion-free metric connection and `f` of class `C²` at the
point. -/
lemma lieDerivativeMetric_gradient (hcov : cov.IsPseudoMetricCompatible) (hT : cov.torsion = 0)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (u v : TangentSpace I x) :
    lieDerivativeMetric I (gradient I f) x u v =
      2 * cov.hessian (CovariantDerivative.trivial I M ℝ) f x u v := by
  rw [lieDerivativeMetric_eq_cov hcov hT hf.mdifferentiableAt_gradient,
    real_pseudoInner_comm _ u,
    ← hcov.hessian_eq_inner_cov_gradient hf u v,
    ← hcov.hessian_eq_inner_cov_gradient hf v u,
    cov.hessian_trivial_symm hT hf v u]
  ring

/-- A gradient is Killing precisely when its covariant Hessian vanishes. -/
lemma isKilling_gradient_iff (hcov : cov.IsPseudoMetricCompatible) (hT : cov.torsion = 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    IsKilling I (gradient I f) ↔ cov.hessian (CovariantDerivative.trivial I M ℝ) f = 0 := by
  constructor
  · intro h
    ext x u v
    have hz := congrArg (fun A ↦ A x u v) h.2
    rw [lieDerivativeMetric_gradient hcov hT (hf x)] at hz
    change 2 * cov.hessian (CovariantDerivative.trivial I M ℝ) f x u v = 0 at hz
    change cov.hessian (CovariantDerivative.trivial I M ℝ) f x u v = 0
    linarith
  · intro h
    refine ⟨hf.mdifferentiable_gradient, ?_⟩
    ext x u v
    rw [lieDerivativeMetric_gradient hcov hT (hf x), h]
    simp

end PseudoRiemannian
