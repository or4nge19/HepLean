/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric.Geodesic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Euclidean.Angle.Unoriented.GreatCircle

/-!
# Heights, radial fields and rotations of a quadric

Let `ι : M → W` be an isometric quadric immersion, `⟪ι, ι⟫ = c ≠ 0`, with Levi-Civita connection
`∇`.

## i. Overview

For `Z ∈ W` the height `h_Z = ⟪Z, ι⟫` has gradient the tangential part of `Z`,
`dι (grad h_Z) = Z - (h_Z / c) ι`, and `∇ grad h_Z = -(h_Z / c) id`, the Hessian
`IsQuadricImmersion.hessian_inner_const` with one index raised.

The infinitesimal rotation in the plane `(u, v)` of `W` restricts to the tangent field
`K_{u v} = h_u grad h_v - h_v grad h_u`, with `dι K = h_u v - h_v u`, the linear field
`y ↦ ⟪u, y⟫ v - ⟪v, y⟫ u` at `ι`. Its covariant derivative is
`∇_a K = (a h_u) grad h_v - (a h_v) grad h_u`: the two curvature terms `∓ (h_u h_v / c) a` cancel.
A radial field `φ(h_e) grad h_e` has `∇_a = φ'(h_e) (a h_e) grad h_e - (φ(h_e) h_e / c) a`, and it
commutes with every rotation in a plane orthogonal to `e`: both covariant derivatives in the
torsion formula are `-(φ h_e / c) K`, since `K h_e = 0`.

On the unit sphere of an inner product space, the polar angle `χ = arccos ⟪e, ·⟫` from a unit
vector `e` has gradient `P = -(sin χ)⁻¹ grad h_e` off `±e`, the smooth unit radial field
`dι P = (cos χ x - e) / sin χ`. It is geodesic, `∇_P P = 0`; across the geodesic spheres
`χ = const` its derivative is `∇_a P = cot χ a`; and it commutes with the rotations fixing `e`,
which are orthogonal to it and are its principal directions, `∇_K P = cot χ K`. A great circle
`cos χ • e + sin χ • n` through `e` has velocity `χ' P`.

* `PseudoRiemannian.rotationField I ι u v`: the field `h_u grad h_v - h_v grad h_u`.

**Implementation notes**

The polar statements assume `⟪e, x⟫² < 1`, since `arccos` is differentiable exactly off `±1`
(`Real.differentiableAt_arccos`).

## ii. Key results

In `PseudoRiemannian.IsQuadricImmersion`:
* `mvfderiv_gradient_inner`, `cov_gradient_inner`: the gradient of a height and its covariant
  derivative.
* `mvfderiv_rotationField`, `cov_rotationField`: a rotation and its covariant derivative.
* `cov_smul_gradient_inner`: the covariant derivative of a radial field.
* `mlieBracket_smul_gradient_inner_rotationField`: radial fields commute with the rotations of the
  orthogonal planes.

On the round sphere, in `PseudoRiemannian`:
* `gradient_arccos_inner_sphere`, `mvfderiv_gradient_arccos_inner_sphere`,
  `inner_gradient_arccos_inner_sphere`, `contMDiffAt_gradient_arccos_inner_sphere`: the polar
  field is a smooth unit field off `±e`.
* `cov_gradient_arccos_inner_sphere_self`: the polar field is geodesic.
* `cov_gradient_arccos_inner_sphere`, `cov_gradient_arccos_inner_sphere_rotationField`:
  `∇_a P = cot χ a` along the geodesic spheres, so the rotations fixing `e` are principal
  directions.
* `mlieBracket_gradient_arccos_inner_sphere_rotationField`,
  `inner_rotationField_gradient_arccos_inner_sphere`: the rotations fixing `e` commute with the
  polar field and are orthogonal to it.
* `velocity_eq_smul_gradient_arccos_inner_sphere`: great circles through `e` are integral curves
  of the polar field, up to reparametrization.
* `inner_rotationField_rotationField_sphere`, `contMDiff_rotationField_sphere`: rotations of the
  round sphere pair as their linear fields and are smooth.

## iii. Table of contents

- A. Heights, radial fields and rotations of a quadric
- B. The polar field of a round sphere

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 4 (hyperquadrics) and Example 9.29.
-/

/-!
## A. Heights, radial fields and rotations of a quadric
-/

open Bundle NormedSpace PseudoInnerProductSpace CovariantDerivative Filter Set Real
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

section Definition

@[expose] public section

variable (I) in
/-- The infinitesimal rotation in the plane `(u, v)` read on a manifold mapped into `W`:
`K = ⟪u, ι⟫ grad ⟪v, ι⟫ - ⟪v, ι⟫ grad ⟪u, ι⟫`. On a quadric it is the tangent field of the linear
field `y ↦ ⟪u, y⟫ v - ⟪v, y⟫ u` (`IsQuadricImmersion.mvfderiv_rotationField`). -/
noncomputable def rotationField (ι : M → W) (u v : W) (x : M) : TangentSpace I x :=
  pseudoInner ℝ u (ι x) • gradient I (fun y ↦ pseudoInner ℝ v (ι y)) x -
    pseudoInner ℝ v (ι x) • gradient I (fun y ↦ pseudoInner ℝ u (ι y)) x

end

end Definition

namespace IsQuadricImmersion

attribute [local instance] tangentPseudoInnerProductSpace

variable {n : ℕ∞ω} {c : ℝ} {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯}

public section

omit [FiniteDimensional ℝ E] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- The derivative of a height is the pairing with the derivative of the immersion. -/
lemma mvfderiv_inner (h : IsQuadricImmersion I n ι c) (Z : W) (x : M)
    (w : TangentSpace I x) :
    mvfderiv I (fun y ↦ pseudoInner ℝ Z (ι y)) x w = pseudoInner ℝ Z (mvfderiv I ι x w) := by
  have hv := mvfderiv_inner_apply (I := I) (mdifferentiableAt_const (c := Z))
    (h.mdifferentiableAt x) w
  rw [mvfderiv_const, zero_apply, pseudoInner_zero_left, zero_add] at hv
  exact hv

/-- The gradient of a height is the tangential part of its vector:
`dι (grad ⟪Z, ι⟫) = Z - (⟪Z, ι⟫ / c) ι`. -/
lemma mvfderiv_gradient_inner (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (Z : W) (x : M) :
    mvfderiv I ι x (gradient I (fun y ↦ pseudoInner ℝ Z (ι y)) x) =
      Z - (pseudoInner ℝ Z (ι x) / c) • ι x := by
  obtain ⟨u, hu⟩ := h.exists_eq_smul_add_mvfderiv x Z
  have hg : gradient I (fun y ↦ pseudoInner ℝ Z (ι y)) x = u := by
    refine gradient_eq_iff.mpr fun w ↦ ?_
    rw [h.mvfderiv_inner Z x w, ← hι.inner_mvfderiv x u w]
    conv_rhs => rw [hu]
    rw [pseudoInner_add_left, real_pseudoInner_smul_left,
      h.inner_mvfderiv, mul_zero, zero_add]
  rw [hg, eq_sub_iff_add_eq, add_comm, real_pseudoInner_comm (ι x) Z]
  exact hu.symm

/-- The pairing of a gradient of a height with a tangent vector. -/
lemma inner_gradient_inner (h : IsQuadricImmersion I n ι c) (Z : W) (x : M)
    (w : TangentSpace I x) :
    pseudoInner ℝ (gradient I (fun y ↦ pseudoInner ℝ Z (ι y)) x) w =
      pseudoInner ℝ Z (mvfderiv I ι x w) := by
  rw [inner_gradient_left, h.mvfderiv_inner]

/-- Gradients of heights pair as their vectors, up to the normal part:
`⟪grad h_Z, grad h_Y⟫ = ⟪Z, Y⟫ - h_Z h_Y / c`. -/
lemma inner_gradient_inner_gradient_inner (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) (Z Y : W) (x : M) :
    pseudoInner ℝ (gradient I (fun y ↦ pseudoInner ℝ Z (ι y)) x)
      (gradient I (fun y ↦ pseudoInner ℝ Y (ι y)) x) =
      pseudoInner ℝ Z Y - pseudoInner ℝ Z (ι x) * pseudoInner ℝ Y (ι x) / c := by
  rw [h.inner_gradient_inner, h.mvfderiv_gradient_inner hι, pseudoInner_sub_right,
    pseudoInner_smul_right]
  ring

variable [IsManifold I 2 M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- A height is `C^k` for every `k ≤ ∞`. -/
lemma _root_.PseudoRiemannian.IsIsometricImmersion.contMDiff_inner
    (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (Z : W) {k : ℕ∞ω} (hk : k ≤ ∞) :
    ContMDiff I 𝓘(ℝ) k (fun y ↦ pseudoInner ℝ Z (ι y)) := by
  have := ((pseudoInnerSL (𝕜 := ℝ) (E := W) Z).contDiff.contMDiff (n := k)).comp
    (hι.contMDiff.of_le hk)
  simpa [Function.comp_def, pseudoInnerSL_apply] using this

/-- The Hessian of a height with one index raised: `∇_a grad ⟪Z, ι⟫ = -(⟪Z, ι⟫ / c) a`. -/
lemma cov_gradient_inner (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) (Z : W) (x : M) (a : TangentSpace I x) :
    cov (gradient I (fun y ↦ pseudoInner ℝ Z (ι y))) x a = -(pseudoInner ℝ Z (ι x) / c) • a := by
  rw [hcov.isPseudoMetricCompatible.cov_gradient ((hι.contMDiff_inner Z (by simp)).contMDiffAt),
    ContinuousLinearMap.comp_apply, h.hessian_inner_const hι hcov, smul_apply, map_smul,
    sharpL_pseudoInnerSL]

/-- The derivative of a radial field `φ(h_Z) grad h_Z`:
`∇_a = φ'(h_Z) ⟪Z, dι a⟫ grad h_Z - (φ(h_Z) h_Z / c) a`, by the Leibniz rule and
`cov_gradient_inner`. -/
lemma cov_smul_gradient_inner (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) (Z : W) {φ : ℝ → ℝ} {φ' : ℝ} {x : M}
    (hφ : HasDerivAt φ φ' (pseudoInner ℝ Z (ι x))) (a : TangentSpace I x) :
    cov ((fun y ↦ φ (pseudoInner ℝ Z (ι y))) • gradient I (fun y ↦ pseudoInner ℝ Z (ι y))) x a =
      (φ' * pseudoInner ℝ Z (mvfderiv I ι x a)) • gradient I (fun y ↦ pseudoInner ℝ Z (ι y)) x -
        (φ (pseudoInner ℝ Z (ι x)) * pseudoInner ℝ Z (ι x) / c) • a := by
  have hf := (hι.contMDiff_inner Z (k := 2) (by simp)).contMDiffAt (x := x)
  have hφf : MDiffAt (fun y ↦ φ (pseudoInner ℝ Z (ι y))) x :=
    hφ.differentiableAt.mdifferentiableAt.comp x (hf.mdifferentiableAt two_ne_zero)
  rw [cov.isCovariantDerivativeOnUniv.leibniz hf.mdifferentiableAt_gradient hφf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    h.cov_gradient_inner hι hcov]
  rw [mvfderiv_comp_apply_eq_deriv_mul (g := φ) (f := fun y ↦ pseudoInner ℝ Z (ι y))
    hφ.differentiableAt (hf.mdifferentiableAt two_ne_zero), hφ.deriv, h.mvfderiv_inner]
  module

omit [IsManifold I 2 M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- The tangent field of a rotation: `dι K_{u v} = ⟪u, ι⟫ v - ⟪v, ι⟫ u`; the normal parts of
the two gradients cancel. -/
lemma mvfderiv_rotationField (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (u v : W) (x : M) :
    mvfderiv I ι x (rotationField I ι u v x) = pseudoInner ℝ u (ι x) • v - pseudoInner ℝ v (ι x) •
      u := by
  rw [rotationField, map_sub, map_smul, map_smul, h.mvfderiv_gradient_inner hι,
    h.mvfderiv_gradient_inner hι]
  module

omit [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- A rotation is `C^k` for a `C^k` metric, `k ≤ ∞`. -/
lemma _root_.PseudoRiemannian.IsIsometricImmersion.contMDiff_rotationField
    (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) {k : ℕ∞ω}
    [IsContMDiffPseudoRiemannianBundle I k E (TangentSpace I : M → Type _)] (hk : k + 1 ≤ ∞)
    (u v : W) : ContMDiff I I.tangent k (T% (rotationField I ι u v)) := fun x ↦ by
  have hk' : k ≤ ∞ := le_self_add.trans hk
  exact ((hι.contMDiff_inner u hk' x).smul_section
    ((hι.contMDiff_inner v hk) x).gradient).sub_section
    ((hι.contMDiff_inner v hk' x).smul_section ((hι.contMDiff_inner u hk) x).gradient)

/-- The covariant derivative of a rotation: `∇_a K_{u v} = (a h_u) grad h_v - (a h_v) grad h_u`.
The terms `∓ (h_u h_v / c) a` from `cov_gradient_inner` cancel. -/
lemma cov_rotationField (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) (u v : W) (x : M) (a : TangentSpace I x) :
    cov (rotationField I ι u v) x a =
      pseudoInner ℝ u (mvfderiv I ι x a) • gradient I (fun y ↦ pseudoInner ℝ v (ι y)) x -
        pseudoInner ℝ v (mvfderiv I ι x a) • gradient I (fun y ↦ pseudoInner ℝ u (ι y)) x := by
  have hu := (hι.contMDiff_inner u (k := 2) (by simp)).contMDiffAt (x := x)
  have hv := (hι.contMDiff_inner v (k := 2) (by simp)).contMDiffAt (x := x)
  have hnv : MDiffAt (fun y ↦ -pseudoInner ℝ v (ι y)) x := (hv.mdifferentiableAt two_ne_zero).neg
  have hK : rotationField I ι u v =
      (fun y ↦ pseudoInner ℝ u (ι y)) • gradient I (fun y ↦ pseudoInner ℝ v (ι y)) +
      (fun y ↦ -pseudoInner ℝ v (ι y)) • gradient I (fun y ↦ pseudoInner ℝ u (ι y)) := by
    funext y
    simp only [rotationField, Pi.add_apply, Pi.smul_apply', neg_smul, sub_eq_add_neg]
  rw [hK, cov.isCovariantDerivativeOnUniv.add
      ((hu.mdifferentiableAt two_ne_zero).smul_section hv.mdifferentiableAt_gradient)
      (hnv.smul_section hu.mdifferentiableAt_gradient),
    cov.isCovariantDerivativeOnUniv.leibniz hv.mdifferentiableAt_gradient
      (hu.mdifferentiableAt two_ne_zero),
    cov.isCovariantDerivativeOnUniv.leibniz hu.mdifferentiableAt_gradient hnv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    h.cov_gradient_inner hι hcov, mvfderiv_fun_neg, neg_apply, h.mvfderiv_inner]
  module

omit [IsManifold I 2 M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- A rotation in a plane orthogonal to `e` preserves the height `h_e`: `⟪e, dι K⟫ = 0`. -/
lemma inner_mvfderiv_rotationField (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) {e u v : W} (hu : pseudoInner ℝ e u =
      0) (hv : pseudoInner ℝ e v = 0)
    (x : M) : pseudoInner ℝ e (mvfderiv I ι x (rotationField I ι u v x)) = 0 := by
  rw [h.mvfderiv_rotationField hι, pseudoInner_sub_right,
    pseudoInner_smul_right, pseudoInner_smul_right, hu, hv]
  ring

/-- A radial field commutes with the rotations of the orthogonal planes: for
`⟪e, u⟫ = ⟪e, v⟫ = 0`, `[φ(h_e) grad h_e, K_{u v}] = 0`. In the torsion formula both covariant
derivatives are `-(φ h_e / c) K`: `∇_X K` by `cov_rotationField` and `⟪u, e⟫ = ⟪v, e⟫ = 0`, `∇_K X`
by `cov_smul_gradient_inner` and `K h_e = 0`. -/
lemma mlieBracket_smul_gradient_inner_rotationField (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) (hcov : cov.IsPseudoLeviCivitaConnection) {e u v : W}
    (hu : pseudoInner ℝ e u = 0) (hv : pseudoInner ℝ e v = 0) {φ : ℝ → ℝ} {φ' : ℝ} {x : M}
    (hφ : HasDerivAt φ φ' (pseudoInner ℝ e (ι x))) :
    VectorField.mlieBracket I ((fun y ↦ φ (pseudoInner ℝ e (ι y))) •
      gradient I (fun y ↦ pseudoInner ℝ e (ι y)))
      (rotationField I ι u v) x = 0 := by
  have hf := (hι.contMDiff_inner e (k := 2) (by simp)).contMDiffAt (x := x)
  have hφf : MDiffAt (fun y ↦ φ (pseudoInner ℝ e (ι y))) x :=
    hφ.differentiableAt.mdifferentiableAt.comp x (hf.mdifferentiableAt two_ne_zero)
  have hX : MDiffAt (T% ((fun y ↦ φ (pseudoInner ℝ e (ι y))) •
    gradient I (fun y ↦ pseudoInner ℝ e (ι y))))
      x := hφf.smul_section hf.mdifferentiableAt_gradient
  have hK : MDiffAt (T% (rotationField I ι u v)) x :=
    ((hι.contMDiff_rotationField (k := 1) (by simp) u v) x).mdifferentiableAt one_ne_zero
  have ht := cov.torsion_apply hX hK
  rw [hcov.torsion, Pi.zero_apply, zero_apply, zero_apply] at ht
  have e₁ : cov (rotationField I ι u v) x
      (((fun y ↦ φ (pseudoInner ℝ e (ι y))) • gradient I (fun y ↦ pseudoInner ℝ e (ι y))) x) =
      -(φ (pseudoInner ℝ e (ι x)) * pseudoInner ℝ e (ι x) / c) • rotationField I ι u v x := by
    rw [h.cov_rotationField hι hcov, Pi.smul_apply', map_smul, h.mvfderiv_gradient_inner hι,
      pseudoInner_smul_right, pseudoInner_smul_right,
      pseudoInner_sub_right, pseudoInner_sub_right,
      pseudoInner_smul_right, pseudoInner_smul_right,
      real_pseudoInner_comm e u, real_pseudoInner_comm e v, hu, hv,
      rotationField]
    module
  have e₂ : cov ((fun y ↦ φ (pseudoInner ℝ e (ι y))) • gradient I (fun y ↦ pseudoInner ℝ e (ι y))) x
      (rotationField I ι u v x) =
      -(φ (pseudoInner ℝ e (ι x)) * pseudoInner ℝ e (ι x) / c) • rotationField I ι u v x := by
    rw [h.cov_smul_gradient_inner hι hcov e hφ, h.inner_mvfderiv_rotationField hι hu hv]
    module
  rw [e₁, e₂, sub_self, zero_sub, eq_comm, neg_eq_zero] at ht
  exact ht

omit [IsManifold I 2 M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- Rotations pair as their linear fields:
`⟪K_{u v}, K_{u' v'}⟫ = ⟪h_u v - h_v u, h_u' v' - h_v' u'⟫`. -/
lemma inner_rotationField_rotationField (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) (u v u' v' : W) (x : M) :
    pseudoInner ℝ (rotationField I ι u v x) (rotationField I ι u' v' x) =
      pseudoInner ℝ (pseudoInner ℝ u (ι x) • v - pseudoInner ℝ v (ι x) • u)
        (pseudoInner ℝ u' (ι x) • v' - pseudoInner ℝ v' (ι x) • u') := by
  rw [← hι.inner_mvfderiv x, h.mvfderiv_rotationField hι, h.mvfderiv_rotationField hι]

omit [IsManifold I 2 M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- A rotation in a plane orthogonal to `e` is tangent to the level sets of the height `h_e`:
`⟪K_{u v}, grad h_e⟫ = 0`. -/
lemma inner_rotationField_gradient_inner (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) {e u v : W} (hu : pseudoInner ℝ e u =
      0) (hv : pseudoInner ℝ e v = 0)
    (x : M) :
    pseudoInner ℝ (rotationField I ι u v x) (gradient I (fun y ↦ pseudoInner ℝ e (ι y)) x) = 0 := by
  rw [real_pseudoInner_comm, h.inner_gradient_inner,
    h.inner_mvfderiv_rotationField hι hu hv]

end

end IsQuadricImmersion

/-!
## B. The polar field of a round sphere
-/

section Sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
  [Fact (Module.finrank ℝ V = m + 1)]

public section

/-- A height `⟪e, ·⟫` is smooth on the sphere. -/
lemma contMDiff_inner_coe_sphere (e : V) {k : ℕ∞ω} :
    ContMDiff (𝓡 m) 𝓘(ℝ) k (fun y : Metric.sphere (0 : V) 1 ↦ inner ℝ e (y : V)) :=
  ((innerSL ℝ e).contDiff.contMDiff (n := k)).comp contMDiff_coe_sphere

/-- Near a point off `±e`, the gradient of the polar angle is `-(1 / √(1 - h_e²)) grad h_e`. -/
lemma gradient_arccos_inner_sphere_eventuallyEq (e : V) {x : Metric.sphere (0 : V) 1}
    (hx : inner ℝ e (x : V) ^ 2 < 1) :
    gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))) =ᶠ[𝓝 x]
      (fun y : Metric.sphere (0 : V) 1 ↦ -(1 / √(1 - inner ℝ e (y : V) ^ 2))) •
        gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ inner ℝ e (y : V)) := by
  have hc : Continuous (fun y : Metric.sphere (0 : V) 1 ↦ inner ℝ e (y : V) ^ 2) :=
    ((contMDiff_inner_coe_sphere (m := m) e (k := 0)).continuous).pow 2
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  obtain ⟨h₁, h₂⟩ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp hy)
  have h := gradient_comp (I := 𝓡 m) (f := fun y : Metric.sphere (0 : V) 1 ↦ inner ℝ e (y : V))
    (Real.hasDerivAt_arccos h₁.ne' h₂.ne)
    ((contMDiff_inner_coe_sphere (m := m) e (k := 1) y).mdifferentiableAt one_ne_zero)
  rw [Pi.smul_apply']
  exact h

/-- The gradient of the polar angle `χ = arccos ⟪e, ·⟫` off `±e`:
`P = -(1 / √(1 - h_e²)) grad h_e`, i.e. `-(sin χ)⁻¹ grad cos χ`. -/
lemma gradient_arccos_inner_sphere (e : V) {x : Metric.sphere (0 : V) 1}
    (hx : inner ℝ e (x : V) ^ 2 < 1) :
    gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))) x =
      -(1 / √(1 - inner ℝ e (x : V) ^ 2)) •
        gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ inner ℝ e (y : V)) x :=
  (gradient_arccos_inner_sphere_eventuallyEq e hx).self_of_nhds

/-- The polar field in the ambient space: `dι P = -(1 / √(1 - h²)) (e - h x)`, the unit vector
at `x` along the great circle from `e`, pointing away from `e`. -/
lemma mvfderiv_gradient_arccos_inner_sphere (e : V) {x : Metric.sphere (0 : V) 1}
    (hx : inner ℝ e (x : V) ^ 2 < 1) :
    mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) x
        (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))) x) =
      -(1 / √(1 - inner ℝ e (x : V) ^ 2)) • (e - inner ℝ e (x : V) • (x : V)) := by
  rw [gradient_arccos_inner_sphere e hx, map_smul]
  have h := (isQuadricImmersion_coe_sphere (V := V) (n := m)).mvfderiv_gradient_inner
    isIsometricImmersion_coe_sphere e x
  simp only [div_one, ContMDiffMap.coeFn_mk, pseudoInner_eq_inner] at h
  rw [h]

/-- The polar field is a unit field off `±e`, for a unit vector `e`. -/
lemma inner_gradient_arccos_inner_sphere {e : V} (he : ‖e‖ = 1) {x : Metric.sphere (0 : V) 1}
    (hx : inner ℝ e (x : V) ^ 2 < 1) :
    pseudoInner ℝ (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))) x)
      (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))) x) = 1 := by
  have hpos : 0 < 1 - inner ℝ e (x : V) ^ 2 := by linarith
  have h := (isQuadricImmersion_coe_sphere (V := V) (n := m)).inner_gradient_inner_gradient_inner
    isIsometricImmersion_coe_sphere e e x
  simp only [ContMDiffMap.coeFn_mk, pseudoInner_eq_inner] at h
  rw [gradient_arccos_inner_sphere e hx, real_pseudoInner_smul_left,
    pseudoInner_smul_right]
  change _ * (_ * pseudoInner ℝ (gradient (𝓡 m)
    (fun y : Metric.sphere (0 : V) 1 ↦ inner ℝ e (y : V)) x)
    (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ inner ℝ e (y : V)) x)) = 1
  rw [h, real_inner_self_eq_norm_sq, he]
  have hs := Real.sq_sqrt hpos.le
  field_simp
  linarith

/-- The polar field is smooth off `±e`. -/
lemma contMDiffAt_gradient_arccos_inner_sphere (e : V) {x : Metric.sphere (0 : V) 1}
    (hx : inner ℝ e (x : V) ^ 2 < 1) :
    ContMDiffAt (𝓡 m) (𝓡 m).tangent ∞
      (T% (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))))) x := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp hx)
  have hf : ContMDiffAt (𝓡 m) 𝓘(ℝ) (∞ + 1)
      (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))) x :=
    ContMDiffAt.comp (g := arccos) x (Real.contDiffAt_arccos h₁.ne' h₂.ne).contMDiffAt
      (contMDiff_inner_coe_sphere (m := m) e x)
  exact hf.gradient

variable {cov : CovariantDerivative (𝓡 m) (EuclideanSpace ℝ (Fin m))
    (TangentSpace (𝓡 m) : Metric.sphere (0 : V) 1 → Type _)}

/-- The covariant derivative of the polar field is that of `-(1 / √(1 - h²)) grad h`. -/
lemma cov_gradient_arccos_inner_sphere_eq (e : V)
    {x : Metric.sphere (0 : V) 1} (hx : inner ℝ e (x : V) ^ 2 < 1) :
    cov (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V)))) x =
      cov ((fun y : Metric.sphere (0 : V) 1 ↦ -(1 / √(1 - inner ℝ e (y : V) ^ 2))) •
        gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ inner ℝ e (y : V))) x := by
  have hP := gradient_arccos_inner_sphere_eventuallyEq (m := m) e hx
  have hφ := hasDerivAt_neg_one_div_sqrt_one_sub_sq hx.ne
  have hf := (contMDiff_inner_coe_sphere (m := m) e (k := 2) x)
  have hg := ((contMDiffAt_gradient_arccos_inner_sphere (m := m) e hx).mdifferentiableAt
    (by simp))
  have hg' : MDiffAt (T% ((fun y : Metric.sphere (0 : V) 1 ↦ -(1 / √(1 - inner ℝ e (y : V) ^ 2))) •
      gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ inner ℝ e (y : V)))) x :=
    (MDifferentiableAt.comp (g := fun t : ℝ ↦ -(1 / √(1 - t ^ 2))) x
      hφ.differentiableAt.mdifferentiableAt (hf.mdifferentiableAt two_ne_zero)).smul_section
      hf.mdifferentiableAt_gradient
  exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hg hg' Filter.univ_mem hP

/-- The polar field across the geodesic spheres: for `a` tangent to the sphere `χ = const`
through `x` (`⟪e, dι a⟫ = 0`), `∇_a P = (h / √(1 - h²)) a = cot χ a`. -/
lemma cov_gradient_arccos_inner_sphere (hcov : cov.IsPseudoLeviCivitaConnection) (e : V)
    {x : Metric.sphere (0 : V) 1} (hx : inner ℝ e (x : V) ^ 2 < 1) (a : TangentSpace (𝓡 m) x)
    (ha : inner ℝ e (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) x a) = 0) :
    cov (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V)))) x a =
      (inner ℝ e (x : V) / √(1 - inner ℝ e (x : V) ^ 2)) • a := by
  rw [cov_gradient_arccos_inner_sphere_eq (m := m) (cov := cov) e hx]
  have h := (isQuadricImmersion_coe_sphere (V := V) (n := m)).cov_smul_gradient_inner
    isIsometricImmersion_coe_sphere hcov e (hasDerivAt_neg_one_div_sqrt_one_sub_sq hx.ne) a
  simp only [ContMDiffMap.coeFn_mk, pseudoInner_eq_inner] at h
  refine h.trans ?_
  change (_ * inner ℝ e (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) x a)) • _ - _ = _
  rw [ha, mul_zero, zero_smul, zero_sub, ← neg_smul]
  congr 1
  field_simp

/-- The polar field is geodesic: `∇_P P = 0` off `±e`, for a unit vector `e`. -/
lemma cov_gradient_arccos_inner_sphere_self (hcov : cov.IsPseudoLeviCivitaConnection) {e : V}
    (he : ‖e‖ = 1) {x : Metric.sphere (0 : V) 1} (hx : inner ℝ e (x : V) ^ 2 < 1) :
    cov (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V)))) x
      (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))) x) = 0 := by
  have hpos : 0 < 1 - inner ℝ e (x : V) ^ 2 := by linarith
  have hsq := Real.sqrt_pos.mpr hpos
  have hs := Real.sq_sqrt hpos.le
  have hd := mvfderiv_gradient_arccos_inner_sphere (m := m) e hx
  rw [cov_gradient_arccos_inner_sphere_eq (m := m) (cov := cov) e hx]
  have h := (isQuadricImmersion_coe_sphere (V := V) (n := m)).cov_smul_gradient_inner
    isIsometricImmersion_coe_sphere hcov e (hasDerivAt_neg_one_div_sqrt_one_sub_sq hx.ne)
    (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))) x)
  simp only [ContMDiffMap.coeFn_mk, pseudoInner_eq_inner] at h
  refine h.trans ?_
  change (_ * inner ℝ e (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) x _)) • _ - _ = _
  rw [hd, gradient_arccos_inner_sphere e hx, inner_smul_right,
    inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, he, smul_smul, ← sub_smul]
  convert zero_smul ℝ _ using 2
  field_simp
  ring

/-- The polar field commutes with the rotations fixing `e`: `[P, K_{u v}] = 0` off `±e` for
`⟪e, u⟫ = ⟪e, v⟫ = 0`. -/
lemma mlieBracket_gradient_arccos_inner_sphere_rotationField
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {e u v : V} (hu : inner ℝ e u = 0) (hv : inner ℝ e v = 0) {x : Metric.sphere (0 : V) 1}
    (hx : inner ℝ e (x : V) ^ 2 < 1) :
    VectorField.mlieBracket (𝓡 m)
      (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))))
      (rotationField (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) u v) x = 0 := by
  have hb := (gradient_arccos_inner_sphere_eventuallyEq (m := m) e hx).mlieBracket_vectorField_eq
    (I := 𝓡 m) (Filter.EventuallyEq.refl (𝓝 x)
      (rotationField (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) u v))
  rw [hb]
  have h := IsQuadricImmersion.mlieBracket_smul_gradient_inner_rotationField
    isIsometricImmersion_coe_sphere (isQuadricImmersion_coe_sphere (V := V) (n := m)) hcov hu hv
    (hasDerivAt_neg_one_div_sqrt_one_sub_sq hx.ne)
  simp only [ContMDiffMap.coeFn_mk, pseudoInner_eq_inner] at h
  exact h

/-- Rotations of the round sphere pair as their linear fields. -/
lemma inner_rotationField_rotationField_sphere (u v u' v' : V) (x : Metric.sphere (0 : V) 1) :
    pseudoInner ℝ (rotationField (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) u v x)
        (rotationField (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) u' v' x) =
      inner ℝ (inner ℝ u (x : V) • v - inner ℝ v (x : V) • u)
        (inner ℝ u' (x : V) • v' - inner ℝ v' (x : V) • u') := by
  have h := (isQuadricImmersion_coe_sphere (V := V) (n := m)).inner_rotationField_rotationField
    isIsometricImmersion_coe_sphere u v u' v' x
  simp only [ContMDiffMap.coeFn_mk, pseudoInner_eq_inner] at h
  exact h

/-- The rotations fixing `e` are orthogonal to the polar field off `±e`. -/
lemma inner_rotationField_gradient_arccos_inner_sphere {e u v : V} (hu : inner ℝ e u = 0)
    (hv : inner ℝ e v = 0) {x : Metric.sphere (0 : V) 1} (hx : inner ℝ e (x : V) ^ 2 < 1) :
    pseudoInner ℝ (rotationField (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) u v x)
      (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))) x) = 0 := by
  have h := (isQuadricImmersion_coe_sphere (V := V) (n := m)).inner_rotationField_gradient_inner
    isIsometricImmersion_coe_sphere hu hv x
  simp only [ContMDiffMap.coeFn_mk, pseudoInner_eq_inner] at h
  rw [gradient_arccos_inner_sphere e hx, pseudoInner_smul_right]
  change _ * pseudoInner ℝ _ (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ inner ℝ e (y : V))
    x) = 0
  rw [h, mul_zero]

/-- The rotations fixing `e` are principal directions of the polar field:
`∇_K P = cot χ K` off `±e`, for `⟪e, u⟫ = ⟪e, v⟫ = 0`. -/
lemma cov_gradient_arccos_inner_sphere_rotationField
    {cov : CovariantDerivative (𝓡 m) (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : Metric.sphere (0 : V) 1 → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) {e u v : V} (hu : inner ℝ e u = 0)
    (hv : inner ℝ e v = 0) {x : Metric.sphere (0 : V) 1} (hx : inner ℝ e (x : V) ^ 2 < 1) :
    cov (gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V)))) x
        (rotationField (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) u v x) =
      (inner ℝ e (x : V) / √(1 - inner ℝ e (x : V) ^ 2)) •
        rotationField (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) u v x := by
  refine cov_gradient_arccos_inner_sphere hcov e hx _ ?_
  have h := (isQuadricImmersion_coe_sphere (V := V) (n := m)).inner_mvfderiv_rotationField
    isIsometricImmersion_coe_sphere hu hv x
  simp only [ContMDiffMap.coeFn_mk, pseudoInner_eq_inner] at h
  exact h

/-- Great circles through `e` are integral curves of the polar field: a curve of the
unit sphere which near `t` has the ambient form `cos (χ s) • e + sin (χ s) • n`, with `e`, `n`
orthonormal and `sin (χ t) > 0`, is differentiable at `t` with velocity
`χ'(t) • grad arccos ⟪e, ·⟫`. -/
lemma velocity_eq_smul_gradient_arccos_inner_sphere {c : ℝ → Metric.sphere (0 : V) 1}
    {e n : V} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0) {χ : ℝ → ℝ} {t d : ℝ}
    (hc : ∀ᶠ s in 𝓝 t, (c s : V) = cos (χ s) • e + sin (χ s) • n) (hχ : HasDerivAt χ d t)
    (hsin : 0 < sin (χ t)) :
    MDifferentiableAt 𝓘(ℝ) (𝓡 m) c t ∧ (velocity (𝓡 m) c t).2 =
      d • gradient (𝓡 m) (fun y : Metric.sphere (0 : V) 1 ↦ arccos (inner ℝ e (y : V))) (c t) := by
  have hct : (c t : V) = cos (χ t) • e + sin (χ t) • n := hc.self_of_nhds
  have hmem := InnerProductGeometry.cos_smul_add_sin_smul_mem_sphere he hn hen
  have hg : ContMDiff 𝓘(ℝ) (𝓡 m) 1
      (Set.codRestrict (fun s : ℝ ↦ cos s • e + sin s • n) _ hmem) :=
    (((contDiff_cos.smul contDiff_const).add (contDiff_sin.smul contDiff_const)).contMDiff
      ).codRestrict_sphere hmem
  have hcm : MDifferentiableAt 𝓘(ℝ) (𝓡 m) c t := by
    refine (((hg (χ t)).mdifferentiableAt one_ne_zero).comp t
      (mdifferentiableAt_iff_differentiableAt.mpr hχ.differentiableAt)).congr_of_eventuallyEq ?_
    filter_upwards [hc] with s hs using Subtype.ext hs
  refine ⟨hcm, ?_⟩
  have hh : inner ℝ e (c t : V) = cos (χ t) := by
    rw [hct, _root_.inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, hen]
    ring
  have hsq : 1 - cos (χ t) ^ 2 = sin (χ t) ^ 2 := by linarith [sin_sq_add_cos_sq (χ t)]
  have hx : inner ℝ e (c t : V) ^ 2 < 1 := by
    rw [hh]
    nlinarith [sin_sq_add_cos_sq (χ t), pow_pos hsin 2]
  have hd : HasDerivAt (fun u : ℝ ↦ (c u : V))
      ((-sin (χ t) * d) • e + (cos (χ t) * d) • n) t :=
    ((hχ.cos.smul_const e).add (hχ.sin.smul_const n)).congr_of_eventuallyEq hc
  apply (isQuadricImmersion_coe_sphere (V := V) (n := m)).injective (c t)
  have hv := IsQuadricImmersion.deriv_comp_eq_mvfderiv_velocity
    (ι := (⟨(↑), contMDiff_coe_sphere⟩ : C^1⟮(𝓡 m), Metric.sphere (0 : V) 1; 𝓘(ℝ, V), V⟯))
    ((contMDiff_coe_sphere (m := 1) (c t)).mdifferentiableAt one_ne_zero) hcm
  simp only [ContMDiffMap.coeFn_mk] at hv
  change deriv (fun u : ℝ ↦ (c u : V)) t = _ at hv
  rw [map_smul, ← hv, hd.deriv, mvfderiv_gradient_arccos_inner_sphere e hx, hh, hsq,
    Real.sqrt_sq hsin.le, hct]
  have hs0 := hsin.ne'
  match_scalars
  · field_simp
    linear_combination d * hsq
  · field_simp

/-- Rotations of the round sphere are smooth. -/
lemma contMDiff_rotationField_sphere (u v : V) :
    ContMDiff (𝓡 m) (𝓡 m).tangent ∞
      (T% (rotationField (𝓡 m) ((↑) : Metric.sphere (0 : V) 1 → V) u v)) := by
  have h := (isIsometricImmersion_coe_sphere (V := V) (n := m)).contMDiff_rotationField
    (k := ∞) (by simp) u v
  simp only [ContMDiffMap.coeFn_mk] at h
  exact h

end

end Sphere

end PseudoRiemannian
