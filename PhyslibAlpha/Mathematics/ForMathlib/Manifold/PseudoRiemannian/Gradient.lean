/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Sharp
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivial
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Perturbation
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The gradient on a pseudo-Riemannian manifold

The gradient `grad f` of a function `f` is the tangent vector metrically equivalent to its
differential, `⟪grad f, v⟫ = df(v)` (O'Neill, Definition 3.47).

## i. Overview

Its characterization, algebraic
rules and regularity hold in every signature, without norms on the tangent fibres. Finite
dimension is used by the musical isomorphism; the metric need not be smooth until the regularity
theorems, where a `C^(n+1)` function and a `C^n` metric give a `C^n` gradient for every
`n : ℕ∞ω`, analytic included.

As with `mfderiv`, the gradient is `0` where the function is not differentiable, so the sum and
product rules carry differentiability hypotheses.

* `PseudoRiemannian.gradient I f x`: the gradient of `f` at `x`.

## ii. Key results

* `PseudoRiemannian.inner_gradient_left`, `gradient_eq_iff`, `gradient_eq_zero_iff`: the pairing
  characterizes the gradient.
* `PseudoRiemannian.gradient_add`, `gradient_smul`, `gradient_mul`, `gradient_comp`: algebraic
  rules, among them `grad (f g) = f grad g + g grad f` (O'Neill, Exercise 3.9(b)).
* `PseudoRiemannian.gradient_add_smul`, `inner_gradient_add_smul`: along a line `f + s g` the
  gradient is affine and `⟪grad f, grad f⟫` is quadratic in `s`.
* `PseudoRiemannian.mvfderiv_inverse_flatEquiv_apply`: `df (g⁻¹ df) = ⟪grad f, grad f⟫`.
* `ContMDiffAt.gradient`, `ContMDiff.gradient`, `ContMDiffOn.gradient`: regularity.

## iii. Table of contents

- A. The gradient on a pseudo-Riemannian manifold

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 3.47 and Exercise 3.9.
-/

/-!
## A. The gradient on a pseudo-Riemannian manifold
-/

open Bundle NormedSpace
open scoped Manifold ContDiff Topology

public noncomputable section

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The gradient of `f` at `x`: the tangent vector metrically equivalent to the differential,
in any signature; `0` where `f` is not differentiable. -/
@[expose] def gradient (f : M → ℝ) (x : M) : TangentSpace I x :=
  PseudoInnerProductSpace.sharpL (TangentSpace I x) (mvfderiv I f x)

variable {I} {f g : M → ℝ} {x : M}

@[simp] lemma pseudoInnerSL_gradient (f : M → ℝ) (x : M) :
    PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (gradient I f x) = mvfderiv I f x :=
  PseudoInnerProductSpace.pseudoInnerSL_sharpL _

@[simp] lemma inner_gradient_left (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    pseudoInner ℝ (gradient I f x) v = mvfderiv I f x v :=
  PseudoInnerProductSpace.pseudoInner_sharpL_left _ _

@[simp] lemma inner_gradient_right (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    pseudoInner ℝ v (gradient I f x) = mvfderiv I f x v :=
  PseudoInnerProductSpace.pseudoInner_sharpL_right _ _

/-- The differential pairing uniquely specifies the gradient by nondegeneracy. -/
lemma gradient_eq_iff {v : TangentSpace I x} :
    gradient I f x = v ↔ ∀ w, pseudoInner ℝ v w = mvfderiv I f x w := by
  constructor
  · rintro rfl
    exact inner_gradient_left f x
  · intro h
    apply (PseudoInnerProductSpace.flatEquiv ℝ (TangentSpace I x)).injective
    apply ContinuousLinearMap.ext
    intro w
    simpa only [PseudoInnerProductSpace.flatEquiv_apply, inner_gradient_left] using (h w).symm

/-- Raising an index is injective even in indefinite signature. -/
lemma gradient_eq_zero_iff : gradient I f x = 0 ↔ mvfderiv I f x = 0 := by
  rw [gradient_eq_iff]
  simp only [pseudoInner_zero_left]
  constructor
  · intro h
    exact ContinuousLinearMap.ext fun w ↦ (h w).symm
  · intro h w
    rw [h]
    rfl

@[simp] lemma gradient_const (c : ℝ) : gradient I (fun _ : M ↦ c) = 0 := by
  funext x
  simp [gradient, mvfderiv_const]

@[simp] lemma gradient_zero : gradient I (0 : M → ℝ) = 0 :=
  gradient_const 0

/-- The gradient follows the differential's zero convention at nondifferentiable points. -/
lemma gradient_zero_of_not_mdifferentiableAt (hf : ¬ MDifferentiableAt I 𝓘(ℝ) f x) :
    gradient I f x = 0 := by
  simp [gradient, mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf]

@[simp] lemma gradient_neg (f : M → ℝ) : gradient I (-f) = -gradient I f := by
  funext x
  simp [gradient]

lemma gradient_add (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    gradient I (f + g) x = gradient I f x + gradient I g x := by
  simp [gradient, mvfderiv_add hf hg]

lemma gradient_sub (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    gradient I (f - g) x = gradient I f x - gradient I g x := by
  simp [gradient, mvfderiv_sub hf hg]

lemma gradient_smul (c : ℝ) :
    gradient I (c • f) x = c • gradient I f x := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ) f x
  · simp only [gradient, mvfderiv, const_smul_mfderiv hf c]
    change PseudoInnerProductSpace.sharpL (TangentSpace I x) (c • mvfderiv I f x) = _
    exact map_smul _ _ _
  · by_cases hc : c = 0
    · simp [hc]
    · have hcf : ¬ MDifferentiableAt I 𝓘(ℝ) (c • f) x := by
        intro hcf
        exact hf (by simpa [smul_smul, hc] using hcf.const_smul c⁻¹)
      rw [gradient_zero_of_not_mdifferentiableAt hcf,
        gradient_zero_of_not_mdifferentiableAt hf, smul_zero]

lemma gradient_mul (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    gradient I (f * g) x = f x • gradient I g x + g x • gradient I f x := by
  simp [gradient, mvfderiv_mul hf hg]

/-- The scalar **chain rule** for the gradient, in every signature. -/
lemma gradient_comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f x))
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    gradient I (φ ∘ f) x = φ' • gradient I f x := by
  apply gradient_eq_iff.mpr
  intro w
  rw [pseudoInner_smul_left, inner_gradient_left,
    mvfderiv_comp x hφ.differentiableAt.mdifferentiableAt hf,
    ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, hφ.hasFDerivAt.fderiv]
  change φ' * (mvfderiv I f x w) = (mvfderiv I f x w) * φ'
  exact mul_comm _ _

/-- The gradient of `√|f|` away from the zero level. The sign retains timelike as well as
spacelike radial directions in an indefinite metric. -/
lemma gradient_sqrt_abs (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hx : f x ≠ 0) :
    gradient I (fun y ↦ √|f y|) x =
      ((SignType.sign (f x) : ℝ) / (2 * √|f x|)) • gradient I f x := by
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_comm] using
    gradient_comp ((Real.hasDerivAt_sqrt (abs_ne_zero.mpr hx)).comp (f x)
      (hasDerivAt_abs hx)) hf

/-- The gradient along `f + s g`, at a point where both are differentiable. -/
lemma gradient_add_smul (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (s : ℝ) :
    gradient I (f + s • g) x = gradient I f x + s • gradient I g x := by
  rw [gradient_add hf (hg.const_smul s), gradient_smul]

/-- The square of the gradient along `f + s g` is a quadratic polynomial in `s`:
`⟪∇(f + s g), ∇(f + s g)⟫ = ⟪∇f, ∇f⟫ + 2 s ⟪∇f, ∇g⟫ + s² ⟪∇g, ∇g⟫`. -/
lemma inner_gradient_add_smul (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (s : ℝ) :
    pseudoInner ℝ (gradient I (f + s • g) x) (gradient I (f + s • g) x) =
      pseudoInner ℝ (gradient I f x) (gradient I f x) +
        2 * s * pseudoInner ℝ (gradient I f x) (gradient I g x) +
          s ^ 2 * pseudoInner ℝ (gradient I g x) (gradient I g x) := by
  rw [gradient_add_smul hf hg, pseudoInner_add_left,
    pseudoInner_add_right, pseudoInner_add_right,
    real_pseudoInner_smul_left, real_pseudoInner_smul_left,
    pseudoInner_smul_right, pseudoInner_smul_right,
    real_pseudoInner_comm (gradient I f x) (gradient I g x)]
  ring

/-- At the metric, the inverse form on the differential is the square of the gradient:
`df (g⁻¹ df) = ⟪∇f, ∇f⟫`. -/
lemma mvfderiv_inverse_flatEquiv_apply (f : M → ℝ) (x : M) :
    mvfderiv I f x ((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)).inverse (mvfderiv I f x)) =
        pseudoInner ℝ (gradient I f x) (gradient I f x) := by
  rw [PseudoInnerProductSpace.inverse_flatEquiv, inner_gradient_left]
  rfl

section Regularity

variable [IsManifold I 1 M] {n : ℕ∞ω}
  [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)]

/-- Raising the `C^n` differential of a `C^(n+1)` function preserves its regularity. -/
lemma _root_.ContMDiffAt.gradient (hf : ContMDiffAt I 𝓘(ℝ) (n + 1) f x) :
    ContMDiffAt I (I.tangent) n (T% (gradient I f)) x :=
  (CovariantDerivative.contMDiffAt_trivial hf).sharpL_bundle

/-- The gradient of a `C^(n+1)` function is `C^n`, including smooth and analytic orders. -/
lemma _root_.ContMDiff.gradient (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    ContMDiff I (I.tangent) n (T% (gradient I f)) :=
  fun x ↦ (hf x).gradient

/-- On an open set, the gradient loses one derivative and preserves the metric's regularity. -/
lemma _root_.ContMDiffOn.gradient {s : Set M}
    (hf : ContMDiffOn I 𝓘(ℝ) (n + 1) f s) (hs : IsOpen s) :
    ContMDiffOn I (I.tangent) n (T% (gradient I f)) s :=
  fun _ hx ↦ (hf.contMDiffAt (hs.mem_nhds hx)).gradient.contMDiffWithinAt

end Regularity

section Differentiability

variable [IsManifold I 1 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- A `C²` function has a differentiable gradient for a `C¹` metric. -/
lemma _root_.ContMDiffAt.mdifferentiableAt_gradient
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    MDifferentiableAt I (I.tangent) (T% (gradient I f)) x :=
  (hf.gradient (n := 1)).mdifferentiableAt one_ne_zero

/-- A `C²` function has a differentiable gradient for a `C¹` metric. -/
lemma _root_.ContMDiff.mdifferentiable_gradient
    (hf : ContMDiff I 𝓘(ℝ) 2 f) : MDifferentiable I (I.tangent) (T% (gradient I f)) :=
  fun x ↦ (hf x).mdifferentiableAt_gradient

end Differentiability

end PseudoRiemannian
