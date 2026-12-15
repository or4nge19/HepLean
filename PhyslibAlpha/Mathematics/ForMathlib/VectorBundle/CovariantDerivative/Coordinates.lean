/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.OpenSubset
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Abel

/-!
# Covariant derivatives on open subsets of normed spaces

A field of continuous bilinear maps specifies a connection in the coordinate frame.

## i. Overview

In the canonical tangent trivialization, a covariant derivative is the ordinary derivative
plus a bilinear correction. Evaluating the connection on constant vector fields recovers
the correction. The commutator along constant directions acts by the curvature endomorphism
on the value of the field. The torsion is `T(u, v) = Γ(u, v) - Γ(v, u)`.

## ii. Key results

- `CovariantDerivative.ofChristoffel` constructs a connection from its coefficients.
- `CovariantDerivative.torsion_apply_const` computes the torsion on constant fields.
- `CovariantDerivative.eq_of_apply_const` determines the connection on differentiable fields.
- `CovariantDerivative.ofChristoffel_commutator` computes curvature in a coordinate frame.

## iii. Table of contents

- A. Connections in the coordinate frame
- B. Curvature in the coordinate frame

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Chapter 3.
  [ref: oneill_1983_semi_riemannian]

-/

@[expose] public section

open scoped Manifold
open Bundle FiberBundle TopologicalSpace.Opens

namespace CovariantDerivative

/-!

## A. Connections in the coordinate frame

-/

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {U : TopologicalSpace.Opens E}

local notation "𝓙" => 𝓘(𝕜, E)

/-- In the coordinate frame a vector field is differentiable iff its values are. -/
lemma mdifferentiableAt_vectorField_iff (Y : ∀ y : U, TangentSpace 𝓙 y) (x : U) :
    MDifferentiableAt 𝓙 ((𝓙).prod 𝓙) (T% Y) x ↔ MDifferentiableAt 𝓙 𝓙 (fun y ↦ (Y y : E)) x := by
  refine (mdifferentiableAt_section 𝓙 Y).trans ?_
  have he (y : U) : (trivializationAt E (TangentSpace 𝓙) x ⟨y, Y y⟩).2 = Y y := by
    exact (symm_trivializationAt_apply (𝕜 := 𝕜) x y _).symm.trans
      (Trivialization.symm_apply_apply_mk _ (mem_chart_source E y) (Y y))
  simp only [he]

/-- The connection with coefficients `Γ` in the canonical frame of an open set. -/
noncomputable def ofChristoffel (Γ : U → E →L[𝕜] E →L[𝕜] E) :
    CovariantDerivative 𝓙 E (TangentSpace 𝓙 : U → Type _) where
  toFun Y x :=
    let D : E →L[𝕜] E := mvfderiv 𝓙 (fun y ↦ (Y y : E)) x
    D + (Γ x).flip (Y x)
  isCovariantDerivativeOnUniv := by
    constructor
    · intro Y Z x hY hZ _
      have h := mvfderiv_add ((mdifferentiableAt_vectorField_iff Y x).mp hY)
        ((mdifferentiableAt_vectorField_iff Z x).mp hZ)
      refine Eq.trans (congrArg₂ (fun A B : E →L[𝕜] E ↦ A + B) h
        (map_add (Γ x).flip (Y x) (Z x))) ?_
      exact add_add_add_comm _ _ _ _
    · intro Y g x hY hg _
      have h := mvfderiv_smul hg ((mdifferentiableAt_vectorField_iff Y x).mp hY)
      refine Eq.trans (congrArg₂ (fun A B : E →L[𝕜] E ↦ A + B) h
        (map_smul (Γ x).flip (g x) (Y x))) ?_
      let D : E →L[𝕜] E := mvfderiv 𝓙 (fun y ↦ (Y y : E)) x
      let B : E →L[𝕜] E := (mvfderiv 𝓙 g x).smulRight (Y x)
      exact (add_right_comm (g x • D) B (g x • (Γ x).flip (Y x))).trans
        (congrArg (· + B) (smul_add (g x) D ((Γ x).flip (Y x))).symm)

/-- The covariant derivative is the ordinary derivative plus a correction in the value of
the field. The first slot of `Γ` is the direction of differentiation. -/
lemma ofChristoffel_apply (Γ : U → E →L[𝕜] E →L[𝕜] E) (Y : U → E) (x : U) (u : E) :
    ofChristoffel Γ Y x u = mvfderiv 𝓙 Y x u + Γ x u (Y x) := rfl

/-- The connection coefficients are recovered by evaluating on constant fields. -/
lemma ofChristoffel_apply_const (Γ : U → E →L[𝕜] E →L[𝕜] E) (x : U) (u v : E) :
    ofChristoffel Γ (fun _ ↦ v) x u = Γ x u v := by
  have h := ofChristoffel_apply Γ (fun _ ↦ v) x u
  rw [mvfderiv_const] at h
  exact h.trans (zero_add (Γ x u v))

section FiniteDimension

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]

/-- In a coordinate frame the torsion is `T(u, v) = Γ(u, v) - Γ(v, u)`. -/
lemma torsion_apply_const [CompleteSpace E]
    (cov : CovariantDerivative 𝓙 E (TangentSpace 𝓙 : U → Type _))
    (x : U) (u v : E) :
    cov.torsion x u v = (cov (fun _ ↦ v) x u : E) - (cov (fun _ ↦ u) x v : E) := by
  let a : TangentSpace 𝓙 x := u
  let b : TangentSpace 𝓙 x := v
  have h := cov.torsion_apply_eq_extend a b
  simp only [extend_eq_const] at h
  rw [mlieBracket_const (𝕜 := 𝕜) u v x, sub_zero] at h
  exact h

/-- Two connections that agree on constant fields at a point agree on every field
differentiable there. The difference is tensorial in the field being differentiated. -/
lemma eq_of_apply_const
    (cov cov' : CovariantDerivative 𝓙 E (TangentSpace 𝓙 : U → Type _))
    (x : U) (h : ∀ u v : E, cov (fun _ ↦ v) x u = cov' (fun _ ↦ v) x u)
    {Y : ∀ y : U, TangentSpace 𝓙 y}
    (hY : MDifferentiableAt 𝓙 ((𝓙).prod 𝓙) (T% Y) x) :
    cov Y x = cov' Y x := by
  let v : E := Y x
  let Z : ∀ y : U, TangentSpace 𝓙 y := fun _ ↦ v
  have hZ := (mdifferentiableAt_vectorField_iff Z x).mpr
    (mdifferentiableAt_const (c := v))
  have eq := IsCovariantDerivativeOn.difference_apply cov.isCovariantDerivativeOnUniv
    cov'.isCovariantDerivativeOnUniv (Set.mem_univ x) (σ := Y) hY
  have ec := IsCovariantDerivativeOn.difference_apply cov.isCovariantDerivativeOnUniv
    cov'.isCovariantDerivativeOnUniv (Set.mem_univ x) (σ := Z) hZ
  have he : cov Z x = cov' Z x := ContinuousLinearMap.ext fun u => h u (Y x)
  exact sub_eq_zero.mp (eq.symm.trans (ec.trans (sub_eq_zero.mpr he)))

end FiniteDimension

/-!

## B. Curvature in the coordinate frame

The directions are constant, so their Lie bracket vanishes.

-/

/-- Restricting the field and the coefficients to an open patch preserves the ambient
formula for the connection. -/
lemma ofChristoffel_restrict_apply (Γ : E → E →L[𝕜] E →L[𝕜] E) (Y : E → E) (x : U) (u : E) :
    ofChristoffel (Γ ∘ (Subtype.val : U → E)) (Y ∘ Subtype.val) x u =
      fderiv 𝕜 Y x.val u + Γ x u (Y x) := by
  rw [ofChristoffel_apply, mvfderiv, mfderiv_comp_subtypeVal, mfderiv_eq_fderiv]
  rfl

/-- Two derivatives along constant fields contain the ordinary second derivative, the
derivative of the coefficients, and three connection terms. -/
lemma ofChristoffel_apply_apply {Γ : E → E →L[𝕜] E →L[𝕜] E} {Y : E → E} {x : U}
    (hΓ : DifferentiableAt 𝕜 Γ x.val) (hY : DifferentiableAt 𝕜 Y x.val)
    (hD : DifferentiableAt 𝕜 (fderiv 𝕜 Y) x.val) (u v : E) :
    let cov := ofChristoffel (Γ ∘ (Subtype.val : U → E))
    cov (fun y ↦ cov (Y ∘ Subtype.val) y v) x u =
      fderiv 𝕜 (fderiv 𝕜 Y) x.val u v + fderiv 𝕜 Γ x.val u v (Y x) +
        Γ x v (fderiv 𝕜 Y x.val u) + Γ x u (fderiv 𝕜 Y x.val v + Γ x v (Y x)) := by
  let Z := fun y ↦ fderiv 𝕜 Y y v + Γ y v (Y y)
  have he : (fun y : U ↦ ofChristoffel (Γ ∘ (Subtype.val : U → E))
      (Y ∘ Subtype.val) y v) = Z ∘ Subtype.val :=
    funext fun y ↦ ofChristoffel_restrict_apply Γ Y y v
  dsimp only
  rw [he, ofChristoffel_restrict_apply]
  have hv := hΓ.clm_apply (differentiableAt_const v)
  dsimp only [Z]
  rw [fderiv_fun_add (hD.clm_apply (differentiableAt_const v)) (hv.clm_apply hY),
    fderiv_clm_apply hD (differentiableAt_const v), fderiv_clm_apply hv hY,
    fderiv_clm_apply hΓ (differentiableAt_const v)]
  simp [add_assoc, add_comm, add_left_comm]
  rfl

section Curvature

open ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Curvature of a connection form in a trivialization. At a point of differentiability
the difference `D(u, v) - D(v, u)` for the derivative `D` gives the exterior derivative.
The two compositions give its commutator. The fibre need not be the model space of the base. -/
noncomputable def curvatureOfChristoffel (Γ : E → E →L[𝕜] F →L[𝕜] F) (x : E) :
    E →L[𝕜] E →L[𝕜] F →L[𝕜] F :=
  let D := fderiv 𝕜 Γ x
  let A := (compL 𝕜 F F F).bilinearComp (Γ x) (Γ x)
  D - D.flip + A - A.flip

/-- The order of the directional derivatives fixes the sign of the curvature. -/
lemma curvatureOfChristoffel_apply (Γ : E → E →L[𝕜] F →L[𝕜] F) (x u v : E) (w : F) :
    curvatureOfChristoffel Γ x u v w =
      fderiv 𝕜 Γ x u v w - fderiv 𝕜 Γ x v u w +
        Γ x u (Γ x v w) - Γ x v (Γ x u w) := rfl

end Curvature

/-- In a coordinate frame the curvature depends on the value of the field alone.
Symmetry of the second derivative cancels the top order terms. No metric or symmetry
of the connection coefficients is needed. -/
lemma ofChristoffel_commutator {Γ : E → E →L[𝕜] E →L[𝕜] E} {Y : E → E} {x : U}
    (hΓ : DifferentiableAt 𝕜 Γ x.val) (hY : DifferentiableAt 𝕜 Y x.val)
    (hD : DifferentiableAt 𝕜 (fderiv 𝕜 Y) x.val) (hs : IsSymmSndFDerivAt 𝕜 Y x.val)
    (u v : E) :
    let cov := ofChristoffel (Γ ∘ (Subtype.val : U → E))
    cov (fun y ↦ cov (Y ∘ Subtype.val) y v) x u -
      cov (fun y ↦ cov (Y ∘ Subtype.val) y u) x v =
      curvatureOfChristoffel Γ x.val u v (Y x) := by
  dsimp only
  rw [curvatureOfChristoffel_apply]
  rw [ofChristoffel_apply_apply hΓ hY hD u v, ofChristoffel_apply_apply hΓ hY hD v u,
    hs u v, map_add, map_add]
  abel

end CovariantDerivative
