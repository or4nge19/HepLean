/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Acceleration
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# The flat connection on the tangent bundle of a vector space

The flat connection on the tangent bundle of a normed space `E` is the flat covariant derivative
of the global trivialization of `TE`: the ordinary derivative, after identifying each tangent
space with `E`.

## i. Overview

It is `C^n` for every `n`, and torsion-free when `E` is complete. For
finite-dimensional `E` over a complete field, its local connection form in that trivialization
vanishes and the acceleration of a curve is its ordinary second derivative.

* `CovariantDerivative.trivialTangent`: the flat connection on `TE`.

**Implementation notes**

`TE` and the trivial bundle `E × E` carry different total-space instances, so the flat
connection is built on `TE` directly rather than transported from `CovariantDerivative.trivial`.

## ii. Key results

* `CovariantDerivative.trivialTangent_apply`: the flat connection is the ordinary derivative.
* `CovariantDerivative.acceleration_trivialTangent`: its acceleration is the second derivative.
* `CovariantDerivative.torsion_trivialTangent_eq_zero`: it is torsion-free.

## iii. Table of contents

- A. The flat connection on the tangent bundle of a vector space

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion`
-/

/-!
## A. The flat connection on the tangent bundle of a vector space
-/

public noncomputable section

open Bundle NormedSpace
open scoped Manifold ContDiff

namespace CovariantDerivative

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The *flat connection* on the tangent bundle of a normed space. -/
@[expose] def trivialTangent :
    CovariantDerivative 𝓘(𝕜, E) E (TangentSpace 𝓘(𝕜, E) : E → Type _) where
  toFun := (trivializationAt E (TangentSpace 𝓘(𝕜, E)) (0 : E)).flatCovariantDerivative 𝓘(𝕜, E)
  isCovariantDerivativeOnUniv := by
    have he : (trivializationAt E (TangentSpace 𝓘(𝕜, E)) (0 : E)).baseSet = Set.univ := by
      rw [TangentBundle.trivializationAt_baseSet]
      rfl
    let e := trivializationAt E (TangentSpace 𝓘(𝕜, E)) (0 : E)
    exact he ▸ e.isCovariantDerivativeOn_flatCovariantDerivative (I := 𝓘(𝕜, E))

variable {𝕜 E}

/-- The flat connection is the ordinary derivative, after identifying tangent spaces with `E`. -/
lemma trivialTangent_apply (X : ∀ x : E, TangentSpace 𝓘(𝕜, E) x)
    (x : E) (v : TangentSpace 𝓘(𝕜, E) x) :
    trivialTangent 𝕜 E X x v = (fromTangentSpace (𝕜 := 𝕜) x).symm
      (fderiv 𝕜 (fun y ↦ fromTangentSpace (𝕜 := 𝕜) y (X y)) x
        (fromTangentSpace (𝕜 := 𝕜) x v)) := by
  change (trivializationAt E (TangentSpace 𝓘(𝕜, E)) (0 : E)).flatCovariantDerivative
    𝓘(𝕜, E) X x v = _
  simp only [Trivialization.flatCovariantDerivative, TangentBundle.symmL_model_space,
    TangentBundle.continuousLinearMapAt_model_space, mvfderiv_eq_fderiv]
  rfl

/-- The flat connection is `C^n` for every `n`, including `ω`. -/
instance contMDiffCovariantDerivative_trivialTangent (n : ℕ∞ω) :
    ContMDiffCovariantDerivative (trivialTangent 𝕜 E) n where
  contMDiff := by
    have : ContMDiffVectorBundle (n + 1) E (TangentSpace 𝓘(𝕜, E) : E → Type _) 𝓘(𝕜, E) :=
      ContMDiffVectorBundle.of_le (n := ω) le_top
    have he : (trivializationAt E (TangentSpace 𝓘(𝕜, E)) (0 : E)).baseSet = Set.univ := by
      rw [TangentBundle.trivializationAt_baseSet]
      rfl
    let e := trivializationAt E (TangentSpace 𝓘(𝕜, E)) (0 : E)
    exact he ▸ e.contMDiffCovariantDerivativeOn_flatCovariantDerivative

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]


/-- The flat connection has zero local connection form in the global trivialization. -/
lemma localConnectionForm_trivialTangent (x : E) (w : TangentSpace 𝓘(𝕜, E) x) :
    localConnectionForm 𝓘(𝕜, E) (trivializationAt E (TangentSpace 𝓘(𝕜, E)) (0 : E))
      (trivialTangent 𝕜 E).isCovariantDerivativeOn x w = 0 := by
  let e := trivializationAt E (TangentSpace 𝓘(𝕜, E)) (0 : E)
  have hx : x ∈ e.baseSet := by
    change x ∈ (trivializationAt E (TangentSpace 𝓘(𝕜, E)) (0 : E)).baseSet
    rw [TangentBundle.trivializationAt_baseSet]
    trivial
  have h := localConnectionForm_symmL 𝓘(𝕜, E) e
    (trivialTangent 𝕜 E).isCovariantDerivativeOn hx (e.continuousLinearMapAt 𝕜 x w)
  rw [e.symmL_continuousLinearMapAt hx] at h
  change localConnectionForm 𝓘(𝕜, E) e _ x w =
    e.flatCovariantDerivative 𝓘(𝕜, E) (fun y ↦ e.symmL 𝕜 y
      (e.continuousLinearMapAt 𝕜 x w)) x at h
  rw [e.flatCovariantDerivative_symmL_const _ hx] at h
  exact h

/-- For the flat connection, the acceleration of a curve `C²` at `t` is its second
derivative. -/
lemma acceleration_trivialTangent (γ : C^1⟮𝓘(𝕜), 𝕜; 𝓘(𝕜, E), E⟯) {t : 𝕜}
    (hγ : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜, E) 2 γ t) :
    (trivialTangent 𝕜 E).acceleration γ t =
      (fromTangentSpace (𝕜 := 𝕜) (γ t)).symm (deriv (deriv γ) t) := by
  let e := trivializationAt E (TangentSpace 𝓘(𝕜, E)) (0 : E)
  have ht : γ t ∈ e.baseSet := by
    change γ t ∈ (trivializationAt E (TangentSpace 𝓘(𝕜, E)) (0 : E)).baseSet
    rw [TangentBundle.trivializationAt_baseSet]
    trivial
  rw [acceleration_eq_localConnectionForm _ γ e ht hγ]
  change e.symmL 𝕜 (γ t)
      (deriv (fun u ↦ e.continuousLinearMapAt 𝕜 (γ u)
        (show TangentSpace 𝓘(𝕜, E) (γ u) from (velocity 𝓘(𝕜, E) γ u).2)) t) +
    localConnectionForm 𝓘(𝕜, E) e _ (γ t)
      (show TangentSpace 𝓘(𝕜, E) (γ t) from (velocity 𝓘(𝕜, E) γ t).2)
      (show TangentSpace 𝓘(𝕜, E) (γ t) from (velocity 𝓘(𝕜, E) γ t).2) = _
  rw [localConnectionForm_trivialTangent]
  have hread : (fun u ↦ e.continuousLinearMapAt 𝕜 (γ u) (velocity 𝓘(𝕜, E) γ u).2) =
      deriv γ := by
    funext u
    rw [velocity_model_space]
    change (trivializationAt E (TangentSpace 𝓘(𝕜, E)) (0 : E)).continuousLinearMapAt
      𝕜 (γ u) ((fromTangentSpace (𝕜 := 𝕜) (γ u)).symm (deriv γ u)) = deriv γ u
    rw [TangentBundle.continuousLinearMapAt_model_space]
    rfl
  rw [hread]
  change e.symmL 𝕜 (γ t) (deriv (deriv γ) t) + 0 = _
  rw [add_zero]
  exact congrArg (fun A : E →L[𝕜] E ↦ A (deriv (deriv γ) t))
    (TangentBundle.symmL_model_space (𝕜 := 𝕜) (0 : E) (γ t))

/-- The flat tangent connection has no torsion. -/
lemma torsion_trivialTangent_eq_zero [CompleteSpace E] : (trivialTangent 𝕜 E).torsion = 0 := by
  rw [torsion_eq_zero_iff]
  intro X Y x _ _
  rw [trivialTangent_apply, trivialTangent_apply, ← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_eq_lieBracketWithin]
  let X' : E → E := fun y ↦ fromTangentSpace (𝕜 := 𝕜) y (X y)
  let Y' : E → E := fun y ↦ fromTangentSpace (𝕜 := 𝕜) y (Y y)
  change fderiv 𝕜 Y' x (X' x) - fderiv 𝕜 X' x (Y' x) =
    fderivWithin 𝕜 Y' Set.univ x (X' x) - fderivWithin 𝕜 X' Set.univ x (Y' x)
  rw [fderivWithin_univ, fderivWithin_univ]

end CovariantDerivative
