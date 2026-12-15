/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Signature

/-!
# Coercivity and transport of the signature of a continuous bilinear form

## i. Overview

Companions to the perturbation results of `PseudoInnerProductSpace.Signature`, for the quadratic
form `b.toBilinForm.toQuadraticMap` (`v ↦ b v v`) of a continuous bilinear map `b`.

## ii. Key results

* `ContinuousLinearMap.exists_pos_forall_le_of_posDef`: positive definiteness on a subspace of a
  finite-dimensional space is coercivity, `ε ‖v‖ ^ 2 ≤ b v v`.
* `ContinuousLinearMap.eventually_radical_eq_bot`, `ContinuousLinearMap.eventually_sigPos_eq`:
  nondegeneracy and the positive inertia index are locally constant at a nondegenerate form
  (both read off `ContinuousLinearMap.eventually_sigNeg_eq`).
* `ContinuousLinearMap.sigNeg_toQuadraticMap_of_congr`,
  `ContinuousLinearMap.radical_toQuadraticMap_eq_bot_of_congr`: transport along a linear
  equivalence intertwining two forms.

## iii. Table of contents

- A. Coercivity and transport of the signature of a continuous bilinear form

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Signature`
-/

/-!
## A. Coercivity and transport of the signature of a continuous bilinear form
-/

@[expose] public section

open Filter Module Metric QuadraticMap
open scoped Topology

namespace ContinuousLinearMap

section Perturbation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {b : F →L[ℝ] F →L[ℝ] ℝ}

/-- Positive definiteness on a subspace is quantitative: `ε ‖v‖ ^ 2 ≤ b v v` for some `ε > 0`,
by compactness of the unit sphere and homogeneity. -/
lemma exists_pos_forall_le_of_posDef (b : F →L[ℝ] F →L[ℝ] ℝ) {V : Submodule ℝ F}
    (hV₀ : (b.toBilinForm.toQuadraticMap.restrict V).PosDef) :
    ∃ ε > 0, ∀ v : V, ε * ‖(v : F)‖ ^ 2 ≤ b v v := by
  have hV (v : V) (hv : v ≠ 0) : 0 < b (v : F) (v : F) := by simpa using hV₀ v hv
  have hcont : Continuous fun v : V ↦ b (v : F) (v : F) :=
    (b.continuous.comp continuous_subtype_val).clm_apply continuous_subtype_val
  rcases subsingleton_or_nontrivial V with _ | _
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    simp [Subsingleton.elim v 0]
  obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
  have hv₀ne : v₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨v₀, hv₀⟩
  refine ⟨b (v₀ : F) (v₀ : F), hV v₀ hv₀ne, fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvn : (0 : ℝ) < ‖(v : F)‖ := by simpa using norm_pos_iff.mpr hv
  have hu : ‖(v : F)‖⁻¹ • v ∈ sphere (0 : V) 1 := by
    simp only [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (by simpa using hvn.ne')
  have hscale : b ((‖(v : F)‖⁻¹ • v : V) : F) ((‖(v : F)‖⁻¹ • v : V) : F) =
      (‖(v : F)‖ ^ 2)⁻¹ * b (v : F) (v : F) := by
    simp only [Submodule.coe_smul, map_smul, smul_apply, smul_eq_mul]
    ring
  calc b (v₀ : F) (v₀ : F) * ‖(v : F)‖ ^ 2
      ≤ (‖(v : F)‖ ^ 2)⁻¹ * b (v : F) (v : F) * ‖(v : F)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hscale ▸ hmin hu) (by positivity)
    _ = b (v : F) (v : F) := by field_simp

/-- Nondegeneracy is an open condition on a continuous bilinear form. -/
lemma eventually_radical_eq_bot (hb : b.toBilinForm.toQuadraticMap.radical = ⊥) :
    ∀ᶠ c in 𝓝 b, c.toBilinForm.toQuadraticMap.radical = ⊥ :=
  (eventually_sigNeg_eq hb).mono fun _ h ↦ h.1

/-- The positive inertia index is locally constant at a nondegenerate form. -/
lemma eventually_sigPos_eq (hb : b.toBilinForm.toQuadraticMap.radical = ⊥) :
    ∀ᶠ c in 𝓝 b, sigPos c.toBilinForm.toQuadraticMap = sigPos b.toBilinForm.toQuadraticMap :=
  (eventually_sigNeg_eq hb).mono fun _ h ↦ h.2.1

end Perturbation

section Congr

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- A linear equivalence intertwining two continuous bilinear forms preserves `sigNeg`. -/
lemma sigNeg_toQuadraticMap_of_congr (b : X →L[ℝ] X →L[ℝ] ℝ) (b' : Y →L[ℝ] Y →L[ℝ] ℝ)
    (φ : X ≃ₗ[ℝ] Y) (h : ∀ u w : X, b' (φ u) (φ w) = b u w) :
    sigNeg b.toBilinForm.toQuadraticMap = sigNeg b'.toBilinForm.toQuadraticMap :=
  QuadraticMap.Equivalent.sigNeg_eq ⟨{ toLinearEquiv := φ, map_app' := fun m ↦ h m m }⟩

/-- A linear equivalence intertwining two continuous bilinear forms transports nondegeneracy. -/
lemma radical_toQuadraticMap_eq_bot_of_congr (b : X →L[ℝ] X →L[ℝ] ℝ) (b' : Y →L[ℝ] Y →L[ℝ] ℝ)
    (φ : X ≃ₗ[ℝ] Y) (h : ∀ u w : X, b' (φ u) (φ w) = b u w)
    (hb : b.toBilinForm.toQuadraticMap.radical = ⊥) :
    b'.toBilinForm.toQuadraticMap.radical = ⊥ := by
  rw [← QuadraticMap.IsometryEquiv.map_radical (Q := b.toBilinForm.toQuadraticMap)
    { toLinearEquiv := φ, map_app' := fun m ↦ h m m }, hb, Submodule.map_bot]

end Congr

end ContinuousLinearMap
