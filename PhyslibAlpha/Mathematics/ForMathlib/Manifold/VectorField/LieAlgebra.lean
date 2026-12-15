/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Lie.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.Leibniz
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Mixed

/-!
# The Lie algebra of vector fields

The `C^n` vector fields on a manifold of class `n` form a Lie algebra over `𝕜` under
`VectorField.mlieBracket` (`ContMDiffSection.instLieRing`, `ContMDiffSection.instLieAlgebra`)
when the bracket preserves the regularity, `n + 1 ≤ n`, and the fields have symmetric second
derivatives, `minSmoothness 𝕜 2 ≤ n`.

## i. Overview

The two conditions together are `minSmoothness 𝕜 ∞ ≤ n`
(`minSmoothness_infty_le_iff`): `n` is `∞` or `ω` over `ℝ` or `ℂ`, and `ω` over other fields. The
model space need not be complete.

**Implementation notes**

The condition is the instance argument `[Fact (minSmoothness 𝕜 ∞ ≤ n)]`, with instances at `∞`
over `ℝ` or `ℂ` and at `ω`, as `[Fact (1 ≤ p)]` is for `MeasureTheory.Lp`; a class of its own, like
`ENat.LEInfty`, pays only for a family of exponents. `Fact (n + 1 ≤ n)` alone is not enough: over a
field other than `ℝ` or `ℂ` the Jacobi identity uses the symmetry of second derivatives, which is
available only at class `ω`. The bilinearity laws read the bracket at the centre of its chart, where
the representative of a differentiable field is differentiable without inverting a derivative;
`VectorField.mlieBracket_add_left` and its companions assume a complete model space.

## ii. Key results

* `minSmoothness_infty_le_iff`: `minSmoothness 𝕜 ∞ ≤ n` iff `n + 1 ≤ n` and
  `minSmoothness 𝕜 2 ≤ n`.
* `VectorField.mlieBracket_add_left'`, `VectorField.mlieBracket_add_right'`,
  `VectorField.mlieBracket_const_smul_right'`: bilinearity of the bracket at a point.
* `ContMDiffSection.instLieRing`, `ContMDiffSection.instLieAlgebra`: the Lie algebra of `C^n`
  vector fields.

## iii. Table of contents

- A. The Lie algebra of vector fields

## iv. References

* `Mathlib.Algebra.Lie.Basic`
-/

/-!
## A. The Lie algebra of vector fields
-/

public section

noncomputable section

open Bundle Set Filter VectorField
open scoped ContDiff Manifold Topology

section minSmoothness

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}

/-- An exponent is at least `minSmoothness 𝕜 ∞` iff it is closed under successor and at least
`minSmoothness 𝕜 2`. -/
lemma minSmoothness_infty_le_iff :
    minSmoothness 𝕜 ∞ ≤ n ↔ n + 1 ≤ n ∧ minSmoothness 𝕜 2 ≤ n := by
  refine ⟨fun h ↦ ⟨?_, (minSmoothness_monotone ENat.LEInfty.out).trans h⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hn : ((⊤ : ℕ∞) : ℕ∞ω) ≤ n := le_minSmoothness.trans h
    induction n using WithTop.recTopCoe with
    | top => exact le_top
    | coe m =>
      obtain rfl : m = ⊤ := top_le_iff.1 (WithTop.coe_le_coe.1 hn)
      exact ENat.coe_top_add_one.le
  · by_cases hk : IsRCLikeNormedField 𝕜
    · rw [minSmoothness_of_isRCLikeNormedField (h := hk)]
      induction n using WithTop.recTopCoe with
      | top => exact le_top
      | coe m =>
        refine WithTop.coe_le_coe.2 (top_le_iff.2 (by_contra fun hm ↦ ?_))
        have h1' : m + 1 ≤ m := by exact_mod_cast h1
        exact lt_irrefl m ((ENat.add_one_le_iff hm).1 h1')
    · rw [minSmoothness_of_not_isRCLikeNormedField hk] at h2 ⊢
      exact h2

/-- An exponent at least `minSmoothness 𝕜 ∞` is nonzero, so its `C^n` maps are differentiable. -/
lemma ne_zero_of_minSmoothness_infty_le (h : minSmoothness 𝕜 ∞ ≤ n) : n ≠ 0 := by
  rintro rfl
  simpa using (le_minSmoothness.trans h : ((⊤ : ℕ∞) : ℕ∞ω) ≤ 0)

end minSmoothness

/-- Over `ℝ` or `ℂ`, `minSmoothness 𝕜 ∞ ≤ ∞`, so the smooth vector fields form a Lie algebra. -/
instance fact_minSmoothness_infty_le_infty {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] : Fact (minSmoothness 𝕜 ∞ ≤ ∞) :=
  ⟨by simp⟩

/-- Over any field, `minSmoothness 𝕜 ∞ ≤ ω`, so the analytic vector fields form a Lie algebra. -/
instance fact_minSmoothness_infty_le_omega {𝕜 : Type*} [NontriviallyNormedField 𝕜] :
    Fact (minSmoothness 𝕜 ∞ ≤ ω) :=
  ⟨le_top⟩

namespace VectorField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The chart representative of a vector field differentiable at `x₀` is differentiable within
`range I` at the chart centre, where the inverse derivative of the chart is the tangent
trivialization. -/
lemma differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mdifferentiableAt
    {X : Π p : M, TangentSpace I p} {x₀ : M}
    (hX : MDifferentiableAt I I.tangent (fun p ↦ (⟨p, X p⟩ : TangentBundle I M)) x₀) :
    DifferentiableWithinAt 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I))
      (range I) (extChartAt I x₀ x₀) := by
  have hsec := (mdifferentiableAt_section (F := E) (E := TangentSpace I) I X).mp hX
  have hw : DifferentiableWithinAt 𝕜
      (fun z ↦ (trivializationAt E (TangentSpace I) x₀
        ⟨(extChartAt I x₀).symm z, X ((extChartAt I x₀).symm z)⟩).2)
      (range I) (extChartAt I x₀ x₀) := by
    simpa [writtenInExtChartAt, Function.comp_def, extChartAt_model_space_eq_id,
      chartAt_self_eq] using ((mdifferentiableAt_iff _ _).mp hsec).2
  exact hw.congr_of_eventuallyEq ((mpullbackWithin_extChartAt_symm_eqOn I X x₀).eventuallyEq_of_mem
    (extChartAt_target_mem_nhdsWithin x₀))
    (mpullbackWithin_extChartAt_symm_eqOn I X x₀ (mem_extChartAt_target x₀))

variable {V V₁ W W₁ : Π p : M, TangentSpace I p} {x : M}

/-- The bracket is additive in its first argument at a point where both summands are
differentiable. -/
lemma mlieBracket_add_left'
    (hV : MDifferentiableAt I I.tangent (fun p ↦ (⟨p, V p⟩ : TangentBundle I M)) x)
    (hV₁ : MDifferentiableAt I I.tangent (fun p ↦ (⟨p, V₁ p⟩ : TangentBundle I M)) x) :
    mlieBracket I (V + V₁) W x = mlieBracket I V W x + mlieBracket I V₁ W x := by
  simp only [mlieBracket_eq_lieBracketWithin_extChartAt, mpullbackWithin_add]
  exact lieBracketWithin_add_left (E := E)
    (differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mdifferentiableAt hV)
    (differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mdifferentiableAt hV₁)
    (I.uniqueDiffOn _ (mem_range_self _))

/-- The bracket is additive in its second argument at a point where both summands are
differentiable. -/
lemma mlieBracket_add_right'
    (hW : MDifferentiableAt I I.tangent (fun p ↦ (⟨p, W p⟩ : TangentBundle I M)) x)
    (hW₁ : MDifferentiableAt I I.tangent (fun p ↦ (⟨p, W₁ p⟩ : TangentBundle I M)) x) :
    mlieBracket I V (W + W₁) x = mlieBracket I V W x + mlieBracket I V W₁ x := by
  simp only [mlieBracket_eq_lieBracketWithin_extChartAt, mpullbackWithin_add]
  exact lieBracketWithin_add_right (E := E)
    (differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mdifferentiableAt hW)
    (differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mdifferentiableAt hW₁)
    (I.uniqueDiffOn _ (mem_range_self _))

/-- The bracket is homogeneous in its second argument at a point where that argument is
differentiable. -/
lemma mlieBracket_const_smul_right' {c : 𝕜}
    (hW : MDifferentiableAt I I.tangent (fun p ↦ (⟨p, W p⟩ : TangentBundle I M)) x) :
    mlieBracket I V (c • W) x = c • mlieBracket I V W x := by
  simp only [mlieBracket_eq_lieBracketWithin_extChartAt, mpullbackWithin_const_smul]
  exact lieBracketWithin_const_smul_right (E := E)
    (differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mdifferentiableAt hW)
    (I.uniqueDiffOn _ (mem_range_self _))

end VectorField

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ∞ω} [IsManifold I n M] [hn : Fact (minSmoothness 𝕜 ∞ ≤ n)]

/-- The Lie bracket of `C^n` vector fields, a `C^n` vector field for `minSmoothness 𝕜 ∞ ≤ n`. -/
instance instBracket :
    Bracket Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯ Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  haveI : IsManifold I (minSmoothness 𝕜 2) M := .of_le (minSmoothness_infty_le_iff.1 hn.out).2
  ⟨ContMDiffSection.mlieBracket I (minSmoothness_infty_le_iff.1 hn.out).1⟩

@[simp]
lemma lie_apply (V W : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (p : M) :
    ⁅V, W⁆ p = VectorField.mlieBracket I (V ·) (W ·) p :=
  rfl

/-- `ContMDiffSection.mlieBracket` at a regularity closed under the bracket is the bracket
instance, whatever the witness of the closure. -/
lemma mlieBracket_eq_lie [IsManifold I (minSmoothness 𝕜 2) M] (hnn : n + 1 ≤ n)
    (V W : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffSection.mlieBracket I hnn V W = ⁅V, W⁆ :=
  rfl

/-- The `C^n` vector fields are a Lie ring for `minSmoothness 𝕜 ∞ ≤ n`, with no completeness
assumption on the model space. -/
instance instLieRing : LieRing Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯ where
  add_lie V W X := ext fun p ↦ by
    change VectorField.mlieBracket I ⇑(V + W) ⇑X p =
      VectorField.mlieBracket I ⇑V ⇑X p + VectorField.mlieBracket I ⇑W ⇑X p
    rw [coe_add]
    exact mlieBracket_add_left' (V.mdifferentiable' (ne_zero_of_minSmoothness_infty_le hn.out) p)
      (W.mdifferentiable' (ne_zero_of_minSmoothness_infty_le hn.out) p)
  lie_add V W X := ext fun p ↦ by
    change VectorField.mlieBracket I ⇑V ⇑(W + X) p =
      VectorField.mlieBracket I ⇑V ⇑W p + VectorField.mlieBracket I ⇑V ⇑X p
    rw [coe_add]
    exact mlieBracket_add_right' (W.mdifferentiable' (ne_zero_of_minSmoothness_infty_le hn.out) p)
      (X.mdifferentiable' (ne_zero_of_minSmoothness_infty_le hn.out) p)
  lie_self V := ext fun p ↦ by
    change VectorField.mlieBracket I ⇑V ⇑V p = 0
    simp
  leibniz_lie U V W := ext fun p ↦
    have : IsManifold I (minSmoothness 𝕜 2) M := .of_le (minSmoothness_infty_le_iff.1 hn.out).2
    leibniz_identity_mlieBracket_apply' (minSmoothness_infty_le_iff.1 hn.out).2 (U.contMDiff p)
      (V.contMDiff p) (W.contMDiff p)

/-- The `C^n` vector fields are a Lie algebra over `𝕜` for `minSmoothness 𝕜 ∞ ≤ n`, with no
completeness assumption on the model space. -/
instance instLieAlgebra : LieAlgebra 𝕜 Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯ where
  lie_smul c V W := ext fun p ↦ by
    change VectorField.mlieBracket I ⇑V ⇑(c • W) p = c • VectorField.mlieBracket I ⇑V ⇑W p
    rw [coe_smul]
    exact mlieBracket_const_smul_right'
      (W.mdifferentiable' (ne_zero_of_minSmoothness_infty_le hn.out) p)

end ContMDiffSection

end
