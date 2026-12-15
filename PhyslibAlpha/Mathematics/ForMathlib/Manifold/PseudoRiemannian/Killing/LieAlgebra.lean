/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.LieAlgebra
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.LieBracket
public import Mathlib.Algebra.Lie.Subalgebra

/-!
# The Lie algebra of Killing fields

The Lie bracket of two `C²` Killing fields of a `C²` metric on a `C³` manifold is a Killing field.

## i. Overview

The proof differentiates the Killing equation `X ⟪σ, τ⟫ = ⟪[X, σ], τ⟫ + ⟪σ, [X, τ]⟫` and uses the
commutator of derivatives of functions and the Jacobi identity, tested on `C²` extensions of
tangent vectors; no flow and no connection is used. Hence smooth, or analytic, Killing fields form
a Lie subalgebra of the vector fields (O'Neill, chapter 9, pp. 252–253).

* `PseudoRiemannian.killingFields`: the Lie subalgebra of Killing fields among the `C^n` vector
  fields, `minSmoothness ℝ ∞ ≤ n`.

## ii. Key results

* `PseudoRiemannian.IsKilling.mvfderiv_inner_eq`: the Killing equation in terms of Lie brackets.
* `PseudoRiemannian.IsKilling.mlieBracket`: the bracket of two `C²` Killing fields is Killing.

## iii. Table of contents

- A. The Lie algebra of Killing fields

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 9 (the Lie algebra `i(M)`, pp. 252–253).
-/

/-!
## A. The Lie algebra of Killing fields
-/

public section

open Bundle FiberBundle Filter VectorField
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {X Y σ τ : ∀ x : M, TangentSpace I x} {x : M}

/-- The Killing equation in terms of Lie brackets: for a Killing field `X`,
`X ⟪σ, τ⟫ = ⟪[X, σ], τ⟫ + ⟪σ, [X, τ]⟫` at points where `σ` and `τ` are differentiable. -/
lemma IsKilling.mvfderiv_inner_eq (hX : IsKilling I X)
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    d% (fun y ↦ pseudoInner ℝ (σ y) (τ y)) x (X x) =
      pseudoInner ℝ (mlieBracket I X σ x) (τ x) +
        pseudoInner ℝ (σ x) (mlieBracket I X τ x) := by
  have h := lieDerivativeMetric_apply (X := X) hσ hτ
  rw [hX.lieDerivativeMetric_eq_zero] at h
  change 0 = _ at h
  linarith

section Bracket

variable [IsManifold I 3 M]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- The bracket of two `C²` Killing fields satisfies the Killing equation on `C²` fields. -/
lemma IsKilling.lieDerivativeMetric_mlieBracket_apply (hX : IsKilling I X)
    (hY : IsKilling I Y) (hX₂ : CMDiffAt 2 (T% X) x) (hY₂ : CMDiffAt 2 (T% Y) x)
    (hσ : CMDiffAt 2 (T% σ) x) (hτ : CMDiffAt 2 (T% τ) x) :
    lieDerivativeMetric I (mlieBracket I X Y) x (σ x) (τ x) = 0 := by
  have : IsManifold I ((2 : ℕ∞ω) + 1) M := .of_le (n := 3) (by norm_num)
  have : IsManifold I (((2 : ℕ∞) : ℕ∞ω) + 1) M := .of_le (n := 3) (by norm_num)
  have : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have hσx := hσ.mdifferentiableAt two_ne_zero
  have hτx := hτ.mdifferentiableAt two_ne_zero
  have hσd : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hσ).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  have hτd : ∀ᶠ y in 𝓝 x, MDiffAt (T% τ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hτ).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  have hcongr (f g : M → ℝ) (hfg : f =ᶠ[𝓝 x] g) : d% f x = d% g x := by
    unfold mvfderiv
    rw [hfg.mfderiv_eq, hfg.self_of_nhds]
    rfl
  have heq (W : ∀ y : M, TangentSpace I y) (hW : IsKilling I W) :
      (fun y ↦ d% (fun z ↦ pseudoInner ℝ (σ z) (τ z)) y (W y)) =ᶠ[𝓝 x]
        fun y ↦ pseudoInner ℝ (mlieBracket I W σ y) (τ y) +
          pseudoInner ℝ (σ y) (mlieBracket I W τ y) := by
    filter_upwards [hσd, hτd] with y hσy hτy
    exact hW.mvfderiv_inner_eq hσy hτy
  have houter (U W : ∀ y : M, TangentSpace I y) (hU : IsKilling I U)
      (hW : IsKilling I W) (hW₂ : CMDiffAt 2 (T% W) x) :
      d% (fun y ↦ d% (fun z ↦ pseudoInner ℝ (σ z) (τ z)) y (W y)) x (U x) =
        pseudoInner ℝ (mlieBracket I U (mlieBracket I W σ) x) (τ x) +
        pseudoInner ℝ (mlieBracket I W σ x) (mlieBracket I U τ x) +
        (pseudoInner ℝ (mlieBracket I U σ x) (mlieBracket I W τ x) +
          pseudoInner ℝ (σ x) (mlieBracket I U (mlieBracket I W τ) x)) := by
    have hDσ : MDiffAt (T% (mlieBracket I W σ)) x :=
      (hW₂.mlieBracket_vectorField (m := 1) hσ (by norm_num)).mdifferentiableAt one_ne_zero
    have hDτ : MDiffAt (T% (mlieBracket I W τ)) x :=
      (hW₂.mlieBracket_vectorField (m := 1) hτ (by norm_num)).mdifferentiableAt one_ne_zero
    rw [hcongr _ _ (heq W hW),
      mvfderiv_fun_add (hDσ.pseudoInner_bundle hτx) (hσx.pseudoInner_bundle hDτ),
      add_apply, hU.mvfderiv_inner_eq hDσ hτx,
      hU.mvfderiv_inner_eq hσx hDτ]
  have hXY := houter X Y hX hY hY₂
  have hYX := houter Y X hY hX hX₂
  have hbr := VectorField.mvfderiv_mlieBracket (hσ.pseudoInner_bundle hτ)
    (hX.mdifferentiable x) (hY.mdifferentiable x)
  have hJσ := leibniz_identity_mlieBracket_apply' (by simp : minSmoothness ℝ 2 ≤ 2)
    hX₂ hY₂ hσ
  have hJτ := leibniz_identity_mlieBracket_apply' (by simp : minSmoothness ℝ 2 ≤ 2)
    hX₂ hY₂ hτ
  rw [hJσ, hJτ, pseudoInner_add_left,
    pseudoInner_add_right] at hXY
  rw [lieDerivativeMetric_apply hσx hτx]
  linarith

/-- The Lie bracket of two `C²` Killing fields of a `C²` metric is a Killing field. -/
lemma IsKilling.mlieBracket (hX : IsKilling I X) (hY : IsKilling I Y)
    (hX₂ : CMDiff 2 (T% X)) (hY₂ : CMDiff 2 (T% Y)) :
    IsKilling I (VectorField.mlieBracket I X Y) := by
  have : IsManifold I ((2 : ℕ∞ω) + 1) M := .of_le (n := 3) (by norm_num)
  have : IsManifold I (((2 : ℕ∞) : ℕ∞ω) + 1) M := .of_le (n := 3) (by norm_num)
  have : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  refine ⟨fun x ↦ ?_, ?_⟩
  · exact ((hX₂ x).mlieBracket_vectorField (m := 1) (hY₂ x)
      (by norm_num)).mdifferentiableAt one_ne_zero
  · ext x u v
    change lieDerivativeMetric I (VectorField.mlieBracket I X Y) x u v = 0
    have h := hX.lieDerivativeMetric_mlieBracket_apply hY (hX₂ x) (hY₂ x)
      (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
    simpa only [FiberBundle.extend_apply_self] using h

end Bracket

variable [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {n : ℕ∞ω} [IsManifold I n M] [hn : Fact (minSmoothness ℝ ∞ ≤ n)]

/-- The Lie subalgebra of Killing fields among the `C^n` vector fields, for
`minSmoothness ℝ ∞ ≤ n` (smooth, or analytic, fields). -/
@[expose] def killingFields :
    LieSubalgebra ℝ Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯ where
  carrier := {X | IsKilling I (X ·)}
  zero_mem' := isKilling_zero
  add_mem' hX hY := hX.add hY
  smul_mem' c _ hX := hX.const_smul c
  lie_mem' {X Y} hX hY := by
    have hn₂ : (2 : ℕ∞ω) ≤ n := (by simp : (2 : ℕ∞ω) ≤ minSmoothness ℝ ∞).trans hn.out
    have hn₃ : (3 : ℕ∞ω) ≤ n := (by simp : (3 : ℕ∞ω) ≤ minSmoothness ℝ ∞).trans hn.out
    have : IsManifold I 3 M := .of_le hn₃
    exact hX.mlieBracket hY (X.contMDiff.of_le hn₂) (Y.contMDiff.of_le hn₂)

@[simp]
lemma mem_killingFields (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    X ∈ killingFields (I := I) ↔ IsKilling I (X ·) := Iff.rfl

end PseudoRiemannian
