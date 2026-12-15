/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Local
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hom

/-!
# The difference tensor of two connections

Two connections `∇`, `∇'` on a vector bundle `V` differ by a tensor: `∇'_X σ - ∇_X σ` is
linear over functions in `σ`, so it is a section of `Hom(V, Hom(TM, V))`, the one-form
`CovariantDerivative.difference`.

## i. Overview

Its argument order follows the connections:
`cov'.difference cov x σ₀ X₀` is `∇'_{X₀} σ - ∇_{X₀} σ` for any section `σ` through `σ₀`. On the
tangent bundle the classical difference tensor is `D(X, Y) = ∇'_X Y - ∇_X Y`, that is
`cov'.difference cov x Y X`; its antisymmetric part is the difference of the torsions.
Conversely `∇' = ∇ + D` (`CovariantDerivative.addOneForm`), so the connections form an affine
space over these tensors.

This file proves the evaluation and affine-space laws of the difference, its relation to torsion
and its regularity, and the **Koszul formula** for the difference: if `∇'` makes a symmetric
field of bilinear forms `B` parallel and `∇`, `∇'` have the same torsion, then
`B(D(u, v), w) = ((∇_u B)(v, w) + (∇_v B)(u, w) - (∇_w B)(u, v)) / 2`, where `∇B` is the
derivative of `B` for `∇`. When `B` is nondegenerate this determines `D`; for the Levi-Civita
connections of a family of metrics it gives the first variation of the Levi-Civita connection
(`CovariantDerivative.IsPseudoLeviCivitaConnection.hasDerivAt_difference`).

## ii. Key results

* `CovariantDerivative.difference_apply`, `CovariantDerivative.apply_eq_add_difference`:
  `D(σ) = ∇σ - ∇'σ` on differentiable sections, and `∇ = ∇' + D`.
* `CovariantDerivative.difference_add_difference`, `CovariantDerivative.difference_addOneForm`:
  the cocycle law and `(∇ + A) - ∇ = A`.
* `ContMDiffCovariantDerivative.addOneForm`: a `C^n` connection plus a `C^n` tensor field is a
  `C^n` connection.
* `CovariantDerivative.torsion_sub_torsion`: `T'(u, v) - T(u, v) = D(u, v) - D(v, u)`.
* `CovariantDerivative.difference_comm_of_torsion_eq_zero`: the difference of two torsion-free
  connections is symmetric.
* `CovariantDerivative.contMDiffAt_difference`: the difference of two `C^n` connections is a
  `C^n` section of `Hom(V, Hom(TM, V))`.
* `CovariantDerivative.apply_difference_eq_koszul`: the Koszul formula for the difference.

## iii. Table of contents

- A. The difference tensor of two connections

## iv. References

* Shlomo Sternberg, *Semi-Riemann Geometry and General Relativity*, lecture notes.
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3.
-/

/-!
## A. The difference tensor of two connections
-/

public section

open Bundle FiberBundle Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

section Algebra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
  (cov cov' cov'' : CovariantDerivative I F V)

/-- On a section differentiable at `x`, the difference is `∇σ - ∇'σ`. -/
lemma difference_apply {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) :
    cov.difference cov' x (σ x) = cov σ x - cov' σ x :=
  IsCovariantDerivativeOn.difference_apply _ _ (mem_univ x) hσ

/-- The difference on a fibre vector `σ₀`, computed on the section `FiberBundle.extend F σ₀`. -/
lemma difference_apply_eq_extend {x : M} (σ₀ : V x) :
    cov.difference cov' x σ₀ = cov (extend F σ₀) x - cov' (extend F σ₀) x := by
  simpa only [extend_apply_self] using
    cov.difference_apply cov' (mdifferentiableAt_extend I F σ₀)

/-- `∇σ = ∇'σ + D(σ)` on sections differentiable at the point. -/
lemma apply_eq_add_difference {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) :
    cov σ x = cov' σ x + cov.difference cov' x (σ x) := by
  rw [cov.difference_apply cov' hσ, add_sub_cancel]

@[simp]
lemma difference_self : cov.difference cov = 0 := by
  funext x
  ext σ₀ : 1
  rw [difference_apply_eq_extend, sub_self]
  rfl

lemma difference_swap (x : M) : cov'.difference cov x = -cov.difference cov' x := by
  ext σ₀ : 1
  rw [neg_apply, difference_apply_eq_extend, difference_apply_eq_extend, neg_sub]

/-- The cocycle law `(∇ - ∇') + (∇' - ∇'') = ∇ - ∇''`. -/
lemma difference_add_difference (x : M) :
    cov.difference cov' x + cov'.difference cov'' x = cov.difference cov'' x := by
  ext σ₀ : 1
  rw [add_apply, difference_apply_eq_extend, difference_apply_eq_extend,
    difference_apply_eq_extend, sub_add_sub_cancel]

/-- Adding a one-form and taking the difference are inverse: `(∇ + A) - ∇ = A`. -/
@[simp]
lemma difference_addOneForm (A : Π x : M, V x →L[𝕜] TangentSpace I x →L[𝕜] V x) :
    (cov.addOneForm A).difference cov = A := by
  funext x
  ext σ₀ : 1
  rw [difference_apply_eq_extend]
  change cov (extend F σ₀) x + A x (extend F σ₀ x) - cov (extend F σ₀) x = A x σ₀
  rw [extend_apply_self, add_sub_cancel_left]

end Algebra

section AddOneForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] {n : ℕ∞ω}
  (cov : CovariantDerivative I F V)

/-- A `C^n` connection plus a `C^n` tensor field is a `C^n` connection. -/
lemma _root_.ContMDiffCovariantDerivative.addOneForm [hcov : ContMDiffCovariantDerivative cov n]
    {A : Π x : M, V x →L[𝕜] TangentSpace I x →L[𝕜] V x}
    (hA : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] E →L[𝕜] F)
        (E := fun x ↦ V x →L[𝕜] TangentSpace I x →L[𝕜] V x) x (A x))) :
    ContMDiffCovariantDerivative (cov.addOneForm A) n where
  contMDiff := ⟨fun {_} hσ ↦ (hcov.contMDiff.contMDiff hσ).add_section
    (hA.contMDiffOn.clm_bundle_apply (hσ.of_le le_self_add))⟩

end AddOneForm

section Torsion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The difference of the torsions is the antisymmetrized difference tensor:
`T'(u, v) - T(u, v) = D(u, v) - D(v, u)` with `D(X, Y) = ∇'_X Y - ∇_X Y`. -/
lemma torsion_sub_torsion (x : M) (u v : TangentSpace I x) :
    cov'.torsion x u v - cov.torsion x u v =
      cov'.difference cov x v u - cov'.difference cov x u v := by
  rw [torsion_apply_eq_extend, torsion_apply_eq_extend, difference_apply_eq_extend,
    difference_apply_eq_extend, extend_apply_self, extend_apply_self,
    sub_apply, sub_apply]
  abel

variable {cov cov'} in
/-- Connections with the same torsion at `x` differ by a tensor symmetric at `x`. -/
lemma difference_comm_of_torsion_eq {x : M} (h : cov'.torsion x = cov.torsion x)
    (u v : TangentSpace I x) : cov'.difference cov x v u = cov'.difference cov x u v := by
  have := cov.torsion_sub_torsion cov' x u v
  rw [h, sub_self] at this
  exact (sub_eq_zero.mp this.symm)

variable {cov cov'} in
/-- Two torsion-free connections differ by a symmetric tensor. -/
lemma difference_comm_of_torsion_eq_zero (h : cov.torsion = 0) (h' : cov'.torsion = 0)
    (x : M) (u v : TangentSpace I x) :
    cov'.difference cov x v u = cov'.difference cov x u v :=
  difference_comm_of_torsion_eq (by rw [h, h']) u v

/-- `∇ + A` and `∇` have the same torsion at `x` when `A(u, v) = A(v, u)` at `x`. -/
lemma torsion_addOneForm_of_comm
    {A : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] TangentSpace I x} {x : M}
    (hA : ∀ u v, A x v u = A x u v) : (cov.addOneForm A).torsion x = cov.torsion x := by
  ext u v
  have h := cov.torsion_sub_torsion (cov.addOneForm A) x u v
  rw [difference_addOneForm, hA, sub_self] at h
  exact sub_eq_zero.mp h

/-- The torsion of `∇ + A` is `T(u, v) + A(v, u) - A(u, v)`, with `A(σ, X)` in the slot order
of `CovariantDerivative.addOneForm` (section first, direction second). -/
lemma torsion_addOneForm
    (A : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    (cov.addOneForm A).torsion x u v = cov.torsion x u v + (A x v u - A x u v) := by
  rw [← sub_eq_iff_eq_add', torsion_sub_torsion, difference_addOneForm]

end Torsion

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  (cov cov' : CovariantDerivative I F V)

/-- The difference of two `C^n` connections is a `C^n` section of `Hom(V, Hom(TM, V))`, for
`n + 1 ≤ ∞`. -/
lemma contMDiffAt_difference {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [ContMDiffVectorBundle (n + 1) F V I] [hcov : ContMDiffCovariantDerivative cov n]
    [hcov' : ContMDiffCovariantDerivative cov' n] (hn : n + 1 ≤ ∞) (x : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F →L[ℝ] E →L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] E →L[ℝ] F)
        (E := fun y ↦ V y →L[ℝ] TangentSpace I y →L[ℝ] V y) y (cov.difference cov' y)) x := by
  have : ContMDiffVectorBundle n F V I := ContMDiffVectorBundle.of_le (le_self_add : n ≤ n + 1)
  refine contMDiffAt_hom_section_of_apply (m := n + 1) x fun s hs σ hσ ↦ ?_
  have hreg := (cov.isCovariantDerivativeOnUniv.contMDiff_mono hcov.contMDiff
    (subset_univ s) hs hn).contMDiff hσ
  have hreg' := (cov'.isCovariantDerivativeOnUniv.contMDiff_mono hcov'.contMDiff
    (subset_univ s) hs hn).contMDiff hσ
  refine (hreg.sub_section hreg').congr fun y hy ↦ ?_
  have hσy : MDiffAt (T% σ) y :=
    ((hσ y hy).contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by simp)
  simp only [cov.difference_apply cov' hσy, Pi.sub_apply]

/-- The difference of two `C¹` connections is a differentiable tensor field. -/
lemma mdifferentiableAt_difference [IsManifold I 2 M] [ContMDiffVectorBundle 2 F V I]
    [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative cov' 1] (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] E →L[ℝ] F)
      (E := fun y ↦ V y →L[ℝ] TangentSpace I y →L[ℝ] V y) y (cov.difference cov' y)) x := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) F V I := by norm_num; infer_instance
  exact (cov.contMDiffAt_difference cov' (n := 1) (by norm_num) x).mdifferentiableAt one_ne_zero

end Regularity

section Koszul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
  {B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " B => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (B y)

/-- Changing the connection on a field of bilinear forms:
`(∇'_u B)(v, w) = (∇_u B)(v, w) - B(D(u, v), w) - B(v, D(u, w))`, with `D(X, Y) = ∇'_X Y - ∇_X Y`.
No symmetry, nondegeneracy or torsion condition is used. -/
lemma homBundle_bilin_eq_sub_difference (hB : MDiffAt (TB% B) x) (u v w : TangentSpace I x) :
    cov'.homBundle (cov'.homBundle (trivial I M ℝ)) B x u v w =
      cov.homBundle (cov.homBundle (trivial I M ℝ)) B x u v w -
        B x (cov'.difference cov x v u) w - B x v (cov'.difference cov x w u) := by
  have hv := mdifferentiableAt_extend I E v
  have hw := mdifferentiableAt_extend I E w
  have h' := cov'.homBundle_homBundle_apply cov' (trivial I M ℝ) hB hv hw u
  have h := cov.homBundle_homBundle_apply cov (trivial I M ℝ) hB hv hw u
  simp only [extend_apply_self] at h h'
  rw [h', h, difference_apply_eq_extend, difference_apply_eq_extend]
  simp only [sub_apply, map_sub]
  abel

/-- The **Koszul formula** for the difference of two connections: if `∇'` makes a field of
bilinear forms `B`, symmetric at `x`, parallel at `x`, and `∇`, `∇'` have the same torsion at
`x`, then `B(D(u, v), w) = ((∇_u B)(v, w) + (∇_v B)(u, w) - (∇_w B)(u, v)) / 2`, with
`D(u, v) = ∇'_u v - ∇_u v = cov'.difference cov x v u` and `∇B` the derivative for `∇`.
`B` may be degenerate; for a Levi-Civita connection `∇'` of a metric `B` this determines `D`. -/
lemma apply_difference_eq_koszul (hB : MDiffAt (TB% B) x)
    (hsymm : ∀ a b, B x a b = B x b a)
    (hpar : cov'.homBundle (cov'.homBundle (trivial I M ℝ)) B x = 0)
    (hT : cov'.torsion x = cov.torsion x) (u v w : TangentSpace I x) :
    B x (cov'.difference cov x v u) w =
      (cov.homBundle (cov.homBundle (trivial I M ℝ)) B x u v w +
        cov.homBundle (cov.homBundle (trivial I M ℝ)) B x v u w -
        cov.homBundle (cov.homBundle (trivial I M ℝ)) B x w u v) / 2 := by
  have hD (a b c : TangentSpace I x) :
      cov.homBundle (cov.homBundle (trivial I M ℝ)) B x a b c =
        B x (cov'.difference cov x b a) c + B x (cov'.difference cov x c a) b := by
    have h := cov.homBundle_bilin_eq_sub_difference cov' hB a b c
    simp only [hpar, zero_apply] at h
    rw [hsymm b] at h
    linarith
  have hc := fun a b ↦ difference_comm_of_torsion_eq (cov := cov) (cov' := cov') hT a b
  rw [hD u v w, hD v u w, hD w u v, hc w u, hc w v, hc v u]
  ring

end Koszul

end CovariantDerivative
