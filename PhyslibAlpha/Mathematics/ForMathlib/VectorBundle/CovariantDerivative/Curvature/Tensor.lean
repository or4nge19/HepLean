/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tensoriality
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Defs

/-!
# The curvature tensor of a connection

The commutator `R(X, Y)σ` of a `C¹` connection factors through the values of its two direction
fields and its section at the point.

## i. Overview

Its tensorial laws make it a curried continuous trilinear
map, `CovariantDerivative.curvatureTensor`. The direction germs need only be differentiable and
the section germ `C²`; the value does not depend on the extensions chosen.

The tensor sees the connection only on sections differentiable at the point: two connections that
agree there have the same curvature tensor (`CovariantDerivative.curvatureTensor_congr`). This is
the form in which uniqueness of the Levi-Civita connection applies to curvature.

## ii. Key results

* `CovariantDerivative.curvatureTensor_apply`: the tensor evaluates the commutator on
  differentiable direction fields and a `C²` section.
* `CovariantDerivative.curvatureTensor_swap`, `CovariantDerivative.curvatureTensor_self`:
  alternation.
* `CovariantDerivative.curvatureTensor_eq_zero_iff`: the tensor vanishes exactly when the
  commutator does on such germs.
* `CovariantDerivative.curvatureTensor_congr`: curvature sees a connection only on sections
  differentiable at the point.

## iii. Table of contents

- A. The curvature tensor of a connection

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Basic`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tensoriality`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Defs`
-/

/-!
## A. The curvature tensor of a connection
-/

public section

open Bundle FiberBundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]


/-- The defining formula, through fixed extensions of the three vectors; the value is the same
for every regular extension (`CovariantDerivative.curvatureTensor_apply`). -/
lemma curvatureTensor_apply_eq_extend (x : M) (u v : TangentSpace I x) (w : V x) :
    cov.curvatureTensor x u v w = cov.curvature (extend E u) (extend E v) (extend F w) x :=
  rfl

/-- Evaluation recovers the commutator on differentiable directions and a `C²` section germ. -/
lemma curvatureTensor_apply {X Y : ∀ x : M, TangentSpace I x} {σ : ∀ x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hσ : CMDiffAt 2 (T% σ) x) :
    cov.curvatureTensor x (X x) (Y x) (σ x) = cov.curvature X Y σ x := by
  rw [curvatureTensor_apply_eq_extend]
  calc
    cov.curvature (extend E (X x)) (extend E (Y x)) (extend F (σ x)) x =
        cov.curvature X Y (extend F (σ x)) x :=
      TensorialAt.pointwise₂ (I := I) (F := E) (F' := E)
        (Φ := fun U W ↦ cov.curvature U W (extend F (σ x)) x)
        (σ := extend E (X x)) (σ' := X) (τ := extend E (Y x)) (τ' := Y)
        (fun Y _ ↦ ⟨fun hf hX ↦ cov.curvature_smul_left hf hX (contMDiffAt_extend ..),
          fun hX hX' ↦ cov.curvature_add_left hX hX' (contMDiffAt_extend ..)⟩)
        (fun X _ ↦ ⟨fun hf hY ↦ cov.curvature_smul_right hf hY (contMDiffAt_extend ..),
          fun hY hY' ↦ cov.curvature_add_right hY hY' (contMDiffAt_extend ..)⟩)
        (mdifferentiableAt_extend I E (X x)) hX (mdifferentiableAt_extend I E (Y x)) hY
        (by simp) (by simp)
    _ = cov.curvature X Y σ x := TensorialAt.pointwise_of_contMDiff
      (Φ := fun τ ↦ cov.curvature X Y τ x)
      (fun hf hτ ↦ cov.curvature_smul_section hf hτ hX hY)
      (fun hτ hτ' ↦ cov.curvature_add_section hτ hτ' hX hY)
      (contMDiffAt_extend I F (σ x)) hσ (by simp)

/-- Curvature changes sign when the direction arguments are exchanged. -/
lemma curvatureTensor_swap (x : M) (u v : TangentSpace I x) :
    cov.curvatureTensor x u v = -cov.curvatureTensor x v u := by
  ext w
  exact cov.curvature_swap_apply (extend E u) (extend E v) (extend F w) x

/-- Curvature vanishes on a repeated direction. -/
@[simp]
lemma curvatureTensor_self (x : M) (u : TangentSpace I x) :
    cov.curvatureTensor x u u = 0 := by
  ext w
  simp only [curvatureTensor_apply_eq_extend, curvature_self, Pi.zero_apply,
    zero_apply]

/-- Values on regular section germs uniquely determine the curvature tensor. -/
lemma eq_curvatureTensor {x : M}
    (R : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x)
    (hR : ∀ X Y σ, CMDiffAt 1 (T% X) x → CMDiffAt 1 (T% Y) x →
      CMDiffAt 2 (T% σ) x → R (X x) (Y x) (σ x) = cov.curvature X Y σ x) :
    R = cov.curvatureTensor x := by
  ext u v w
  simpa only [curvatureTensor_apply_eq_extend, extend_apply_self] using
    hR (extend E u) (extend E v) (extend F w)
      (contMDiffAt_extend ..) (contMDiffAt_extend ..) (contMDiffAt_extend ..)

/-- The commutator depends only on the three input values once its regularity requirements hold. -/
lemma curvature_congr_of_value_eq
    {X X' Y Y' : ∀ x : M, TangentSpace I x} {σ σ' : ∀ x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hX' : MDiffAt (T% X') x)
    (hY : MDiffAt (T% Y) x) (hY' : MDiffAt (T% Y') x)
    (hσ : CMDiffAt 2 (T% σ) x) (hσ' : CMDiffAt 2 (T% σ') x)
    (hXX' : X x = X' x) (hYY' : Y x = Y' x) (hσσ' : σ x = σ' x) :
    cov.curvature X Y σ x = cov.curvature X' Y' σ' x := by
  rw [← cov.curvatureTensor_apply hX hY hσ, ← cov.curvatureTensor_apply hX' hY' hσ',
    hXX', hYY', hσσ']

/-- The tensor vanishes exactly when the commutator vanishes on regular germs. -/
lemma curvatureTensor_eq_zero_iff (x : M) : cov.curvatureTensor x = 0 ↔
    ∀ X Y σ, MDiffAt (T% X) x → MDiffAt (T% Y) x → CMDiffAt 2 (T% σ) x →
      cov.curvature X Y σ x = 0 := by
  constructor
  · intro hR X Y σ hX hY hσ
    rw [← cov.curvatureTensor_apply hX hY hσ, hR]
    rfl
  · intro hR
    symm
    apply cov.eq_curvatureTensor
    intro X Y σ hX hY hσ
    exact (hR X Y σ (hX.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp)) hσ).symm

section Congr

open Filter Topology

variable {cov} {cov' : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov' 1]

omit [FiniteDimensional ℝ F] in
/-- The commutators of two connections that agree on sections differentiable at a point agree on
regular germs: `R(X, Y)σ` at `x` reads the connection on `σ` near `x` and on `y ↦ ∇σ y (X y)`,
`y ↦ ∇σ y (Y y)` at `x`, all differentiable there. -/
lemma curvature_congr (h : ∀ {σ : Π x : M, V x} {x : M}, MDiffAt (T% σ) x → cov σ x = cov' σ x)
    {X Y : Π x : M, TangentSpace I x} {σ : Π x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hσ : CMDiffAt 2 (T% σ) x) :
    cov.curvature X Y σ x = cov'.curvature X Y σ x := by
  have hev : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hσ).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  have hZ (Z : Π x : M, TangentSpace I x) (hZ : MDiffAt (T% Z) x) :
      cov (fun y ↦ cov σ y (Z y)) x = cov' (fun y ↦ cov' σ y (Z y)) x := by
    rw [cov.isCovariantDerivativeOn.congr_of_eventuallyEq (cov.mdifferentiableAt_apply hσ hZ)
      (cov'.mdifferentiableAt_apply hσ hZ) univ_mem (hev.mono fun y hy ↦ by rw [h hy]),
      h (cov'.mdifferentiableAt_apply hσ hZ)]
  rw [curvature_apply, curvature_apply, hZ Y hY, hZ X hX, h (hσ.mdifferentiableAt two_ne_zero)]

/-- Curvature sees a connection only on differentiable sections: two connections that agree on
every section differentiable at a point have the same curvature tensor. -/
lemma curvatureTensor_congr
    (h : ∀ {σ : Π x : M, V x} {x : M}, MDiffAt (T% σ) x → cov σ x = cov' σ x) :
    cov.curvatureTensor = cov'.curvatureTensor := by
  funext x
  ext u v w
  rw [curvatureTensor_apply_eq_extend, curvatureTensor_apply_eq_extend]
  exact curvature_congr h (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E v)
    (contMDiffAt_extend I F w)

end Congr

end CovariantDerivative
