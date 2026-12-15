/-
Copyright (c) 2025 Michael Rothgang. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Michael Rothgang, Heather Macbeth, Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Defs
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricUniqueness
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Sharp

/-!
# The Levi-Civita connection

This file studies the Levi-Civita connection on a finite-dimensional pseudo-Riemannian manifold
`(M, g)`: the tangent spaces carry a continuous symmetric **nondegenerate** bilinear form, with no
positivity assumed.

## i. Overview

A connection `∇` on the tangent bundle is called a *Levi-Civita connection* if
it is both compatible with the metric `g` and torsion-free.

Positivity is used nowhere. The two places one might expect it are

* recovering a vector from its pairings, which is
  `injective_inner_mdifferentiableAt_section` — pure nondegeneracy, and
* the duality step in the construction, which uses the musical isomorphism
  `PseudoInnerProductSpace.sharpL` rather than the Riesz representation.

Riemannian geometry is therefore the special case: `Bundle.RiemannianBundle` supplies
`PseudoInnerProductSpace` through `InnerProductSpace.toPseudoInnerProductSpace`, so every statement
below applies to a Riemannian manifold with no adapter, and Lorentzian and general
pseudo-Riemannian signatures are covered at the same time.
Any two such connections are equal (on differentiable vector fields), which is why one speaks of
*the* Levi-Civita connection on `TM`. We prove this uniqueness, and that the connection
`CovariantDerivative.pseudoLeviCivitaConnection` built from the Koszul formula is compatible and
torsion-free. Its regularity (a `C^{n+1}` metric
on a `C^{n+2}` manifold gives a `C^n` connection) is
`CovariantDerivative.contMDiffCovariantDerivative_pseudoLeviCivitaConnection`.

**Implementation notes**

* The starting observation to the construction of the Levi-Civita is the Koszul formula, expressing
  a term `⟪∇ X Y, Z⟫` (for differentiable vector fields `X`, `Y` and `Z`) without reference to the
  Levi-Civita connection.
  Our construction recovers `∇ X Y` from expressions `⟪∇ X Y, Z⟫` by duality. We use a tensoriality
  argument and the musical isomorphism `♯` (`PseudoInnerProductSpace.sharpL`, an isomorphism by
  nondegeneracy alone): the metric `g` induces a map from `(2,0)`-tensors
  (i.e., a map `T_pM × T_pM → ℝ` at each point) to `(1,1)`-tensors (i.e., a map `T_pM → (T_pM)*`
  at each point); we apply this to the `(2,0)`-tensor `(X, Z) ↦ ⟪∇ X Y, Z⟫`, to obtain a
  `(1,1)`-tensor denoted `∇ Y`. This avoids the use of local frames and trivializations
  (which require auxiliary choices and/or gluing on local constructions).

## ii. Key results

* `CovariantDerivative.IsPseudoLeviCivitaConnection.apply_eq`: the **Koszul formula**, expressing
  the term `⟨∇ X Y, Z⟩` for all differentiable vector fields `X`, `Y` and `Z`, without reference to
  `∇`.

* `CovariantDerivative.IsPseudoLeviCivitaConnection.uniqueness`: a Levi-Civita connection on
  `(M, g)` is uniquely determined on differentiable vector fields

* `CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection`:
  `pseudoLeviCivitaConnection` is a Levi-Civita connection (i.e., compatible and torsion-free).
  Together with `CovariantDerivative.IsPseudoLeviCivitaConnection.uniqueness` this is the
  **fundamental theorem of pseudo-Riemannian geometry**.

## iii. Table of contents

- A. The Levi-Civita connection

## iv. References

* `Mathlib.Analysis.InnerProductSpace.Dual`
* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion`
-/

/-!
## A. The Levi-Civita connection
-/

open Bundle FiberBundle Function NormedSpace PseudoInnerProductSpace VectorField

open scoped Manifold ContDiff

-- Let `M` be a `C²` manifold modeled on `(E, H)`.
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

-- From now on, `M` is endowed with a pseudo-Riemannian metric: a fibrewise continuous symmetric
-- nondegenerate form. Positivity is nowhere used, and a Riemannian metric supplies this through
-- `InnerProductSpace.toPseudoInnerProductSpace`.
variable
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {X X' X'' Y Y' Y'' Z Z' : Π x : M, TangentSpace I x}

-- Let `cov` and `cov'` be covariant derivatives on `TM`.
variable (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- Local notation for a covariant derivative on a vector bundle acting on a vector field and a
section. -/
local syntax:max "∇" term:arg term:arg : term
local macro_rules | `(∇ $X $σ) => `(fun (x : M) ↦ cov $σ x ($X x))
local syntax:max "∇'" term:arg term:arg : term
local macro_rules | `(∇' $X $σ) => `(fun (x : M) ↦ cov' $σ x ($X x))

-- From now on, we assume the metric on `M` is `C¹`.
variable [IsContMDiffPseudoRiemannianBundle I 1 E (fun (x : M) ↦ TangentSpace I x)]

-- Local notation for pointwise inner products of vector fields.
-- Note this does not cause ambiguity with the notation obtained
-- with `open scoped RealInnerProductSpace`.
local notation "⟪" X ", " Y "⟫" => fun x ↦ pseudoInner ℝ (X x) (Y x)

namespace CovariantDerivative
variable {x : M}

variable [FiniteDimensional ℝ E]

section uniqueness

variable {cov cov'}

/-- The **Koszul formula**, expressing the term `⟨∇ X Y, Z⟩` for all differentiable vector fields
`X`, `Y` and `Z`, without reference to `∇`.
This is the key insight to prove uniqueness of the Levi-Civita connection. -/
public lemma IsPseudoLeviCivitaConnection.apply_eq
    (h : cov.IsPseudoLeviCivitaConnection)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    ⟪∇ X Y, Z⟫ x =
      (d% ⟪Y, Z⟫ x (X x) + d% ⟪Z, X⟫ x (Y x) - d% ⟪X, Y⟫ x (Z x)
      - ⟪Y, VectorField.mlieBracket I X Z⟫ x
      - ⟪Z, VectorField.mlieBracket I Y X⟫ x
      + ⟪X, VectorField.mlieBracket I Z Y⟫ x) / 2 := by
  -- use the compatibility in three ways
  have eq1a := h.isPseudoMetricCompatible.mvfderiv_inner_eq X hY hZ
  have eq2a := h.isPseudoMetricCompatible.mvfderiv_inner_eq Y hZ hX
  have eq3a := h.isPseudoMetricCompatible.mvfderiv_inner_eq Z hX hY
  -- use the torsion-freeness in three ways
  have eq1b := congr(pseudoInner ℝ  (Y x) ($(h.2) x (X x) (Z x)))
  have eq2b := congr(pseudoInner ℝ  (Z x) ($(h.2) x (Y x) (X x)))
  have eq3b := congr(pseudoInner ℝ  (X x) ($(h.2) x (Z x) (Y x)))
  -- combine
  simp (disch := fun_prop) [real_pseudoInner_comm, torsion_apply] at *
  linear_combination - (eq1a + eq1b + eq2a + eq2b - eq3a - eq3b) / 2

/-- The **Koszul formula**, expressing the term `⟨∇ X Y, Z⟩` for all differentiable vector fields
`X`, `Y` and `Z`, without reference to `∇`.
This is the key insight to prove uniqueness of the Levi-Civita connection.
This version of `IsPseudoLeviCivitaConnection.apply_eq` does not require the direction in which we
are differentiating to be coming from a differentiable vector field. -/
public lemma IsPseudoLeviCivitaConnection.apply_eq_extend
    (h : cov.IsPseudoLeviCivitaConnection) {x : M}
    (X₀ : TangentSpace I x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    pseudoInner ℝ (cov Y x X₀) (Z x) =
      (d% ⟪Y, Z⟫ x X₀ + d% ⟪Z, extend E X₀⟫ x (Y x) - d% ⟪extend E X₀, Y⟫ x (Z x)
      - ⟪Y, VectorField.mlieBracket I (extend E X₀) Z⟫ x
      - ⟪Z, VectorField.mlieBracket I Y (extend E X₀)⟫ x
      + pseudoInner ℝ X₀ (VectorField.mlieBracket I Z Y x)) / 2 := by
  nth_rw 1 [← FiberBundle.extend_apply_self E X₀]
  simp_rw [h.apply_eq _ (mdifferentiableAt_extend _ _ X₀) hY hZ]
  simp

/-- The Levi-Civita connection on `(M, g)` is uniquely determined on differentiable vector fields.

Note that the differentiability hypothesis on `Y` is required, since `CovariantDerivative` objects
are unconstrained in their behaviour on non-differentiable vector fields.

This is the pointwise evaluation of
`CovariantDerivative.eq_of_isPseudoMetricCompatible_of_torsion_eq_zero`, which holds for any
nondegenerate fibrewise form. -/
public lemma IsPseudoLeviCivitaConnection.uniqueness
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcov' : cov'.IsPseudoLeviCivitaConnection)
    (hY : MDiffAt (T% Y) x) (X₀ : TangentSpace% x) :
    cov Y x X₀ = cov' Y x X₀ :=
  DFunLike.congr_fun (eq_of_isPseudoMetricCompatible_of_torsion_eq_zero
    hcov.isPseudoMetricCompatible hcov'.isPseudoMetricCompatible hcov.torsion hcov'.torsion hY) X₀

end uniqueness

section existence

public lemma pseudoLeviCivitaConnection_apply_inner
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    pseudoInner ℝ (pseudoLeviCivitaConnection I M Y x (X x)) (Z x) =
      (d% ⟪Y, Z⟫ x (X x) + d% ⟪Z, X⟫ x (Y x) - d% ⟪X, Y⟫ x (Z x)
      - ⟪Y, VectorField.mlieBracket I X Z⟫ x
      - ⟪Z, VectorField.mlieBracket I Y X⟫ x
      + ⟪X, VectorField.mlieBracket I Z Y⟫ x) / 2 := by
  simp only [pseudoLeviCivitaConnection, leviCivitaAux, dite_eq_left hY]
  simp [leviCivitaAuxOfMDiffAt, TensorialAt.mkHom₂_apply _ _ hX hZ, leviCivitaAuxInner]

public lemma pseudoLeviCivitaConnection_apply_inner_right
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    pseudoInner ℝ (X x) (pseudoLeviCivitaConnection I M Y x (Z x)) =
      (d% ⟪Y, X⟫ x (Z x) + d% ⟪X, Z⟫ x (Y x) - d% ⟪Z, Y⟫ x (X x)
      - ⟪Y ,VectorField.mlieBracket I Z X⟫ x
      - ⟪X, VectorField.mlieBracket I Y Z⟫ x
      + ⟪Z, VectorField.mlieBracket I X Y⟫ x) / 2 := by
  rw [real_pseudoInner_comm]
  exact pseudoLeviCivitaConnection_apply_inner _ hZ hY hX

public lemma isPseudoMetricCompatible_pseudoLeviCivitaConnection :
    (pseudoLeviCivitaConnection I M).IsPseudoMetricCompatible (M := M) (V := TangentSpace I) := by
  rw [isPseudoMetricCompatible_iff]
  intro x X Y Z hX hY hZ
  -- Normalise the expressions by swapping arguments for inner product and mlieBracket,
  -- until the swappable arguments are in order X < Y < Z.
  simp (disch := fun_prop) [pseudoLeviCivitaConnection_apply_inner,
    pseudoLeviCivitaConnection_apply_inner_right,
    fun x ↦ real_pseudoInner_comm _ (Z x),
    fun x ↦ real_pseudoInner_comm (X x) (Y x),
    mlieBracket_swap (V := Z),
    mlieBracket_swap (V := Y) (W := X)]
  ring

/-- `pseudoLeviCivitaConnection` is torsion-free. -/
@[simp]
public lemma torsion_pseudoLeviCivitaConnection_eq_zero :
    (pseudoLeviCivitaConnection I M).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x hX hY
  apply injective_inner_mdifferentiableAt_vectorField; ext Z hZ
  -- The pairing may end up with the connection on either side, so supply both rewrites.
  simp (disch := fun_prop) [pseudoLeviCivitaConnection_apply_inner_right I,
    mlieBracket_swap (V := Y) (W := X), mlieBracket_swap (V := Z) (W := X),
    mlieBracket_swap (V := Z) (W := Y), real_pseudoInner_comm]
  ring

/-- `pseudoLeviCivitaConnection` is a Levi-Civita connection (i.e., compatible and torsion-free) -/
@[simp]
public lemma isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection :
    (pseudoLeviCivitaConnection I M).IsPseudoLeviCivitaConnection :=
  ⟨isPseudoMetricCompatible_pseudoLeviCivitaConnection I,
    torsion_pseudoLeviCivitaConnection_eq_zero I⟩

end existence

end CovariantDerivative
