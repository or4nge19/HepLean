/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.LieAlgebra
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.LieDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.ZeroForm
public import PhyslibAlpha.ClassicalMechanics.Symplectic

/-!
# Hamiltonian vector fields

`DifferentialForm.IsHamiltonian I hmn Ω X f` is Hamilton's equation `i(X) Ω = d f`, a relation
between a `2`-form, a vector field and a `0`-form rather than a function `f ↦ X_f`: a function
needs `Ω♭` invertible (`DifferentialForm.IsStronglyNondegenerate`), the relation needs no
nondegeneracy, completeness, finite dimension or boundarylessness.

## i. Overview

Each theorem is stated on the
equation and asks only the part of "symplectic" its proof uses: uniqueness of solutions asks
injectivity of `Ω♭`, the infinitesimal invariance `θ_X Ω = 0` asks closedness, and the bracket of
symplectic fields, Noether's theorem and conservation of energy ask neither.

* `DifferentialForm.IsHamiltonian`: the equation `i(X) Ω = d f`.
* `DifferentialForm.hamiltonianFields Ω`: for a closed `Ω`, the Lie subalgebra of the vector
  fields that solve `i(X) Ω = d f` for some `f`.

**Conventions**

The sign is McDuff–Salamon's `i(X_H) ω = dH`. Mathlib's `VectorField.mlieBracket` is minus their
bracket, so the composition law reads `X_{f, g} = -⁅X_f, X_g⁆`.

**Implementation notes**

An observable is a `0`-form: `DifferentialForm.zeroFormEquiv` reads a function `H : M → 𝕜` as one,
and `DifferentialForm.lieDeriv_zeroForm_apply` reads `θ_X g` as the derivative of `g` along `X`,
which makes `lieDeriv_eq_zero_iff` a conservation law. Over `ℝ` the integral-curve hypothesis is
Mathlib's `IsMIntegralCurve`, through `IsMIntegralCurve.mfderiv_one`.

## ii. Key results

* `DifferentialForm.IsHamiltonian.unique`: for nondegenerate `Ω`, two solutions for the same `f`
  agree.
* `DifferentialForm.IsHamiltonian.lieDeriv_eq_zero`: `θ_X Ω = 0` for closed `Ω`.
* `DifferentialForm.isHamiltonian_neg_mlieBracket_of_symplectic`: for symplectic fields `X`, `Y`,
  the bracket `-⁅X, Y⁆` solves Hamilton's equation with Hamiltonian `Ω(X, Y)`;
  `DifferentialForm.IsHamiltonian.bracket`: `X_{f, g} = -⁅X_f, X_g⁆`.
* `DifferentialForm.IsHamiltonian.lieDeriv_eq_zero_iff`: **Noether's theorem**, Hamiltonian
  side: `g` is a first integral of `X` iff `Ω(X, X_g) = 0`;
  `DifferentialForm.IsHamiltonian.extDerivₗ_apply_eq_zero_of_isHamiltonianCurve`: the same along a
  Hamiltonian curve.
* `DifferentialForm.IsHamiltonian.interiorProduct_self_eq_zero`: **conservation of energy**,
  `d f (X) = Ω(X, X) = 0`.
* `DifferentialForm.lieDeriv_eq_extDerivₗ_interiorProduct_sub`: Cartan's formula for a primitive
  `dθ = -Ω`, `θ_X θ = d (i(X) θ) - i(X) Ω`.
* `DifferentialForm.IsHamiltonian.isHamiltonianCurve`,
  `DifferentialForm.IsHamiltonian.mfderiv_eq_of_isHamiltonianCurve`: an integral curve of a
  solution is a Hamiltonian curve (`DifferentialForm.IsHamiltonianCurve`), and for nondegenerate
  `Ω` a Hamiltonian curve is an integral curve of every solution.

## iii. Table of contents

- A. Hamiltonian vector fields

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer (1989),
  §16, §38 and §40.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd edition, Oxford University
  Press (2017), §3.1, Propositions 3.1.5 and 3.1.10.
-/

/-!
## A. Hamiltonian vector fields
-/

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff
open ContinuousAlternatingMap

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners 𝕜 E HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I 1 M]
  {m n : ℕ∞ω}

namespace DifferentialForm

/-- Hamilton's equation `i(X) Ω = d f`, as a relation between the three objects it names. -/
def IsHamiltonian [IsManifold I (minSmoothness 𝕜 2) M] (hmn : m + 1 ≤ n)
    (Ω : DifferentialForm (M := M) I 𝕜 2 m)
    (X : Cₛ^m⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : DifferentialForm (M := M) I 𝕜 0 n) : Prop :=
  DifferentialForm.interiorProduct I X Ω = DifferentialForm.extDerivₗ I hmn f

/-- Two solutions of `i(X) Ω = d f` for the same `f` agree, for nondegenerate `Ω`. Nondegeneracy
is used as injectivity of `Ω♭` alone. -/
lemma IsHamiltonian.unique [IsManifold I (minSmoothness 𝕜 2) M] {hmn : m + 1 ≤ n}
    {Ω : DifferentialForm (M := M) I 𝕜 2 m}
    {X Y : Cₛ^m⟮I; E, (TangentSpace I : M → Type _)⟯}
    {f : DifferentialForm (M := M) I 𝕜 0 n}
    (hnd : IsNondegenerate I Ω) (hX : IsHamiltonian I hmn Ω X f)
    (hY : IsHamiltonian I hmn Ω Y f) : X = Y :=
  ContMDiffSection.ext fun x ↦ (isNondegenerate_iff I Ω).1 hnd x
    (congrFun (congrArg DFunLike.coe (hX.trans hY.symm)) x)

/-- An integral curve of a solution of `i(X) Ω = d f` is a Hamiltonian curve of `(Ω, f)`; over
`ℝ` the hypothesis `hc` is `IsMIntegralCurve.mfderiv_one`. -/
lemma IsHamiltonian.isHamiltonianCurve [IsManifold I (minSmoothness 𝕜 2) M] {hmn : m + 1 ≤ n}
    {Ω : DifferentialForm (M := M) I 𝕜 2 m} {X : Cₛ^m⟮I; E, (TangentSpace I : M → Type _)⟯}
    {f : DifferentialForm (M := M) I 𝕜 0 n} (hX : IsHamiltonian I hmn Ω X f) {c : 𝕜 → M}
    (hc : ∀ t, mfderiv 𝓘(𝕜) I c t (1 : 𝕜) = X (c t)) :
    IsHamiltonianCurve I hmn Ω f c := fun t ↦ by
  rw [hc t]
  exact congrFun (congrArg DFunLike.coe hX) (c t)

/-- Conversely, for nondegenerate `Ω`, a Hamiltonian curve of `(Ω, f)` is an integral curve of
every solution `X` of `i(X) Ω = d f`. Nondegeneracy is consumed as injectivity of `Ω♭` only. -/
lemma IsHamiltonian.mfderiv_eq_of_isHamiltonianCurve [IsManifold I (minSmoothness 𝕜 2) M]
    {hmn : m + 1 ≤ n} {Ω : DifferentialForm (M := M) I 𝕜 2 m} (hnd : IsNondegenerate I Ω)
    {X : Cₛ^m⟮I; E, (TangentSpace I : M → Type _)⟯} {f : DifferentialForm (M := M) I 𝕜 0 n}
    (hX : IsHamiltonian I hmn Ω X f) {c : 𝕜 → M} (hc : IsHamiltonianCurve I hmn Ω f c) (t : 𝕜) :
    mfderiv 𝓘(𝕜) I c t (1 : 𝕜) = X (c t) :=
  (isNondegenerate_iff I Ω).1 hnd (c t)
    ((hc t).trans (congrFun (congrArg DFunLike.coe hX) (c t)).symm)

/-- For a closed `2`-form, Cartan's formula loses its second summand: `θ_X Ω = d (i(X) Ω)`. -/
lemma lieDeriv_eq_extDerivₗ_interiorProduct [IsManifold I (minSmoothness 𝕜 2) M]
    (hmn : m + 1 ≤ n) {Ω : DifferentialForm (M := M) I 𝕜 2 n}
    (hcl : DifferentialForm.extDerivₗ I hmn Ω = 0)
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    DifferentialForm.lieDeriv I hmn X 2 Ω =
      DifferentialForm.extDerivₗ I hmn (DifferentialForm.interiorProduct I X Ω) := by
  rw [DifferentialForm.lieDeriv_succ, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hcl, _root_.map_zero, add_zero]

/-- `θ_X Ω = 0`, the infinitesimal invariance of `Ω` (Arnold, §38 A): a solution of
`i(X) Ω = d f` preserves `Ω` infinitesimally. It uses closedness of `Ω` and `d ∘ d = 0`, and no
nondegeneracy of either strength. Three regularities: `Ω`, `X` of class `m`, `f` of class `n`, the
conclusion of class `p`. -/
lemma IsHamiltonian.lieDeriv_eq_zero [IsManifold I (minSmoothness 𝕜 2) M]
    {p : ℕ∞ω} (hpm : p + 1 ≤ m) (hmn : m + 1 ≤ n) (hn : minSmoothness 𝕜 2 ≤ n)
    {Ω : DifferentialForm (M := M) I 𝕜 2 m}
    {X : Cₛ^m⟮I; E, (TangentSpace I : M → Type _)⟯}
    {f : DifferentialForm (M := M) I 𝕜 0 n}
    (hcl : DifferentialForm.extDerivₗ I hpm Ω = 0) (hX : IsHamiltonian I hmn Ω X f) :
    DifferentialForm.lieDeriv I hpm X 2 Ω = 0 := by
  rw [lieDeriv_eq_extDerivₗ_interiorProduct I hpm hcl X, hX]
  exact congrFun (congrArg DFunLike.coe
    (DifferentialForm.extDerivₗ_comp_extDerivₗ I hmn hpm hn)) f

/-- McDuff–Salamon, Proposition 3.1.5: if `X` and `Y` are symplectic, `θ_X Ω = 0` and `i(Y) Ω`
closed, then `-⁅X, Y⁆` solves Hamilton's equation with Hamiltonian `Ω(X, Y)`. Neither field is
assumed Hamiltonian, `Ω` is assumed neither symplectic nor nondegenerate, and the Hamiltonian is
produced rather than chosen. -/
lemma isHamiltonian_neg_mlieBracket_of_symplectic [IsManifold I (minSmoothness 𝕜 2) M]
    (hnn : n + 1 ≤ n) {Ω : DifferentialForm (M := M) I 𝕜 2 n}
    {X Y : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : DifferentialForm.lieDeriv I hnn X 2 Ω = 0)
    (hY : DifferentialForm.extDerivₗ I hnn (DifferentialForm.interiorProduct I Y Ω) = 0) :
    IsHamiltonian I hnn Ω (-ContMDiffSection.mlieBracket I hnn X Y)
      (DifferentialForm.interiorProduct I Y (DifferentialForm.interiorProduct I X Ω)) := by
  have key := DifferentialForm.lieDeriv_interiorProduct I hnn X Y Ω
  rw [hX, _root_.map_zero, sub_zero,
    DifferentialForm.lieDeriv_succ, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hY, _root_.map_zero, add_zero,
    DifferentialForm.interiorProduct_comm I X Y Ω, _root_.map_neg] at key
  have key2 : DifferentialForm.interiorProduct I (ContMDiffSection.mlieBracket I hnn X Y) Ω =
      -(DifferentialForm.extDerivₗ I hnn) (DifferentialForm.interiorProduct I Y
        (DifferentialForm.interiorProduct I X Ω)) := by
    refine Eq.trans ?_ key.symm
    congr 1
  rw [IsHamiltonian, _root_.map_neg, LinearMap.neg_apply, key2, neg_neg]

/-- `X_{\{f, g\}} = -⁅X_f, X_g⁆`, as a relation: if `X` solves the equation for `f` and `Y` for
`g`, then `-⁅X, Y⁆` solves it for `Ω(X, Y)`. The sign is Mathlib's derivation bracket against
McDuff–Salamon's convention. -/
lemma IsHamiltonian.bracket [IsManifold I (minSmoothness 𝕜 2) M]
    (hnn : n + 1 ≤ n) (hn : minSmoothness 𝕜 2 ≤ n) {Ω : DifferentialForm (M := M) I 𝕜 2 n}
    {X Y : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯}
    {f g : DifferentialForm (M := M) I 𝕜 0 n}
    (hcl : DifferentialForm.extDerivₗ I hnn Ω = 0)
    (hX : IsHamiltonian I hnn Ω X f) (hY : IsHamiltonian I hnn Ω Y g) :
    IsHamiltonian I hnn Ω (-ContMDiffSection.mlieBracket I hnn X Y)
      (DifferentialForm.interiorProduct I Y (DifferentialForm.interiorProduct I X Ω)) :=
  isHamiltonian_neg_mlieBracket_of_symplectic I hnn
    (hX.lieDeriv_eq_zero I hnn hnn hn hcl)
    (by rw [hY]; exact congrFun (congrArg DFunLike.coe
      (DifferentialForm.extDerivₗ_comp_extDerivₗ I hnn hnn hn)) g)

/-- `θ_X g = -Ω(X, X_g)` whenever `Y` solves the equation for `g`. The field `X` is arbitrary: it
need not be Hamiltonian, and `Ω` need be neither closed nor nondegenerate. -/
lemma IsHamiltonian.lieDeriv_zeroForm [IsManifold I (minSmoothness 𝕜 2) M]
    (hnn : n + 1 ≤ n) {Ω : DifferentialForm (M := M) I 𝕜 2 n}
    {X Y : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯}
    {g : DifferentialForm (M := M) I 𝕜 0 n} (hY : IsHamiltonian I hnn Ω Y g) :
    DifferentialForm.lieDeriv I hnn X 0 g =
      -DifferentialForm.interiorProduct I Y (DifferentialForm.interiorProduct I X Ω) := by
  rw [DifferentialForm.lieDeriv_zero, LinearMap.comp_apply, ← hY,
    ContMDiffSection.ofLe_self, DifferentialForm.interiorProduct_comm I X Y Ω]

/-- **Noether's theorem**, Hamiltonian side, infinitesimally: `g` is a first integral of `X` if and
only if `Ω(X, X_g)` vanishes. With `X` a Hamiltonian field of `f` the right-hand side is the
Poisson bracket `{f, g}`. -/
lemma IsHamiltonian.lieDeriv_eq_zero_iff [IsManifold I (minSmoothness 𝕜 2) M]
    (hnn : n + 1 ≤ n) {Ω : DifferentialForm (M := M) I 𝕜 2 n}
    {X Y : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯}
    {g : DifferentialForm (M := M) I 𝕜 0 n} (hY : IsHamiltonian I hnn Ω Y g) :
    DifferentialForm.lieDeriv I hnn X 0 g = 0 ↔
      DifferentialForm.interiorProduct I Y (DifferentialForm.interiorProduct I X Ω) = 0 := by
  rw [hY.lieDeriv_zeroForm I hnn (X := X), neg_eq_zero]

/-- **Conservation of energy**: a solution of `i(X) Ω = d f` annihilates its own Hamiltonian,
`d f (X) = Ω(X, X) = 0`. Only the alternation of `Ω` is used. -/
lemma IsHamiltonian.interiorProduct_self_eq_zero [IsManifold I (minSmoothness 𝕜 2) M]
    (hnn : n + 1 ≤ n) {Ω : DifferentialForm (M := M) I 𝕜 2 n}
    {X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯}
    {f : DifferentialForm (M := M) I 𝕜 0 n} (hX : IsHamiltonian I hnn Ω X f) :
    DifferentialForm.interiorProduct I X (DifferentialForm.extDerivₗ I hnn f) = 0 := by
  rw [← hX]
  exact DifferentialForm.interiorProduct_interiorProduct I X Ω

/-- **Noether's theorem** along a Hamiltonian curve, Hamiltonian side: if `Y` solves `i(Y) Ω = d g`
and annihilates `d f`, then `g` has zero derivative along every Hamiltonian curve `c` of `(Ω, f)`:
`d g (ċ) = Ω(Y, ċ) = -Ω(ċ, Y) = -d f (Y) = 0`. Neither closedness nor nondegeneracy is used. -/
lemma IsHamiltonian.extDerivₗ_apply_eq_zero_of_isHamiltonianCurve
    [IsManifold I (minSmoothness 𝕜 2) M] (hnn : n + 1 ≤ n) {Ω : DifferentialForm (M := M) I 𝕜 2 n}
    {Y : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯} {f g : DifferentialForm (M := M) I 𝕜 0 n}
    (hY : IsHamiltonian I hnn Ω Y g)
    (hYf : DifferentialForm.interiorProduct I Y (DifferentialForm.extDerivₗ I hnn f) = 0)
    {c : 𝕜 → M} (hc : IsHamiltonianCurve I hnn Ω f c) (t : 𝕜) :
    DifferentialForm.extDerivₗ I hnn g (c t) ![mfderiv 𝓘(𝕜) I c t (1 : 𝕜)] = 0 :=
  (congrArg (fun σ : DifferentialForm (M := M) I 𝕜 1 n ↦ σ (c t) ![mfderiv 𝓘(𝕜) I c t (1 : 𝕜)])
    hY).symm.trans (((congrArg (Ω (c t)) (funext fun i ↦ by fin_cases i <;> rfl :
      ![Y (c t), mfderiv 𝓘(𝕜) I c t (1 : 𝕜)] =
        ![mfderiv 𝓘(𝕜) I c t (1 : 𝕜), Y (c t)] ∘ Equiv.swap (0 : Fin 2) 1)).trans
      ((Ω (c t)).toAlternatingMap.map_swap (v := ![mfderiv 𝓘(𝕜) I c t (1 : 𝕜), Y (c t)])
        (i := 0) (j := 1) (by decide))).trans (neg_eq_zero.2
      ((congrArg (fun φ : TangentSpace I (c t) [⋀^Fin 1]→L[𝕜] 𝕜 ↦ φ ![Y (c t)]) (hc t)).trans
        (congrArg (fun σ : DifferentialForm (M := M) I 𝕜 0 n ↦ σ (c t) ![]) hYf))))

/-- **Cartan's formula** for a primitive: if `dθ = -Ω`, then `θ_X θ = d (i(X) θ) - i(X) Ω` for every
field `X`. No closedness of `Ω` beyond `dθ = -Ω`, no nondegeneracy. -/
lemma lieDeriv_eq_extDerivₗ_interiorProduct_sub [IsManifold I (minSmoothness 𝕜 2) M]
    (hnn : n + 1 ≤ n) {θ : DifferentialForm (M := M) I 𝕜 1 n}
    {Ω : DifferentialForm (M := M) I 𝕜 2 n} (hθ : DifferentialForm.extDerivₗ I hnn θ = -Ω)
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    DifferentialForm.lieDeriv I hnn X 1 θ =
      DifferentialForm.extDerivₗ I hnn (DifferentialForm.interiorProduct I X θ) -
        DifferentialForm.interiorProduct I X Ω := by
  rw [DifferentialForm.lieDeriv_succ, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hθ, map_neg, ContMDiffSection.ofLe_self, sub_eq_add_neg]

/-- **Cartan's formula** for a primitive, Hamiltonian side: if `dθ = -Ω` and `i(X) Ω = d g`, then
`θ_X θ = d (i(X) θ - g)`. -/
lemma IsHamiltonian.lieDeriv_eq_extDerivₗ_sub [IsManifold I (minSmoothness 𝕜 2) M]
    (hnn : n + 1 ≤ n) {θ : DifferentialForm (M := M) I 𝕜 1 n}
    {Ω : DifferentialForm (M := M) I 𝕜 2 n} {X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯}
    {g : DifferentialForm (M := M) I 𝕜 0 n} (hX : IsHamiltonian I hnn Ω X g)
    (hθ : DifferentialForm.extDerivₗ I hnn θ = -Ω) :
    DifferentialForm.lieDeriv I hnn X 1 θ =
      DifferentialForm.extDerivₗ I hnn (DifferentialForm.interiorProduct I X θ - g) := by
  rw [lieDeriv_eq_extDerivₗ_interiorProduct_sub I hnn hθ X, hX, map_sub]

/-- If moreover `i(X) θ = g`, then `θ_X θ = 0`. -/
lemma IsHamiltonian.lieDeriv_eq_zero_of_interiorProduct [IsManifold I (minSmoothness 𝕜 2) M]
    (hnn : n + 1 ≤ n) {θ : DifferentialForm (M := M) I 𝕜 1 n}
    {Ω : DifferentialForm (M := M) I 𝕜 2 n} {X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯}
    {g : DifferentialForm (M := M) I 𝕜 0 n} (hX : IsHamiltonian I hnn Ω X g)
    (hθ : DifferentialForm.extDerivₗ I hnn θ = -Ω)
    (hi : DifferentialForm.interiorProduct I X θ = g) :
    DifferentialForm.lieDeriv I hnn X 1 θ = 0 := by
  rw [hX.lieDeriv_eq_extDerivₗ_sub I hnn hθ, hi, sub_self, _root_.map_zero]

section LieSub

variable [IsManifold I n M] [hfact : Fact (minSmoothness 𝕜 ∞ ≤ n)]

/-- The Hamiltonian vector fields of a closed `Ω` (Arnold, §40): the vector fields that solve
`i(X) Ω = d f` for some `f`, as a Lie subalgebra of the `C^n` vector fields. The bracket's
Hamiltonian is the one `isHamiltonian_neg_mlieBracket_of_symplectic` produces, so no
nondegeneracy is used. -/
def hamiltonianFields (Ω : DifferentialForm (M := M) I 𝕜 2 n)
    (hcl : haveI : IsManifold I (minSmoothness 𝕜 2) M :=
        .of_le (minSmoothness_infty_le_iff.1 hfact.out).2
      DifferentialForm.extDerivₗ I (minSmoothness_infty_le_iff.1 hfact.out).1 Ω = 0) :
    LieSubalgebra 𝕜 Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  haveI : IsManifold I (minSmoothness 𝕜 2) M :=
    .of_le (minSmoothness_infty_le_iff.1 hfact.out).2
  { carrier := {X | ∃ f : DifferentialForm (M := M) I 𝕜 0 n,
      IsHamiltonian I (minSmoothness_infty_le_iff.1 hfact.out).1 Ω X f}
    add_mem' := fun {X Y} hX hY ↦ by
      obtain ⟨f, hf⟩ := hX
      obtain ⟨g, hg⟩ := hY
      refine ⟨f + g, ?_⟩
      rw [IsHamiltonian, map_add, LinearMap.add_apply, hf, hg, map_add]
    zero_mem' := by
      refine ⟨0, ?_⟩
      rw [IsHamiltonian, _root_.map_zero, LinearMap.zero_apply, _root_.map_zero]
    smul_mem' := fun c {X} hX ↦ by
      obtain ⟨f, hf⟩ := hX
      refine ⟨c • f, ?_⟩
      rw [IsHamiltonian, map_smul, LinearMap.smul_apply, hf, map_smul]
    lie_mem' := fun {X Y} hX hY ↦ by
      obtain ⟨f, hf⟩ := hX
      obtain ⟨g, hg⟩ := hY
      have h : DifferentialForm.interiorProduct I (-ContMDiffSection.mlieBracket I
            (minSmoothness_infty_le_iff.1 hfact.out).1 X Y) Ω =
          DifferentialForm.extDerivₗ I (minSmoothness_infty_le_iff.1 hfact.out).1
            (DifferentialForm.interiorProduct I Y
              (DifferentialForm.interiorProduct I X Ω)) :=
        hf.bracket I (minSmoothness_infty_le_iff.1 hfact.out).1
          (minSmoothness_infty_le_iff.1 hfact.out).2 hcl hg
      rw [_root_.map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg, ← _root_.map_neg] at h
      exact ⟨_, h⟩ }

end LieSub

end DifferentialForm

section RealLine

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {M₀ : Type*} [TopologicalSpace M₀]
  [ChartedSpace H₀ M₀]

/-- Mathlib's integral curves (`IsMIntegralCurve`, over `ℝ`) are the `hc` of
`DifferentialForm.IsHamiltonian.isHamiltonianCurve`: `T_t γ (1) = X (γ t)`. -/
lemma IsMIntegralCurve.mfderiv_one {γ : ℝ → M₀} {X : (x : M₀) → TangentSpace I₀ x}
    (h : IsMIntegralCurve γ X) (t : ℝ) : mfderiv 𝓘(ℝ) I₀ γ t (1 : ℝ) = X (γ t) :=
  (congrArg (fun T : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I₀ (γ t) ↦ T (1 : ℝ))
    (h t).mfderiv).trans (one_smul ℝ (X (γ t)))

end RealLine

end
