/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Relativity.General.JT.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.QuadraticForm
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Pseudosphere
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Neg
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.SpaceForm
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Surface

/-!
# Two-dimensional de Sitter space

The embedding space of de Sitter JT gravity is `ℝ³ = Fin 3 → ℝ` with the Minkowski form
`η = diag (-1, 1, 1)` (`PseudoRiemannian/JT/Basic.lean`), installed here as the pseudo-inner
product `PseudoInnerProductSpace.ofQuadraticForm η` (a scoped instance), so that
`⟪x, y⟫ = associated η x y` holds by `rfl`.

## i. Overview

Two-dimensional de Sitter space `dS₂` is the
pseudosphere `{⟪x, x⟫ = 1}` with the induced metric, a manifold modelled on
`EuclideanSpace ℝ (Fin 2)`. Its metric `g` has index one, so that the spacetime metric `-g` is
Lorentzian; `dS₂` is connected, of constant curvature `1` and of scalar curvature `R = 2`, the
dilaton's equation of motion in units of the de Sitter radius; in this sign convention the unit
sphere has positive scalar curvature. Conversely, every surface of index one with `R = 2` is
locally isometric to `dS₂`, from a neighbourhood of any point onto a neighbourhood of any point of
`dS₂`.

* `PseudoRiemannian.JT.instPseudoInnerProductSpace` (scoped): `⟪x, y⟫ = associated η x y`.
* `dS₂` (scoped notation): `pseudosphere (Fin 3 → ℝ) 1`.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`. The metric
of `dS₂` is induced from `η`, of signature `(-, +, +)`, and `PseudoRiemannian.IsLorentzian` and the
causal predicates, of signature `(+, -, …, -)`, are applied to `-g` (`PseudoRiemannian.negMetric`).

**Implementation notes**

`dS₂` is the pseudosphere `pseudosphere (Fin 3 → ℝ) 1` of the general theory, not a new type, so
its geometry comes from the theorems on quadrics.

## ii. Key results

* `inner_eq_associated_η`: the pairing is the polar form of `η`, by `rfl`.
* `index_eq_one`, `coindex_eq_two`: `η` has signature `(2, 1)`.
* `mem_dS2_iff`, `dS2Null_mem`: `dS₂ = {η = 1}` contains the null chart.
* `isLorentzian_negMetric_dS2`, `connectedSpace_dS2`: `-g` is Lorentzian and `dS₂` is
  connected.
* `hasConstantCurvature_dS2`, `scalarCurvature_dS2`: constant curvature `1`, `R = 2`.
* `exists_isometric_partialDiffeomorph_dS2`: a surface of index one with `R = 2` is locally
  isometric to `dS₂`, O'Neill's Corollary 8.15 in dimension two and index one.

## iii. Table of contents

- A. Two-dimensional de Sitter space
- B. Lorentzian surfaces of scalar curvature two are locally `dS₂`

## iv. References

* [CK] W. Cui, D. K. Kolchmeyer, *A de Sitter anti-scrambling algebra*, arXiv:2607.13665, §4.3.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Corollary 8.15 (p. 223).
-/

/-!
## A. Two-dimensional de Sitter space
-/

open QuadraticMap PseudoRiemannian Module
open scoped Manifold Topology

namespace PseudoRiemannian.JT

public section

/-- The weights `(-1, 1, 1)` of `η` do not vanish, so `η` is nondegenerate. -/
lemma associated_η_nondegenerate : (associated η).Nondegenerate :=
  QuadraticForm.nondegenerate_associated_weightedSumSquares_iff.mpr fun i ↦ by
    fin_cases i <;> norm_num

end

@[expose] public section

/-- The Minkowski pairing of the embedding space, `⟪x, y⟫ = associated η x y` by `rfl`: the
pseudo-inner product of the quadratic form `η` (`PseudoInnerProductSpace.ofQuadraticForm`). -/
noncomputable scoped instance instPseudoInnerProductSpace :
    PseudoInnerProductSpace ℝ (Fin 3 → ℝ) :=
  PseudoInnerProductSpace.ofQuadraticForm η associated_η_nondegenerate

scoped instance instFactFinrank : Fact (finrank ℝ (Fin 3 → ℝ) = 2 + 1) := ⟨by simp⟩

/-- _Two-dimensional de Sitter space_, the unit pseudosphere of `(ℝ³, η)`. -/
scoped notation "dS₂" => pseudosphere (Fin 3 → ℝ) (1 : ℝ)

end

public section

/-- The pairing is the polar form of `η`, by definition. -/
lemma inner_eq_associated_η (x y : Fin 3 → ℝ) : pseudoInner ℝ x y = associated η x y :=
  rfl

/-- `η` has index one: one negative weight. -/
lemma index_eq_one : PseudoInnerProductSpace.index (Fin 3 → ℝ) = 1 := by
  rw [PseudoInnerProductSpace.index_ofQuadraticForm_weightedSumSquares (fun i ↦ by
    fin_cases i <;> norm_num)]
  have : {i : Fin 3 | (![(-1 : ℝ), 1, 1] : Fin 3 → ℝ) i < 0} = {0} := by
    ext i
    fin_cases i <;> simp
  rw [this, Set.ncard_singleton]

/-- `η` has coindex two: two positive weights. -/
lemma coindex_eq_two : PseudoInnerProductSpace.coindex (Fin 3 → ℝ) = 2 := by
  have h := PseudoInnerProductSpace.coindex_add_index_eq_finrank (Fin 3 → ℝ)
  rw [index_eq_one, finrank_fin_fun] at h
  lia

lemma mem_dS2_iff {x : Fin 3 → ℝ} : x ∈ dS₂ ↔ η x = 1 := by
  rw [mem_pseudosphere, inner_eq_associated_η, associated_eq_self_apply]

/-- The null chart `dS2Null` lands in `dS₂` off its pole `u v = 1`. -/
lemma dS2Null_mem {u v : ℝ} (h : u * v ≠ 1) : dS2Null u v ∈ dS₂ :=
  mem_dS2_iff.mpr (η_dS2Null h)

/-- `dS₂` is Lorentzian for `-g`: its metric `g`, of a pseudosphere of `c > 0` in a space of
index one, has index one. -/
scoped instance isLorentzian_negMetric_dS2 :
    letI := negMetric (𝓡 2) dS₂
    IsLorentzian (𝓡 2) dS₂ :=
  isLorentzian_negMetric_iff.mpr fun x ↦ by
    rw [index_coe_pseudosphere, index_eq_one, ite_eq_right (not_lt.mpr zero_le_one)]

/-- `dS₂` is connected: a pseudosphere of `c > 0` in a space of coindex two. -/
scoped instance connectedSpace_dS2 : ConnectedSpace dS₂ :=
  isConnected_iff_connectedSpace.mp
    ((isConnected_pseudosphere_iff one_pos).mpr coindex_eq_two.ge)

/-- `dS₂` has constant curvature `1`, for its Levi-Civita connection. -/
lemma hasConstantCurvature_dS2 :
    (CovariantDerivative.pseudoLeviCivitaConnection (𝓡 2) dS₂).HasConstantCurvature 1 := by
  simpa using hasConstantCurvature_pseudoLeviCivitaConnection_pseudosphere (V := Fin 3 → ℝ) (c := 1)
    (n := 2)

/-- The scalar curvature of `dS₂` is `R = 2`, the equation of motion of the dilaton
([CK], (4.59)): `n (n - 1) / c` with `n = 2`, `c = 1`. -/
lemma scalarCurvature_dS2 (x : dS₂) :
    (CovariantDerivative.pseudoLeviCivitaConnection (𝓡 2) dS₂).scalarCurvature x = 2 := by
  rw [scalarCurvature_pseudoLeviCivitaConnection_pseudosphere]
  norm_num

end

/-!
## B. Lorentzian surfaces of scalar curvature two are locally `dS₂`
-/

section LocalRigidity

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {n : ℕ∞} [IsManifold I (n + 2) M] [cov.ContMDiffCovariantDerivative n]
  [cov.ContMDiffCovariantDerivative 1]

public section

/-- A surface of index one with `R = 2` near a point is locally isometric to `dS₂` there: for the
Levi-Civita connection of a `C²` metric `g` of index one (`-g` Lorentzian) on a
surface, `C^n` with `3 ≤ n` on a `C^(n+2)` manifold, of scalar curvature `2` near `p`, `p` has a
neighbourhood mapped onto a neighbourhood of any prescribed `p' ∈ dS₂` by a `C^n` isometric
partial diffeomorphism sending `p` to `p'`. The curvature is then constant `1` near `p`
(`R = (scal / 2)(…)` in dimension two), as is that of `dS₂`, and both have dimension two and index
one, so O'Neill's Corollary 8.15 applies (`IsPseudoLeviCivitaConnection`'s
`exists_isometric_partialDiffeomorph_of_index_eq_of_eventually`). -/
lemma exists_isometric_partialDiffeomorph_dS2_of_eventually
    [hM : letI := negMetric I M; IsLorentzian I M]
    (hdim : finrank ℝ E = 2) (hcov : cov.IsPseudoLeviCivitaConnection) (hn : 3 ≤ n) {p : M}
    (hscal : ∀ᶠ x in 𝓝 p, cov.scalarCurvature x = 2) (p' : dS₂) :
    ∃ Ψ : PartialDiffeomorph I (𝓡 2) M dS₂ n, p ∈ Ψ.source ∧ Ψ p = p' ∧
      ∀ x ∈ Ψ.source, IsIsometricAt I (𝓡 2) Ψ x := by
  have hK : ∀ᶠ x in 𝓝 p, cov.HasConstantCurvatureAt 1 x := hscal.mono fun x hx ↦ by
    have h := hcov.isPseudoMetricCompatible.hasConstantCurvatureAt_of_finrank_eq_two hdim x
    rwa [hx, div_self two_ne_zero] at h
  exact hcov.exists_isometric_partialDiffeomorph_of_index_eq_of_eventually
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) hn hK
    (.of_forall hasConstantCurvature_dS2) (by rw [hdim, finrank_euclideanSpace_fin])
    ((isLorentzian_negMetric_iff.mp hM p).trans
      (isLorentzian_negMetric_iff.mp isLorentzian_negMetric_dS2 p').symm)

/-- A surface of index one (`-g` Lorentzian) with `R = 2` is locally isometric to `dS₂`:
`exists_isometric_partialDiffeomorph_dS2_of_eventually` at every point `p`, from a
neighbourhood of `p` onto a neighbourhood of any prescribed `p' ∈ dS₂`. -/
lemma exists_isometric_partialDiffeomorph_dS2
    [letI := negMetric I M; IsLorentzian I M]
    (hdim : finrank ℝ E = 2) (hcov : cov.IsPseudoLeviCivitaConnection) (hn : 3 ≤ n)
    (hscal : ∀ x, cov.scalarCurvature x = 2) (p : M) (p' : dS₂) :
    ∃ Ψ : PartialDiffeomorph I (𝓡 2) M dS₂ n, p ∈ Ψ.source ∧ Ψ p = p' ∧
      ∀ x ∈ Ψ.source, IsIsometricAt I (𝓡 2) Ψ x :=
  exists_isometric_partialDiffeomorph_dS2_of_eventually hdim hcov hn (.of_forall hscal) p'

end

end LocalRigidity

end PseudoRiemannian.JT
