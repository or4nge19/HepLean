/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Alex Vergara Gil
-/
module

public import Mathlib.LinearAlgebra.Trace
public import PhyslibAlpha.Mathematics.ForMathlib.ContinuousLinearMap
public import Physlib.Relativity.Tensors.RealTensor.Metrics.Basic
public import Physlib.Relativity.Tensors.RealTensor.Units.Basic
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibAlpha.Mathematics.Calculus.MatrixDeriv
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
public import PhyslibAlpha.Relativity.Tensors.Reindexing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!

# Coordinate metric fields

Spacetime coordinate metric fields `g_{μν}` and inverse metric fields `g^{μν}` on `SpaceTime d`,
together with symmetry, differentiability, and Kronecker-delta contraction identities.

## i. Overview

On a coordinate chart in `(1 + d)` spacetime dimensions, the metric tensor field `g_{μν}`
determines spacetime intervals, raises and lowers indices via its inverse `g^{μν}`, and satisfies
the mutual inverse contraction `g_{μρ} g^{ρν} = δ_μ^ν` on the regular coordinate patch `domain`
where the metric is nondegenerate. Here `SpaceTime d` and `realLorentzTensor d` serve as the
coordinate carrier and tensor index space, while all curved-space contractions and index
raising/lowering are carried out explicitly with the chart metric `g` and inverse `ginv` rather
than the flat Minkowski metric `η`. On `domain`, the inverse metric is automatically symmetric,
agrees with the matrix inverse of the covariant components, and inherits componentwise
differentiability from `g`. Evaluating the metric on arbitrary vectors gives the bilinear pairing
used to lower indices in the Levi-Civita connection.

## ii. Key results

- `CoordinateMetric` : spacetime metric and inverse metric fields on a coordinate chart with
  symmetry and mutual inverse contractions.
- `CoordinateMetric.gComp`, `CoordinateMetric.ginvComp` : standard-basis components `g_{μν}` and
  `g^{μν}` indexed by `Fin 1 ⊕ Fin d`.
- `CoordinateMetric.ofInvLeft` : derives the right-inverse contraction from the left-inverse
  contraction.
- `CoordinateMetric.const`, `CoordinateMetric.minkowski` : constant metric fields and the
  `(1 + d)`-dimensional flat Minkowski metric built from `η' d` and `η d`.
- `CoordinateMetric.ofComponents` : a coordinate metric from component functions `g_{μν}` and
  `g^{μν}`, with `CoordinateMetric.covTensorOfComp`, `CoordinateMetric.contraTensorOfComp` and
  their standard-basis evaluation lemmas.
- `CoordinateMetric.ginv_symm`, `CoordinateMetric.ginvComp_symm` : symmetry of the inverse metric
  on the regular domain.
- `CoordinateMetric.deriv_ginvComp` : the derivative `∂_μ g^{kl}` of the inverse metric components,
  in terms of `∂_μ g_{ρn}`.
- `CoordinateMetric.ginvComp_differentiableAt` : differentiability of inverse metric components at
  interior points of the regular domain.
- `CoordinateMetric.sum_g_mul_ginv`, `CoordinateMetric.sum_ginv_mul_g` : Kronecker-delta
  contraction identities on the regular domain.
- `CoordinateMetric.sum_ginvComp_mul_gComp` : the trace of the metric,
  `∑ μ ν, g^{μν} g_{μν} = 1 + d`.
- `CoordinateMetric.transpose_ginvMatrix`, `CoordinateMetric.ginvMatrix_mul_gMatrix` : symmetry of
  the inverse metric matrix and both matrix inverse relations on the regular domain.
- `CoordinateMetric.contract_ginvComp_gComp` : recovering a vector from its metric-lowered
  components by raising the index with the inverse metric.
- `CoordinateMetric.metricForm` pairs two spacetime vectors using the chart metric.
- `CoordinateMetric.contDiffAt_metricForm_iff` relates its regularity to that of its components.
- `CoordinateMetric.trace_inverse_comp` computes the metric trace of any bilinear form.
- `CoordinateMetric.ofMetricForm` reads a metric on any set where the form is invertible
  and symmetric. Reading it back recovers the original form throughout that set.

## iii. Table of contents

- A. Coordinate metric structure
  - A.1. Metric components and matrix representation
  - A.2. Constant and Minkowski metrics
  - A.3. Inverse metric symmetry, differentiability, and contractions
  - A.4. Metrics from component functions
- B. The metric on spacetime vectors
- C. From a bilinear form to a coordinate metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 2, Sec. 2.3. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.4.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Metric Tensors. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 2, The Metric Again
  (https://arxiv.org/pdf/gr-qc/9712019#page=54). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor

/-!

## A. Coordinate metric structure

A coordinate metric carries a covariant metric field `g_{μν}`, a contravariant inverse metric
field `g^{μν}`, symmetry of `g`, and the regular coordinate patch `domain` on which `g` and `ginv`
contract to the Kronecker delta.

-/

/-- A spacetime metric tensor field `g_{μν}` and its inverse `g^{μν}` on a coordinate chart
`SpaceTime d` that are symmetric and mutual inverses on the regular coordinate patch `domain`.
Carrying `ginv` explicitly alongside `domain` allows closed-form inverse metrics (such as diagonal
or constant metrics) to be used directly on open chart domains where the metric is nondegenerate,
without inverting matrices pointwise. -/
structure CoordinateMetric (d : ℕ := 3) where
  /-- Covariant metric tensor field `g_{μν}` on `SpaceTime d`. -/
  g : SpaceTime d → ℝT[d, .down, .down]
  /-- Contravariant inverse metric tensor field `g^{μν}` on `SpaceTime d`. -/
  ginv : SpaceTime d → ℝT[d, .up, .up]
  /-- Coordinate domain where the metric is nondegenerate and invertible. -/
  domain : Set (SpaceTime d)
  /-- Symmetry of the covariant metric tensor: `g_{μν} = g_{νμ}`. -/
  symm : ∀ x, {g x | μ ν = g x | ν μ}ᵀ
  /-- Left inverse contraction `g_{μρ} g^{ρν} = δ_μ^ν` on `domain`. -/
  inv_left : ∀ x ∈ domain,
    permT id (IsReindexing.auto) {g x | μ ρ ⊗ ginv x | ρ ν}ᵀ =
      unitTensor (S := realLorentzTensor d) .up
  /-- Right inverse contraction `g^{μρ} g_{ρν} = δ^μ_ν` on `domain`. -/
  inv_right : ∀ x ∈ domain,
    permT id (IsReindexing.auto) {ginv x | μ ρ ⊗ g x | ρ ν}ᵀ =
      unitTensor (S := realLorentzTensor d) .down

namespace CoordinateMetric

/-!

### A.1. Metric components and matrix representation

Evaluating the covariant and inverse metric fields in the standard basis gives coordinate
components `g_{μν}` and `g^{μν}` and their corresponding `(Fin 1 ⊕ Fin d)`-indexed matrices.

-/

/-- Standard-basis covariant metric component `g_{μν}` at a spacetime point. -/
noncomputable def gComp {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (Tensor.basis _).repr (C.g x) ![μ, ν]

/-- Standard-basis contravariant inverse metric component `g^{μν}` at a spacetime point. -/
noncomputable def ginvComp {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (Tensor.basis _).repr (C.ginv x) ![μ, ν]

/-- Standard-basis evaluation of the covariant metric matches `gComp`. -/
lemma g_basis_repr_apply {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (b : ComponentIdx (S := realLorentzTensor d) ![.down, .down]) :
    (Tensor.basis _).repr (C.g x) b = C.gComp x (b 0) (b 1) := by
  have hb : b = ![b 0, b 1] := by ext i; fin_cases i <;> rfl
  simpa [gComp] using congrArg ((Tensor.basis _).repr (C.g x)) hb

/-- Standard-basis evaluation of the inverse metric matches `ginvComp`. -/
lemma ginv_basis_repr_apply {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (b : ComponentIdx (S := realLorentzTensor d) ![.up, .up]) :
    (Tensor.basis _).repr (C.ginv x) b = C.ginvComp x (b 0) (b 1) := by
  have hb : b = ![b 0, b 1] := by ext i; fin_cases i <;> rfl
  simpa [ginvComp] using congrArg ((Tensor.basis _).repr (C.ginv x)) hb

/-- Matrix of covariant metric components `g_{μν}` at a spacetime point. -/
noncomputable def gMatrix {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.of (C.gComp x)

/-- Matrix of contravariant inverse metric components `g^{μν}` at a spacetime point. -/
noncomputable def ginvMatrix {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.of (C.ginvComp x)

/-- Symmetry of covariant metric components: `g_{μν} = g_{νμ}`. -/
lemma gComp_symm {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    C.gComp x μ ν = C.gComp x ν μ := by
  have h := congrArg (fun t : ℝT[d, .down, .down] => (Tensor.basis _).repr t ![μ, ν]) (C.symm x)
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    IsReindexing.inv_eq_of_rightInverse ![1, 0] ![1, 0] (by decide) (by decide)] at h
  have hp : (fun i : Fin 2 => ![μ, ν] (![1, 0] i)) = ![ν, μ] := by
    ext i; fin_cases i <;> rfl
  simpa [gComp, hp] using h

/-- Componentwise expansion of the left contraction `g_{μρ} g^{ρν}`. -/
lemma contr_g_ginv_basis_repr {d : ℕ} (G : ℝT[d, .down, .down]) (Ginv : ℝT[d, .up, .up])
    {h : IsReindexing (Fin.append ![Color.down, Color.down] ![Color.up, Color.up] ∘
      Fin.succSuccAbove 1 2) ![(realLorentzTensor d).τ Color.up, Color.up] id}
    (b : ComponentIdx (S := realLorentzTensor d) ![(realLorentzTensor d).τ Color.up, Color.up]) :
    (Tensor.basis _).repr (permT id h {G | μ ρ ⊗ Ginv | ρ ν}ᵀ) b =
      ∑ ρ : Fin 1 ⊕ Fin d,
        (Tensor.basis _).repr G ![b 0, ρ] * (Tensor.basis _).repr Ginv ![ρ, b 1] := by
  simp only [permT_basis_repr_symm_apply, contrT_basis_repr_apply_eq_fin,
    prodT_basis_repr_apply, basisIdxCongr_const, Equiv.refl_apply]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 1
  · congr 1; ext i; fin_cases i <;> rfl
  · congr 1; ext i; fin_cases i <;> rfl

/-- Componentwise expansion of the right contraction `g^{μρ} g_{ρν}`. -/
lemma contr_ginv_g_basis_repr {d : ℕ} (G : ℝT[d, .down, .down]) (Ginv : ℝT[d, .up, .up])
    {h : IsReindexing (Fin.append ![Color.up, Color.up] ![Color.down, Color.down] ∘
      Fin.succSuccAbove 1 2) ![(realLorentzTensor d).τ Color.down, Color.down] id}
    (b : ComponentIdx (S := realLorentzTensor d)
      ![(realLorentzTensor d).τ Color.down, Color.down]) :
    (Tensor.basis _).repr (permT id h {Ginv | μ ρ ⊗ G | ρ ν}ᵀ) b =
      ∑ ρ : Fin 1 ⊕ Fin d,
        (Tensor.basis _).repr Ginv ![b 0, ρ] * (Tensor.basis _).repr G ![ρ, b 1] := by
  simp only [permT_basis_repr_symm_apply, contrT_basis_repr_apply_eq_fin,
    prodT_basis_repr_apply, basisIdxCongr_const, Equiv.refl_apply]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 1
  · congr 1; ext i; fin_cases i <;> rfl
  · congr 1; ext i; fin_cases i <;> rfl

/-!

### A.2. Constant and Minkowski metrics

A coordinate metric is uniquely determined on its regular domain by symmetry and the single
left-inverse contraction `g_{μρ} g^{ρν} = δ_μ^ν`; constant metrics and the flat Minkowski metric
`η` provide globally regular examples on `SpaceTime d`.

-/

/-- Construct a coordinate metric from the covariant metric, its inverse, symmetry, and the
left-inverse contraction `g_{μρ} g^{ρν} = δ_μ^ν` on `domain`, which also determines the
right-inverse contraction `g^{μρ} g_{ρν} = δ^μ_ν`. -/
noncomputable def ofInvLeft {d : ℕ}
    (g : SpaceTime d → ℝT[d, .down, .down])
    (ginv : SpaceTime d → ℝT[d, .up, .up])
    (domain : Set (SpaceTime d))
    (symm : ∀ x, {g x | μ ν = g x | ν μ}ᵀ)
    (inv_left : ∀ x ∈ domain,
      permT id (IsReindexing.auto) {g x | μ ρ ⊗ ginv x | ρ ν}ᵀ =
        unitTensor (S := realLorentzTensor d) .up) : CoordinateMetric d where
  g := g
  ginv := ginv
  domain := domain
  symm := symm
  inv_left := inv_left
  inv_right := fun x hx => by
    let G : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
      Matrix.of fun i j => (Tensor.basis _).repr (g x) ![i, j]
    let Ginv : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
      Matrix.of fun i j => (Tensor.basis _).repr (ginv x) ![i, j]
    have hmul : G * Ginv = 1 := by
      ext i j
      have h := congrArg (fun t : (realLorentzTensor d).Tensor
          ![(realLorentzTensor d).τ Color.up, Color.up] =>
        (Tensor.basis _).repr t ![i, j]) (inv_left x hx)
      rw [contr_g_ginv_basis_repr, realLorentzTensor.unitTensor_repr_apply] at h
      simpa [G, Ginv, Matrix.mul_apply, Matrix.one_apply] using h
    have hmul' : Ginv * G = 1 := mul_eq_one_comm.2 hmul
    apply (Tensor.basis _).repr.injective
    ext b
    rw [contr_ginv_g_basis_repr, realLorentzTensor.unitTensor_repr_apply]
    simpa [G, Ginv, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hmul' (b 0)) (b 1)

/-- Constant symmetric invertible metric field defined everywhere on `SpaceTime d`. -/
noncomputable def const {d : ℕ} (G : ℝT[d, .down, .down]) (Ginv : ℝT[d, .up, .up])
    (hsymm : {G | μ ν = G | ν μ}ᵀ)
    (hinv : permT id (IsReindexing.auto) {G | μ ρ ⊗ Ginv | ρ ν}ᵀ =
      unitTensor (S := realLorentzTensor d) .up) : CoordinateMetric d :=
  ofInvLeft (fun _ => G) (fun _ => Ginv) Set.univ (fun _ => hsymm) (fun _ _ => hinv)

/-- The `(1 + d)`-dimensional flat Minkowski spacetime metric field built directly from
`realLorentzTensor.coMetric d` (`η' d`) and `realLorentzTensor.contrMetric d` (`η d`) on
`SpaceTime d` with global regular domain `Set.univ`. -/
noncomputable def minkowski (d : ℕ := 3) : CoordinateMetric d :=
  const (η' d) (η d)
    (by
      apply (Tensor.basis _).repr.injective
      ext b
      simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
        realLorentzTensor.coMetric_repr_apply_eq_minkowskiMatrix]
      rw [← Matrix.transpose_apply minkowskiMatrix (b 1) (b 0), minkowskiMatrix.eq_transpose]
      rfl)
    (by
      apply (Tensor.basis _).repr.injective
      ext b
      rw [contr_g_ginv_basis_repr, realLorentzTensor.unitTensor_repr_apply]
      simp only [realLorentzTensor.coMetric_repr_apply_eq_minkowskiMatrix,
        realLorentzTensor.contrMetric_repr_apply_eq_minkowskiMatrix]
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (minkowskiMatrix.sq (d := d)) (b 0)) (b 1))

/-- The inverse Minkowski metric has the same components at every chart point, `minkowski` being a
constant field. -/
lemma minkowski_ginvComp_eq {d : ℕ} (x y : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (minkowski d).ginvComp y μ ν = (minkowski d).ginvComp x μ ν :=
  rfl

/-- The Minkowski metric field is the same at every chart point, `minkowski` being a constant
field. -/
lemma minkowski_g_eq {d : ℕ} (x y : SpaceTime d) : (minkowski d).g y = (minkowski d).g x :=
  rfl

/-- The Minkowski metric is regular on the whole spacetime: its chart domain is everything. -/
@[simp] lemma minkowski_domain {d : ℕ} : (minkowski d).domain = Set.univ :=
  rfl

/-!

### A.3. Inverse metric symmetry, differentiability, and contractions

On the regular domain of a coordinate metric, the inverse metric matrix equals the matrix inverse
of the covariant metric, the inverse metric tensor is symmetric, its components inherit
differentiability at interior points, and the Kronecker-delta contraction identities hold.

-/

/-- Componentwise metric-inverse contraction on the regular domain:
`∑ ρ, g_{μρ} g^{ρν} = δ_μ^ν`. -/
lemma sum_g_mul_ginv {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d} (hx : x ∈ C.domain)
    (μ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x μ ρ * C.ginvComp x ρ ν) = if μ = ν then 1 else 0 := by
  have h := congrArg (fun t : (realLorentzTensor d).Tensor
      ![(realLorentzTensor d).τ Color.up, Color.up] =>
    (Tensor.basis _).repr t ![μ, ν]) (C.inv_left x hx)
  rw [contr_g_ginv_basis_repr, realLorentzTensor.unitTensor_repr_apply] at h
  simpa [gComp, ginvComp] using h

/-- Componentwise inverse-metric contraction on the regular domain:
`∑ ρ, g^{μρ} g_{ρν} = δ^μ_ν`. -/
lemma sum_ginv_mul_g {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d} (hx : x ∈ C.domain)
    (μ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, C.ginvComp x μ ρ * C.gComp x ρ ν) = if μ = ν then 1 else 0 := by
  have h := congrArg (fun t : (realLorentzTensor d).Tensor
      ![(realLorentzTensor d).τ Color.down, Color.down] =>
    (Tensor.basis _).repr t ![μ, ν]) (C.inv_right x hx)
  rw [contr_ginv_g_basis_repr, realLorentzTensor.unitTensor_repr_apply] at h
  simpa [gComp, ginvComp] using h

/-- The inverse-metric contraction of the metric components is the spacetime dimension:
`∑ μ ν, g^{μν} g_{μν} = 1 + d`, the trace of the metric. -/
lemma sum_ginvComp_mul_gComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) :
    (∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.ginvComp x μ ν * C.gComp x μ ν) = (d : ℝ) + 1 := by
  have hdelta : ∀ μ : Fin 1 ⊕ Fin d,
      (∑ ν : Fin 1 ⊕ Fin d, C.ginvComp x μ ν * C.gComp x μ ν) = 1 := by
    intro μ
    have hcongr : (∑ ν : Fin 1 ⊕ Fin d, C.ginvComp x μ ν * C.gComp x μ ν) =
        ∑ ν : Fin 1 ⊕ Fin d, C.ginvComp x μ ν * C.gComp x ν μ := by
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [C.gComp_symm x μ ν]
    rw [hcongr]
    simpa using C.sum_ginv_mul_g hx μ μ
  calc (∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.ginvComp x μ ν * C.gComp x μ ν)
      = ∑ _μ : Fin 1 ⊕ Fin d, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun μ _ => hdelta μ
    _ = (d : ℝ) + 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        ring

/-- Matrix product `gMatrix * ginvMatrix = 1` on the regular domain. -/
lemma gMatrix_mul_ginvMatrix {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) : C.gMatrix x * C.ginvMatrix x = 1 := by
  ext μ ν
  simpa [gMatrix, ginvMatrix, Matrix.mul_apply, Matrix.one_apply] using C.sum_g_mul_ginv hx μ ν

/-- The inverse metric matrix is symmetric on the regular domain. -/
lemma transpose_ginvMatrix {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) : Matrix.transpose (C.ginvMatrix x) = C.ginvMatrix x := by
  have ht : Matrix.transpose (C.gMatrix x) = C.gMatrix x := by
    ext a b
    exact C.gComp_symm x b a
  have htrans : Matrix.transpose (C.ginvMatrix x) * C.gMatrix x = 1 := by
    have h := congrArg Matrix.transpose (C.gMatrix_mul_ginvMatrix hx)
    rwa [Matrix.transpose_mul, Matrix.transpose_one, ht] at h
  calc Matrix.transpose (C.ginvMatrix x)
      = Matrix.transpose (C.ginvMatrix x) * (C.gMatrix x * C.ginvMatrix x) := by
        rw [C.gMatrix_mul_ginvMatrix hx, Matrix.mul_one]
    _ = (Matrix.transpose (C.ginvMatrix x) * C.gMatrix x) * C.ginvMatrix x := by
        rw [Matrix.mul_assoc]
    _ = C.ginvMatrix x := by rw [htrans, Matrix.one_mul]

/-- Multiplying the inverse metric matrix by the metric matrix gives the identity on the regular
domain. -/
lemma ginvMatrix_mul_gMatrix {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) : C.ginvMatrix x * C.gMatrix x = 1 := by
  ext μ ν
  simpa [ginvMatrix, gMatrix, Matrix.mul_apply, Matrix.one_apply] using C.sum_ginv_mul_g hx μ ν

/-- Lowering the index of `v` with the metric and raising it again with the inverse metric,
written as a product of matrices and vectors: `∑ l, g^{ρl} (∑ a, g_{la} v^a)`. -/
lemma sum_ginvComp_mul_gComp_eq_mulVec {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (v : Fin 1 ⊕ Fin d → ℝ) (ρ : Fin 1 ⊕ Fin d) :
    (∑ l, C.ginvComp x ρ l * (∑ a, C.gComp x l a * v a)) =
      Matrix.mulVec (C.ginvMatrix x) (Matrix.mulVec (C.gMatrix x) v) ρ := by
  simp [Matrix.mulVec, dotProduct, ginvMatrix, gMatrix]

/-- Lowering the components of `v` with the metric and raising them again with the inverse metric
returns `v`: `∑ l, g^{ρl} (∑ a, g_{la} v^a) = v^ρ`. This is the component form of
`g^{ρl} g_{la} = δ^ρ_a`. -/
lemma contract_ginvComp_gComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (ρ : Fin 1 ⊕ Fin d) (v : Fin 1 ⊕ Fin d → ℝ) :
    (∑ l, C.ginvComp x ρ l * (∑ a, C.gComp x l a * v a)) = v ρ := by
  rw [C.sum_ginvComp_mul_gComp_eq_mulVec x v ρ, Matrix.mulVec_mulVec,
    C.ginvMatrix_mul_gMatrix hx, Matrix.one_mulVec]

/-- Raising the components of a covector and lowering them again recovers the covector. -/
lemma contract_gComp_ginvComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (ρ : Fin 1 ⊕ Fin d) (v : Fin 1 ⊕ Fin d → ℝ) :
    (∑ l, C.gComp x ρ l * (∑ a, C.ginvComp x l a * v a)) = v ρ := by
  have h := congrFun (Matrix.mulVec_mulVec v (C.gMatrix x) (C.ginvMatrix x)) ρ
  rwa [C.gMatrix_mul_ginvMatrix hx, Matrix.one_mulVec] at h

/-- On the regular domain, the inverse metric matrix equals the matrix inverse of `gMatrix`. -/
lemma ginvMatrix_eq_inv {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d} (hx : x ∈ C.domain) :
    C.ginvMatrix x = (C.gMatrix x)⁻¹ :=
  (Matrix.inv_eq_right_inv (C.gMatrix_mul_ginvMatrix hx)).symm

/-- On the regular domain of a symmetric coordinate metric, the inverse metric components are
symmetric: `g^{μν} = g^{νμ}`. -/
lemma ginvComp_symm {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d} (hx : x ∈ C.domain)
    (μ ν : Fin 1 ⊕ Fin d) : C.ginvComp x μ ν = C.ginvComp x ν μ :=
  congrFun (congrFun (C.transpose_ginvMatrix hx) ν) μ

/-- Symmetry of the inverse metric tensor on the regular domain: `g^{μν} = g^{νμ}`. -/
lemma ginv_symm {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d} (hx : x ∈ C.domain) :
    {C.ginv x | μ ν = C.ginv x | ν μ}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply]
  rw [C.ginv_basis_repr_apply, C.ginv_basis_repr_apply]
  exact C.ginvComp_symm hx (b 0) (b 1)

/-- For a coordinate metric whose components are differentiable at an interior point of its regular
domain, the inverse metric components are also differentiable at that point. -/
lemma ginvComp_differentiableAt {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x)
    (a b : Fin 1 ⊕ Fin d) :
    DifferentiableAt ℝ (fun y => C.ginvComp y a b) x := by
  have hdet_ne : (C.gMatrix x).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse (C.gMatrix_mul_ginvMatrix (mem_of_mem_nhds hdom))).ne_zero
  have heq : (fun y => C.ginvComp y a b) =ᶠ[nhds x] fun y => (C.gMatrix y)⁻¹ a b :=
    Filter.Eventually.mono hdom fun y hy => congrFun (congrFun (C.ginvMatrix_eq_inv hy) a) b
  exact DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.matrix_inv hgD hdet_ne a b) heq

open SpaceTime in
/-- Derivative of the inverse metric components, the companion of metric compatibility:
differentiating the left-inverse contraction `∑ ρ, g^{kρ} g_{ρl} = δ^k_l` and raising the free
index gives `∂_μ g^{kl} = -∑ ρ n, g^{kρ} g^{nl} ∂_μ g_{ρn}`. -/
lemma deriv_ginvComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x)
    (μ k l : Fin 1 ⊕ Fin d) :
    ∂_ μ (fun y => C.ginvComp y k l) x =
      -∑ ρ, ∑ n, C.ginvComp x k ρ * C.ginvComp x n l *
        ∂_ μ (fun y => C.gComp y ρ n) x := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hgid : ∀ a b, DifferentiableAt ℝ (fun y => C.ginvComp y a b) x :=
    fun a b => C.ginvComp_differentiableAt hdom hgD a b
  have key : ∀ m : Fin 1 ⊕ Fin d,
      (∑ ρ, ∂_ μ (fun y => C.ginvComp y k ρ) x * C.gComp x ρ m)
        = -∑ ρ, C.ginvComp x k ρ * ∂_ μ (fun y => C.gComp y ρ m) x := by
    intro m
    have h0 : ∂_ μ (fun y => ∑ ρ, C.ginvComp y k ρ * C.gComp y ρ m) x = 0 := by
      have hc : ∂_ μ (fun _ : SpaceTime d => (if k = m then (1 : ℝ) else 0)) x = 0 :=
        SpaceTime.deriv_const_at μ ((if k = m then (1 : ℝ) else 0)) x
      have hev : (fun y => ∑ ρ, C.ginvComp y k ρ * C.gComp y ρ m)
          =ᶠ[nhds x] fun _ : SpaceTime d => (if k = m then (1 : ℝ) else 0) :=
        Filter.Eventually.mono hdom fun y hy => C.sum_ginv_mul_g hy k m
      exact (SpaceTime.deriv_congr_nhds μ hev).trans hc
    have hs : ∂_ μ (fun y => ∑ ρ, C.ginvComp y k ρ * C.gComp y ρ m) x =
        ∑ ρ, (∂_ μ (fun y => C.ginvComp y k ρ) x * C.gComp x ρ m
          + C.ginvComp x k ρ * ∂_ μ (fun y => C.gComp y ρ m) x) := by
      rw [SpaceTime.deriv_sum_at μ (fun ρ y => C.ginvComp y k ρ * C.gComp y ρ m)
        fun ρ => (hgid k ρ).mul (hgD ρ m)]
      exact Finset.sum_congr rfl fun ρ _ => SpaceTime.deriv_mul_at μ (hgid k ρ) (hgD ρ m)
    rw [hs, Finset.sum_add_distrib] at h0
    linarith
  have hcollapse : (∑ ρ, ∂_ μ (fun y => C.ginvComp y k ρ) x *
      (∑ m, C.gComp x ρ m * C.ginvComp x m l)) = ∂_ μ (fun y => C.ginvComp y k l) x := by
    have hstep : (∑ ρ, ∂_ μ (fun y => C.ginvComp y k ρ) x *
        (∑ m, C.gComp x ρ m * C.ginvComp x m l))
        = ∑ ρ, ∂_ μ (fun y => C.ginvComp y k ρ) x * (if ρ = l then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun ρ _ => by rw [C.sum_g_mul_ginv hx ρ l]
    rw [hstep]
    simp
  rw [← hcollapse]
  have hswap : (∑ ρ, ∂_ μ (fun y => C.ginvComp y k ρ) x *
        (∑ m, C.gComp x ρ m * C.ginvComp x m l))
      = ∑ m, (∑ ρ, ∂_ μ (fun y => C.ginvComp y k ρ) x * C.gComp x ρ m) *
          C.ginvComp x m l := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [hswap]
  have step : ∀ m : Fin 1 ⊕ Fin d,
      (∑ ρ, ∂_ μ (fun y => C.ginvComp y k ρ) x * C.gComp x ρ m) * C.ginvComp x m l
        = -∑ ρ, C.ginvComp x k ρ * ∂_ μ (fun y => C.gComp y ρ m) x * C.ginvComp x m l := by
    intro m
    rw [key m, neg_mul, Finset.sum_mul]
  simp only [step]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-!

### A.4. Metrics from component functions

Physical metrics are usually given by their components in a coordinate chart. The constructors below
turn component functions into the tensor fields of a `CoordinateMetric`, so a solution such as the
static spherically symmetric metric is specified by `g_{μν}(x)` and `g^{μν}(x)` alone, and its
chart, symmetry and inverse data follow from the component identities.

-/

/-- The covariant `(0, 2)` tensor with the standard-basis components `f`. -/
noncomputable def covTensorOfComp {d : ℕ} (f : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) :
    ℝT[d, .down, .down] :=
  ∑ b : ComponentIdx (S := realLorentzTensor d) ![Color.down, Color.down],
    f (b 0) (b 1) • Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down] b

/-- The standard-basis components of `covTensorOfComp f` are `f`. -/
@[simp]
lemma covTensorOfComp_basis_repr {d : ℕ} (f : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (b : ComponentIdx (S := realLorentzTensor d) ![Color.down, Color.down]) :
    (Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down]).repr
        (covTensorOfComp f) b = f (b 0) (b 1) := by
  rw [covTensorOfComp,
    (Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down]).repr_sum_self]

/-- The contravariant `(2, 0)` tensor with the standard-basis components `f`. -/
noncomputable def contraTensorOfComp {d : ℕ} (f : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) :
    ℝT[d, .up, .up] :=
  ∑ b : ComponentIdx (S := realLorentzTensor d) ![Color.up, Color.up],
    f (b 0) (b 1) • Tensor.basis (S := realLorentzTensor d) ![Color.up, Color.up] b

/-- The standard-basis components of `contraTensorOfComp f` are `f`. -/
@[simp]
lemma contraTensorOfComp_basis_repr {d : ℕ} (f : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (b : ComponentIdx (S := realLorentzTensor d) ![Color.up, Color.up]) :
    (Tensor.basis (S := realLorentzTensor d) ![Color.up, Color.up]).repr
        (contraTensorOfComp f) b = f (b 0) (b 1) := by
  rw [contraTensorOfComp,
    (Tensor.basis (S := realLorentzTensor d) ![Color.up, Color.up]).repr_sum_self]

/-- Component-symmetric data give a symmetric covariant tensor: `f_{μν} = f_{νμ}` implies
`{covTensorOfComp f | μ ν = covTensorOfComp f | ν μ}ᵀ`. -/
lemma covTensorOfComp_symm {d : ℕ} (f : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hf : ∀ μ ν, f μ ν = f ν μ) :
    {covTensorOfComp f | μ ν = covTensorOfComp f | ν μ}ᵀ := by
  apply (Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down]).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    covTensorOfComp_basis_repr]
  exact hf (b 0) (b 1)

/-- A coordinate metric on a chart `domain` from its component functions: symmetry of the covariant
components and the Kronecker-delta contraction `∑ ρ, g_{μρ} g^{ρν} = δ_μ^ν` on `domain`, which
also gives the right-inverse contraction and hence invertibility of the metric there. -/
noncomputable def ofComponents {d : ℕ}
    (g ginv : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (domain : Set (SpaceTime d))
    (hg : ∀ x μ ν, g x μ ν = g x ν μ)
    (hinv : ∀ x ∈ domain, ∀ μ ν, ∑ ρ : Fin 1 ⊕ Fin d, g x μ ρ * ginv x ρ ν =
      if μ = ν then 1 else 0) :
    CoordinateMetric d :=
  ofInvLeft (fun x => covTensorOfComp (g x)) (fun x => contraTensorOfComp (ginv x)) domain
    (fun x => covTensorOfComp_symm (g x) (hg x))
    (fun x hx => by
      apply (Tensor.basis _).repr.injective
      ext b
      rw [contr_g_ginv_basis_repr]
      simp only [covTensorOfComp_basis_repr, contraTensorOfComp_basis_repr,
        realLorentzTensor.unitTensor_repr_apply]
      exact hinv x hx (b 0) (b 1))

/-- The metric field of `ofComponents` has the prescribed covariant components. -/
@[simp]
lemma ofComponents_g {d : ℕ} {g ginv : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ}
    {domain : Set (SpaceTime d)} {hg : ∀ x μ ν, g x μ ν = g x ν μ}
    {hinv : ∀ x ∈ domain, ∀ μ ν, ∑ ρ : Fin 1 ⊕ Fin d, g x μ ρ * ginv x ρ ν =
      if μ = ν then 1 else 0} (x : SpaceTime d) :
    (ofComponents g ginv domain hg hinv).g x = covTensorOfComp (g x) := rfl

/-- The inverse metric field of `ofComponents` has the prescribed contravariant components. -/
@[simp]
lemma ofComponents_ginv {d : ℕ} {g ginv : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ}
    {domain : Set (SpaceTime d)} {hg : ∀ x μ ν, g x μ ν = g x ν μ}
    {hinv : ∀ x ∈ domain, ∀ μ ν, ∑ ρ : Fin 1 ⊕ Fin d, g x μ ρ * ginv x ρ ν =
      if μ = ν then 1 else 0} (x : SpaceTime d) :
    (ofComponents g ginv domain hg hinv).ginv x = contraTensorOfComp (ginv x) := rfl

/-- The covariant components of `ofComponents` are the prescribed `g_{μν}`. -/
@[simp]
lemma ofComponents_gComp {d : ℕ} {g ginv : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ}
    {domain : Set (SpaceTime d)} {hg : ∀ x μ ν, g x μ ν = g x ν μ}
    {hinv : ∀ x ∈ domain, ∀ μ ν, ∑ ρ : Fin 1 ⊕ Fin d, g x μ ρ * ginv x ρ ν =
      if μ = ν then 1 else 0} (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (ofComponents g ginv domain hg hinv).gComp x μ ν = g x μ ν := by
  simp [gComp]

/-- The contravariant components of `ofComponents` are the prescribed `g^{μν}`. -/
@[simp]
lemma ofComponents_ginvComp {d : ℕ} {g ginv : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ}
    {domain : Set (SpaceTime d)} {hg : ∀ x μ ν, g x μ ν = g x ν μ}
    {hinv : ∀ x ∈ domain, ∀ μ ν, ∑ ρ : Fin 1 ⊕ Fin d, g x μ ρ * ginv x ρ ν =
      if μ = ν then 1 else 0} (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (ofComponents g ginv domain hg hinv).ginvComp x μ ν = ginv x μ ν := by
  simp [ginvComp]

section Matrix

variable {d : ℕ} (g : SpaceTime d → Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ)
  (s : Set (SpaceTime d)) (hs : ∀ x, (g x).IsSymm) (hi : ∀ x ∈ s, (g x).Nondegenerate)

/-- A symmetric matrix field determines a coordinate metric on any set of regular points.
The inverse components are computed by matrix inversion. -/
noncomputable def ofMatrix : CoordinateMetric d :=
  ofComponents g (fun x i j => (g x)⁻¹ i j) s (fun x i j => (hs x).apply j i) fun x hx i j => by
    have hu := isUnit_iff_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp (hi x hx))
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M => M i j) (Matrix.mul_nonsing_inv (g x) hu)

@[simp]
lemma gMatrix_ofMatrix (x : SpaceTime d) : (ofMatrix g s hs hi).gMatrix x = g x := by
  ext i j
  exact ofComponents_gComp x i j

end Matrix

/-!

## B. The metric on spacetime vectors

The metric lowers a vector index. On the regular domain the inverse metric raises it back.

-/

open Lorentz.Vector (basis basis_repr_apply ext_of_apply)

variable {d : ℕ} (C : CoordinateMetric d)

/-- The covariant metric acting on a pair of spacetime vectors. -/
noncomputable def metricForm (x : SpaceTime d) : SpaceTime d →L[ℝ] SpaceTime d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (basis.constr ℝ fun i =>
    LinearMap.toContinuousLinearMap (basis.constr ℝ (C.gComp x i)))

/-- The coordinate vectors recover the covariant metric components. -/
@[simp]
lemma metricForm_basis (x : SpaceTime d) (i j : Fin 1 ⊕ Fin d) :
    C.metricForm x (basis i) (basis j) = C.gComp x i j := by
  simp [metricForm]

/-- The metric pairing is symmetric on arbitrary spacetime vectors. -/
lemma metricForm_symm (x u v : SpaceTime d) : C.metricForm x u v = C.metricForm x v u := by
  have h : C.metricForm x = (C.metricForm x).flip := by
    refine ContinuousLinearMap.coe_injective (basis.ext fun i => ?_)
    refine ContinuousLinearMap.coe_injective (basis.ext fun j => ?_)
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply, metricForm_basis,
      C.gComp_symm x i j]
  exact congrArg (fun B : SpaceTime d →L[ℝ] SpaceTime d →L[ℝ] ℝ => B u v) h

/-- Pairing a vector with the `j`-th coordinate vector gives its lowered component `vⱼ`. -/
lemma metricForm_apply_basis (x v : SpaceTime d) (j : Fin 1 ⊕ Fin d) :
    C.metricForm x v (basis j) = ∑ i, v i * C.gComp x i j := by
  simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    basis_repr_apply, metricForm_basis] using
    congrArg (fun w : SpaceTime d => C.metricForm x w (basis j)) (basis.sum_repr v).symm

/-- The metric pairing is the bilinear form of its component matrix in the coordinate basis. -/
lemma metricForm_eq_toBilin' (x u v : SpaceTime d) :
    C.metricForm x u v =
      (C.gMatrix x).toBilin' (Lorentz.Vector.equivPi d u) (Lorentz.Vector.equivPi d v) := by
  refine (congrArg (fun w : SpaceTime d => C.metricForm x w v) (basis.sum_repr u).symm).trans ?_
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, basis_repr_apply,
    Matrix.toBilin'_apply', Matrix.mulVec, dotProduct, Lorentz.Vector.equivPi_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (u i * ·) ?_
  rw [C.metricForm_symm, C.metricForm_apply_basis]
  exact Finset.sum_congr rfl fun j _ => by rw [C.gComp_symm x j i, mul_comm]; rfl

variable {x : SpaceTime d}

/-- Raising the lowered components of a vector recovers its original components. -/
lemma sum_ginvComp_mul_metricForm (hx : x ∈ C.domain) (v : SpaceTime d) (i : Fin 1 ⊕ Fin d) :
    ∑ j, C.ginvComp x i j * C.metricForm x v (basis j) = v i := by
  refine Eq.trans ?_ (C.contract_ginvComp_gComp hx i v)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [metricForm_apply_basis]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [C.gComp_symm x j a, mul_comm]

/-- On the regular domain the metric identifies vectors with covectors. -/
lemma metricForm_isInvertible (hx : x ∈ C.domain) : (C.metricForm x).IsInvertible := by
  refine (ContinuousLinearMap.isInvertible_iff_nondegenerate _).mpr fun v hv ↦ ?_
  refine ext_of_apply fun i ↦ ?_
  rw [← C.sum_ginvComp_mul_metricForm hx v i]
  simp [hv]

/-- Pointwise differentiability of the metric is equivalent to that of its components. -/
lemma differentiableAt_metricForm_iff :
    DifferentiableAt ℝ C.metricForm x ↔ ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x := by
  let e (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
      ((Fin 1 ⊕ Fin d) → F) ≃L[ℝ] (SpaceTime d →L[ℝ] F) :=
    ((basis.constr ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  exact ((e (SpaceTime d →L[ℝ] ℝ)).comp_differentiableAt_iff
    (f := fun y i => e ℝ (C.gComp y i))).trans (differentiableAt_pi.trans
      (forall_congr' fun i => (e ℝ).comp_differentiableAt_iff.trans differentiableAt_pi))

/-- The metric has regularity `Cⁿ` at a point exactly when each component does. -/
lemma contDiffAt_metricForm_iff {n : WithTop ℕ∞} :
    ContDiffAt ℝ n C.metricForm x ↔ ∀ i j, ContDiffAt ℝ n (fun y => C.gComp y i j) x := by
  let e (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
      ((Fin 1 ⊕ Fin d) → F) ≃L[ℝ] (SpaceTime d →L[ℝ] F) :=
    ((basis.constr ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  exact ((e (SpaceTime d →L[ℝ] ℝ)).comp_contDiffAt_iff
    (f := fun y i => e ℝ (C.gComp y i))).trans (contDiffAt_pi.trans
      (forall_congr' fun i => (e ℝ).comp_contDiffAt_iff.trans contDiffAt_pi))

/-- For fixed vectors, differentiating their pairing differentiates only the metric. -/
lemma fderiv_metricForm_apply (hg : DifferentiableAt ℝ C.metricForm x) (u v w : SpaceTime d) :
    fderiv ℝ C.metricForm x u v w = fderiv ℝ (fun y => C.metricForm y v w) x u := by
  rw [fderiv_clm_apply (hg.clm_apply (differentiableAt_const v)) (differentiableAt_const w),
    fderiv_clm_apply hg (differentiableAt_const v)]
  simp

/-- Raising the first slot and taking the trace contracts a bilinear form with the inverse
metric. The form need not be symmetric. -/
lemma trace_inverse_comp (hx : x ∈ C.domain) (B : SpaceTime d →L[ℝ] SpaceTime d →L[ℝ] ℝ) :
    LinearMap.trace ℝ (SpaceTime d) ((C.metricForm x).inverse.comp B).toLinearMap =
      ∑ i, ∑ j, C.ginvComp x i j * B (basis i) (basis j) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ basis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, basis_repr_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  rw [← C.sum_ginvComp_mul_metricForm hx, (C.metricForm_isInvertible hx).self_apply_inverse]

/-!

## C. From a bilinear form to a coordinate metric

An intrinsic metric in a chart gives one bilinear form at each point of the chart target.
Its inverse components are determined there. Values outside the target need not even
be symmetric, so the construction extends both tensors by zero.

-/

open Lorentz.Vector (coordCLM coordCLM_apply basis_apply)

/-- The inverse components are the coordinates of the raised coordinate covectors. -/
lemma ginvComp_eq_inverse (hx : x ∈ C.domain) (i j : Fin 1 ⊕ Fin d) :
    C.ginvComp x i j = ((C.metricForm x).inverse (coordCLM j)) i := by
  rw [← C.sum_ginvComp_mul_metricForm hx, (C.metricForm_isInvertible hx).self_apply_inverse]
  simp [coordCLM_apply, basis_apply]

/-- It suffices to compare the covariant components to identify the metric on all vectors. -/
lemma metricForm_eq_iff (G : SpaceTime d →L[ℝ] SpaceTime d →L[ℝ] ℝ) :
    C.metricForm x = G ↔ ∀ i j, C.gComp x i j = G (basis i) (basis j) := by
  constructor
  · intro h i j
    rw [← h, metricForm_basis]
  · intro h
    refine ContinuousLinearMap.coe_injective (basis.ext fun i => ?_)
    refine ContinuousLinearMap.coe_injective (basis.ext fun j => ?_)
    simp only [ContinuousLinearMap.coe_coe, metricForm_basis, h]

/-- On the regular domain the bilinear pairing determines both original tensors. -/
lemma metricForm_eq_iff_tensors {D : CoordinateMetric d} (hx : x ∈ C.domain) (hy : x ∈ D.domain) :
    C.metricForm x = D.metricForm x ↔ C.g x = D.g x ∧ C.ginv x = D.ginv x := by
  constructor
  · intro h
    constructor
    · apply (Tensor.basis _).repr.injective
      ext b
      rw [g_basis_repr_apply, g_basis_repr_apply, ← metricForm_basis, ← metricForm_basis, h]
    · apply (Tensor.basis _).repr.injective
      ext b
      rw [ginv_basis_repr_apply, ginv_basis_repr_apply, C.ginvComp_eq_inverse hx,
        D.ginvComp_eq_inverse hy, h]
  · rintro ⟨hg, _⟩
    refine (C.metricForm_eq_iff _).mpr fun i j ↦ ?_
    rw [metricForm_basis, gComp, gComp, hg]

variable (G : SpaceTime d → SpaceTime d →L[ℝ] SpaceTime d →L[ℝ] ℝ)
  (s : Set (SpaceTime d)) (hs : ∀ z ∈ s, ∀ v w, G z v w = G z w v)
  (hi : ∀ z ∈ s, (G z).IsInvertible)

/-- Read a metric in the standard frame on any set where the form is symmetric and
nondegenerate. In particular no extension of the metric across a chart singularity is needed. -/
noncomputable def ofMetricForm : CoordinateMetric d := by
  classical
  refine ofComponents
    (fun z i j => if z ∈ s then G z (basis i) (basis j) else 0)
    (fun z i j => if z ∈ s then ((G z).inverse (coordCLM j)) i else 0) s ?_ ?_
  · intro z i j
    split
    · exact hs z (by assumption) _ _
    · rfl
  · intro z hz i j
    let v := (G z).inverse (coordCLM j)
    calc
      _ = G z (basis i) v := by
        simpa only [hz, ite_true, map_sum, map_smul, smul_eq_mul, basis_repr_apply, v, mul_comm]
          using congrArg (G z (basis i)) (basis.sum_repr v)
      _ = G z v (basis i) := hs z hz _ _
      _ = _ := by
        rw [(hi z hz).self_apply_inverse, coordCLM_apply, basis_apply]

@[simp]
lemma ofMetricForm_domain : (ofMetricForm G s hs hi).domain = s := rfl

/-- Reading the coordinate metric back on its domain recovers the original form. -/
lemma metricForm_ofMetricForm (hx : x ∈ s) :
    (ofMetricForm G s hs hi).metricForm x = G x := by
  apply (metricForm_eq_iff _ _).mpr
  intro i j
  simp only [ofMetricForm, ofComponents_gComp, hx, ite_true]

/-- Near an interior point all local metric calculations use the original form. -/
lemma metricForm_ofMetricForm_eventuallyEq (hx : s ∈ nhds x) :
    Filter.EventuallyEq (nhds x) (ofMetricForm G s hs hi).metricForm G :=
  Filter.eventually_of_mem hx fun _ hy => metricForm_ofMetricForm G s hs hi hy

end CoordinateMetric

end GeneralRelativity
