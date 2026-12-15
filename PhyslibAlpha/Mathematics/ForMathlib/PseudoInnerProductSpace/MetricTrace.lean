/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Metric traces and the induced scalar product on tensors

On a finite-dimensional pseudo-inner product space `V`, of any signature, the metric is Mathlib's
nondegenerate symmetric bilinear form `metricForm`, the reading of `pseudoInnerSL` as a
`LinearMap.BilinForm`.

## i. Overview

Indices are raised by one operator, the musical isomorphism `sharpL`: the form `h` raised in its
second slot is the endomorphism `v ↦ (h v)♯`, which is Mathlib's
`LinearMap.BilinForm.symmCompOfNondegenerate` against the metric
(`symmCompOfNondegenerate_toBilinForm`). Its trace is the metric trace `tr_g h = g^{ab} h_{ab}`,
and the metric trace of `h(·, k♯ ·)` is the scalar product induced on bilinear forms,
`⟨h, k⟩_g = h_{ab} k^{ab} = g^{ac} g^{bd} h_{ab} k_{cd}`, O'Neill's double metric contraction
`C₁₃ C₂₄ (h ⊗ k)` (pp. 82–83). In a basis `bᵢ` with metric dual basis `bⁱ` it is
`∑ᵢⱼ h(bᵢ, bⱼ) k(bⁱ, bʲ)` (`metricInner_eq_sum_basis`), and the same sum over `k` slots is the
scalar product `tensorInner` on covariant `k`-tensors, independent of the basis.

No positivity is used. In a definite metric `|h|²_g ≥ 0` for every bilinear form, symmetric or
not, and in a positive definite one with equality only at `0`; in mixed signature a symmetric form
of negative square exists, and these two facts are equivalent
(`exists_symm_metricNormSq_neg_iff`).

* `PseudoInnerProductSpace.metricForm`: the metric as a `LinearMap.BilinForm`.
* `PseudoInnerProductSpace.metricTrace`: the metric trace `tr_g h`.
* `PseudoInnerProductSpace.metricInner`, `metricNormSq`: the induced scalar product
  `⟨h, k⟩_g = h_{ab} k^{ab}` and the square `|h|²_g`; `metricInnerₗ` is the scalar product as a
  symmetric nondegenerate `LinearMap.BilinForm`.
* `PseudoInnerProductSpace.tensorInner`: the induced scalar product `A_{a₁…a_k} B^{a₁…a_k}` of
  covariant `k`-tensors; `tensorInnerₗ` is it as a symmetric `LinearMap.BilinForm`.

**Implementation notes**

Both the metric trace and the scalar product raise indices with the one musical isomorphism
`sharpL`: the scalar product is the metric trace of `h(·, k♯ ·)`, which contracts the second slots
and then the first, so no transpose is needed: positivity holds for every bilinear form, and
symmetry `⟨h, k⟩ = ⟨k, h⟩` for every pair. Every hypothesis of the positivity statements is
forced: `exists_symm_metricNormSq_neg_iff` shows that a definite metric is exactly what makes
`|h|²_g ≥ 0`. The trace `tr (h♯ ∘ k♯)` of the raised forms, without the transpose, is
`h_{ab} k^{ba}`, which agrees with `⟨h, k⟩_g` when `h` or `k` is symmetric
(`LinearMap.BilinForm.IsSymm`). Mathlib's `LinearMap.BilinForm.symmCompOfNondegenerate` raises
in the same way (`symmCompOfNondegenerate_toBilinForm`).

## ii. Key results

* `PseudoInnerProductSpace.metricTrace_eq_trace_sharpL`: the metric trace is the trace of the
  raised form.
* `PseudoInnerProductSpace.symmCompOfNondegenerate_metricForm_apply`,
  `metricTrace_eq_trace_symmCompOfNondegenerate`, `metricInner_eq_trace_symmCompOfNondegenerate`:
  the musical isomorphism is Mathlib's `symmCompOfNondegenerate`, the metric trace its trace, and
  the scalar product the trace of `h` raised composed with the transpose of `k` raised.
* `PseudoInnerProductSpace.trace_eq_sum_inner`, `metricTrace_eq_sum`: a trace is the pairing of a
  basis with its metric dual basis.
* `PseudoInnerProductSpace.metricTrace_pseudoInnerSL`, `metricTrace_smulRight`: `tr_g g = n` and
  `tr_g (α ⊗ β) = α(β♯)`.
* `PseudoInnerProductSpace.metricInner_eq_sum_basis₂`, `metricInner_eq_sum_basis`,
  `metricInner_eq_sum_of_inner_eq_zero`: the scalar product in any bases, one per slot, in one
  basis, and in an orthogonal one; `sharpL_coord_eq_dualBasis`: the metric dual basis is the
  raised coordinate functionals.
* `PseudoInnerProductSpace.isSymm_metricInnerₗ`, `nondegenerate_metricInnerₗ`: the scalar
  product is a symmetric nondegenerate bilinear form, in every signature.
* `PseudoInnerProductSpace.metricInner_comm`, `metricInner_transpose`, `metricInner_add_left`,
  `metricInner_smul_right`, …: the scalar product is symmetric and bilinear, and transposing both
  forms does not change it.
* `PseudoInnerProductSpace.metricInner_eq_trace_sharpL`,
  `metricInner_eq_trace_sharpL_of_symm_left`, `metricInner_eq_trace_sharpL_of_transpose`: the
  scalar product as the trace `tr (h♯ ∘ k♯)` of the raised forms, when one of them is symmetric,
  and in general against the transpose.
* `PseudoInnerProductSpace.metricInner_pseudoInnerSL_comp_of_symm_left`,
  `metricInner_pseudoInnerSL_comp_of_isSelfAdjoint`: `⟨h, ⟪L ·, ·⟫⟩_g = tr_g h(L ·, ·)` when `h` is
  symmetric or `L` self-adjoint.
* `PseudoInnerProductSpace.metricInner_smulRight_left`, `metricInner_pseudoInnerSL`:
  `⟨α ⊗ β, k⟩_g = k(α♯, β♯)` and `⟨h, g⟩_g = tr_g h`.
* `PseudoInnerProductSpace.metricInner_eq_zero_of_symm_of_antisymm`: a symmetric form is
  orthogonal to an antisymmetric one.
* `PseudoInnerProductSpace.metricNormSq_nonneg`, `metricNormSq_eq_zero_iff`, `metricNormSq_pos`:
  in a positive definite metric the scalar product is positive definite on all bilinear forms.
* `PseudoInnerProductSpace.exists_symm_metricNormSq_neg_iff`: a symmetric form of negative square
  exists exactly in mixed signature.
* `PseudoInnerProductSpace.metricNormSq_add`: `|S + T|² = |S|² + 2 ⟨S, T⟩_g + |T|²`.
* `PseudoInnerProductSpace.tensorInner_eq_sum_basis`, `tensorInner_comm`, `tensorInner_add_left`,
  `tensorInner_one_eq_dualPseudoInnerSL`, `tensorInner_two_eq_metricInner`,
  `tensorInner_self_nonneg`: the tensor scalar product is independent of the basis, symmetric,
  the inverse metric on covectors, `metricInner` on two-tensors, and nonnegative in a positive
  definite metric.

## iii. Table of contents

- A. Metric traces and the induced scalar product on tensors
- B. The metric as a bilinear form
- C. The induced scalar product on bilinear forms
- D. Orthogonal bases and positivity
- E. The induced scalar product on covariant tensors

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 2, pp. 82–83 (metric contraction).
-/

/-!
## A. Metric traces and the induced scalar product on tensors
-/

public section

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

/-- A trace is the pairing of a basis with its metric dual basis, in every signature: the
dual vectors `(b.coord i)♯` satisfy `⟪(b.coord i)♯, w⟫ = b.coord i w`. -/
lemma trace_eq_sum_inner {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (f : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V f =
      ∑ i, pseudoInner ℝ (sharpL V (LinearMap.toContinuousLinearMap (b.coord i))) (f (b i)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b f, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pseudoInner_sharpL_left, Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- Evaluation of the pairing read as a real bilinear map. Over `ℝ` the conjugation in the type
of `pseudoInnerSL` is trivial, but its coercion differs syntactically. -/
@[simp]
lemma real_pseudoInnerSL_apply (v w : V) : (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) v w =
    pseudoInner ℝ v w :=
  pseudoInnerSL_apply v w


@[expose] public section

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- The metric as a bilinear form, for Mathlib's `LinearMap.BilinForm` API. -/
noncomputable abbrev metricForm : LinearMap.BilinForm ℝ V :=
  (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm

/-- The metric trace `tr_g h = g^{ab} h_{ab}` of a bilinear form: the trace after raising the
second slot. Positivity is not used. -/
noncomputable def metricTrace (h : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  LinearMap.trace ℝ V ((sharpL V).comp h).toLinearMap

/-- The scalar product induced by the metric on bilinear forms, `⟨h, k⟩_g = h_{ab} k^{ab}`:
the metric trace of `h(·, k♯ ·)`, where `k♯ = ♯ ∘ k` is `k` raised in its second slot. It is
O'Neill's double metric contraction of `h ⊗ k`. -/
noncomputable def metricInner (h k : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  metricTrace ((ContinuousLinearMap.precomp ℝ ((sharpL V).comp k)).comp h)

/-- The metric square `|h|²_g = ⟨h, h⟩_g` of a bilinear form, of any sign in indefinite
signature. -/
noncomputable def metricNormSq (h : V →L[ℝ] V →L[ℝ] ℝ) : ℝ := metricInner h h

/-- The scalar product induced on covariant `k`-tensors, `A_{a₁…a_k} B^{a₁…a_k}`: the sum of
`A` on a basis against `B` on its metric dual basis (`LinearMap.BilinForm.dualBasis`), independent
of the basis (`tensorInner_eq_sum_basis`). It extends O'Neill's metric contraction of
`(0, 2)`-tensors to every covariant degree. -/
noncomputable def tensorInner {k : ℕ} (A B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    ℝ :=
  ∑ i : Fin k → Fin (Module.finrank ℝ V),
    A (fun j ↦ Module.finBasis ℝ V (i j)) *
      B (fun j ↦ metricForm.dualBasis toBilinForm_nondegenerate (Module.finBasis ℝ V) (i j))

end

/-!
## B. The metric as a bilinear form
-/

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- The metric form is the pseudo-inner product; `simp` reaches it through
`ContinuousLinearMap.toBilinForm_apply`, so this is not a `simp` lemma. -/
lemma metricForm_apply (v w : V) : metricForm v w = pseudoInner ℝ v w :=
  pseudoInnerSL_apply v w


/-- Raising the second slot against the metric is Mathlib's `symmCompOfNondegenerate`:
`B.symmCompOfNondegenerate g v = (B v)♯`. -/
lemma symmCompOfNondegenerate_metricForm_apply (B : LinearMap.BilinForm ℝ V) (v : V) :
    B.symmCompOfNondegenerate metricForm toBilinForm_nondegenerate v =
      sharpL V (LinearMap.toContinuousLinearMap (B v)) := by
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have h := B.symmCompOfNondegenerate_left_apply (B₂ := metricForm) toBilinForm_nondegenerate w v
  rw [metricForm_apply] at h
  rw [pseudoInner_sub_left, h, pseudoInner_sharpL_left, LinearMap.coe_toContinuousLinearMap',
    sub_self]

/-- `symmCompOfNondegenerate` of a continuous bilinear form is its raised second slot. -/
lemma symmCompOfNondegenerate_toBilinForm (h : V →L[ℝ] V →L[ℝ] ℝ) :
    h.toBilinForm.symmCompOfNondegenerate metricForm toBilinForm_nondegenerate =
      ((sharpL V).comp h).toLinearMap := by
  ext v
  rw [symmCompOfNondegenerate_metricForm_apply]
  rfl

/-- The metric trace is the trace of the form raised in its second slot, `v ↦ (h v)♯`. -/
lemma metricTrace_eq_trace_sharpL (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace h = LinearMap.trace ℝ V ((sharpL V).comp h).toLinearMap :=
  rfl

/-- The metric trace is the trace of Mathlib's `symmCompOfNondegenerate`. -/
lemma metricTrace_eq_trace_symmCompOfNondegenerate (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace h = LinearMap.trace ℝ V
      (h.toBilinForm.symmCompOfNondegenerate metricForm toBilinForm_nondegenerate) := by
  rw [metricTrace_eq_trace_sharpL, symmCompOfNondegenerate_toBilinForm]

/-- The scalar product is the trace of `h` raised by Mathlib's `symmCompOfNondegenerate`, composed
with the transpose of `k` raised: `h_{ab} k^{ab} = tr (h♯ ∘ (kᵀ)♯)`. -/
lemma metricInner_eq_trace_symmCompOfNondegenerate (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h k = LinearMap.trace ℝ V
      ((h.toBilinForm.symmCompOfNondegenerate metricForm toBilinForm_nondegenerate).comp
        (k.toBilinForm.flip.symmCompOfNondegenerate metricForm toBilinForm_nondegenerate)) := by
  rw [LinearMap.trace_comp_comm', metricInner, metricTrace_eq_trace_sharpL,
    symmCompOfNondegenerate_toBilinForm h]
  congr 1
  ext v
  refine ext_pseudoInner_right (𝕜 := ℝ) fun w ↦ ?_
  simp only [LinearMap.comp_apply, symmCompOfNondegenerate_metricForm_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, pseudoInner_sharpL_left,
    ContinuousLinearMap.precomp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.BilinForm.flip_apply, ContinuousLinearMap.toBilinForm_apply]
  rw [← pseudoInner_sharpL_left (sharpL V (k w)) (h v), real_pseudoInner_comm,
    pseudoInner_sharpL_left]

@[simp]
lemma metricTrace_add (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace (h + k) = metricTrace h + metricTrace k := by
  simp [metricTrace_eq_trace_sharpL, ContinuousLinearMap.comp_add]

@[simp]
lemma metricTrace_smul (c : ℝ) (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace (c • h) = c * metricTrace h := by
  simp [metricTrace_eq_trace_sharpL]

@[simp]
lemma metricTrace_sub (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace (h - k) = metricTrace h - metricTrace k := by
  simp [metricTrace_eq_trace_sharpL, ContinuousLinearMap.comp_sub]

@[simp]
lemma metricTrace_zero : metricTrace (0 : V →L[ℝ] V →L[ℝ] ℝ) = 0 := by
  simp [metricTrace_eq_trace_sharpL]

@[simp]
lemma metricTrace_neg (h : V →L[ℝ] V →L[ℝ] ℝ) : metricTrace (-h) = -metricTrace h := by
  simp [metricTrace_eq_trace_sharpL, ContinuousLinearMap.comp_neg]

/-- The metric has trace the dimension, in every signature. -/
@[simp]
lemma metricTrace_pseudoInnerSL :
    metricTrace (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) = Module.finrank ℝ V := by
  have h : ((sharpL V).comp (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ)).toLinearMap = LinearMap.id := by
    ext v
    exact sharpL_pseudoInnerSL v
  rw [metricTrace_eq_trace_sharpL, h, LinearMap.trace_id]

/-- The metric trace of a multiple of the metric: `tr (a g) = a n`. -/
lemma metricTrace_smul_pseudoInnerSL (a : ℝ) :
    metricTrace (a • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ)) = a * Module.finrank ℝ V := by
  rw [metricTrace_smul, metricTrace_pseudoInnerSL]

/-- The metric trace of a tensor product of covectors is their metric pairing
`tr_g (α ⊗ β) = α(β♯)`. -/
lemma metricTrace_smulRight (α β : V →L[ℝ] ℝ) :
    metricTrace (α.smulRight β) = α (sharpL V β) := by
  have h : ((sharpL V).comp (α.smulRight β)).toLinearMap =
      α.toLinearMap.smulRight (sharpL V β) := by
    ext v
    simp
  rw [metricTrace_eq_trace_sharpL, h, LinearMap.trace_smulRight]
  rfl

/-- The metric trace evaluated in a basis and its metric dual basis. -/
lemma metricTrace_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace h = ∑ i, h (b i) (sharpL V (LinearMap.toContinuousLinearMap (b.coord i))) := by
  rw [metricTrace_eq_trace_sharpL, trace_eq_sum_inner b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, pseudoInner_sharpL_right]

/-!
## C. The induced scalar product on bilinear forms
-/

/-- The metric dual basis is the raised coordinate functionals, `bⁱ = (b.coord i)♯`. -/
lemma sharpL_coord_eq_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (i : ι) :
    sharpL V (LinearMap.toContinuousLinearMap (b.coord i)) =
      metricForm.dualBasis toBilinForm_nondegenerate b i := by
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have hrepr := LinearMap.BilinForm.dualBasis_repr_apply toBilinForm_nondegenerate
    (metricForm.dualBasis (V := V) toBilinForm_nondegenerate b) w i
  rw [LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm, metricForm_apply] at hrepr
  rw [pseudoInner_sub_left, pseudoInner_sharpL_left, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, hrepr, real_pseudoInner_comm, sub_self]

/-- The scalar product in two bases, one per slot: for bases `bᵢ`, `cⱼ` with metric dual bases
`bⁱ`, `cʲ`, `⟨h, k⟩_g = ∑ᵢⱼ h(bᵢ, cⱼ) k(bⁱ, cʲ)`, in every signature. -/
lemma metricInner_eq_sum_basis₂ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (b : Module.Basis ι ℝ V) (c : Module.Basis κ ℝ V)
    (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h k = ∑ i, ∑ j, h (b i) (c j) *
      k (metricForm.dualBasis toBilinForm_nondegenerate b i)
        (metricForm.dualBasis toBilinForm_nondegenerate c j) := by
  set db := metricForm.dualBasis (V := V) toBilinForm_nondegenerate b
  set dc := metricForm.dualBasis (V := V) toBilinForm_nondegenerate c with hdc_def
  have hdd : metricForm.dualBasis toBilinForm_nondegenerate db = b :=
    LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm b
  have hb (y : V) (i : ι) : b.repr y i = pseudoInner ℝ y (db i) := by
    have hrepr := LinearMap.BilinForm.dualBasis_repr_apply toBilinForm_nondegenerate db y i
    rwa [hdd, metricForm_apply] at hrepr
  have hdrepr (y : V) (j : κ) : dc.repr y j = pseudoInner ℝ y (c j) := by
    rw [hdc_def, LinearMap.BilinForm.dualBasis_repr_apply, metricForm_apply]
  rw [metricInner_eq_trace_symmCompOfNondegenerate, LinearMap.trace_eq_matrix_trace ℝ dc,
    Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    symmCompOfNondegenerate_metricForm_apply, symmCompOfNondegenerate_metricForm_apply, hdrepr,
    pseudoInner_sharpL_left, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.toBilinForm_apply]
  conv_lhs => rw [← b.sum_repr (sharpL V _)]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb, pseudoInner_sharpL_left,
    LinearMap.coe_toContinuousLinearMap']
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The scalar product in a basis `bᵢ` and its metric dual basis `bⁱ`:
`⟨h, k⟩_g = ∑ᵢⱼ h(bᵢ, bⱼ) k(bⁱ, bʲ)`, in every signature. -/
lemma metricInner_eq_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h k = ∑ i, ∑ j, h (b i) (b j) *
      k (metricForm.dualBasis toBilinForm_nondegenerate b i)
        (metricForm.dualBasis toBilinForm_nondegenerate b j) :=
  metricInner_eq_sum_basis₂ b b h k

/-- The scalar product is symmetric, for all bilinear forms. -/
lemma metricInner_comm (h k : V →L[ℝ] V →L[ℝ] ℝ) : metricInner h k = metricInner k h := by
  set b := Module.finBasis ℝ V
  set d := metricForm.dualBasis (V := V) toBilinForm_nondegenerate b
  have hdd : metricForm.dualBasis toBilinForm_nondegenerate d = b :=
    LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm b
  rw [metricInner_eq_sum_basis d, hdd, metricInner_eq_sum_basis b]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Transposing both forms does not change the scalar product: `⟨hᵀ, kᵀ⟩_g = ⟨h, k⟩_g`. -/
lemma metricInner_transpose {h k h' k' : V →L[ℝ] V →L[ℝ] ℝ} (hh' : ∀ a b, h' a b = h b a)
    (hk' : ∀ a b, k' a b = k b a) : metricInner h' k' = metricInner h k := by
  rw [metricInner_eq_sum_basis (Module.finBasis ℝ V), metricInner_eq_sum_basis
    (Module.finBasis ℝ V), Finset.sum_comm]
  simp only [hh', hk']

lemma metricInner_add_left (h h' k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner (h + h') k = metricInner h k + metricInner h' k := by
  simp only [metricInner_eq_sum_basis (Module.finBasis ℝ V), add_apply,
    add_mul, Finset.sum_add_distrib]

lemma metricInner_add_right (h k k' : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h (k + k') = metricInner h k + metricInner h k' := by
  rw [metricInner_comm, metricInner_add_left, metricInner_comm k, metricInner_comm k']

lemma metricInner_smul_left (a : ℝ) (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner (a • h) k = a * metricInner h k := by
  simp only [metricInner_eq_sum_basis (Module.finBasis ℝ V), smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma metricInner_smul_right (a : ℝ) (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h (a • k) = a * metricInner h k := by
  rw [metricInner_comm, metricInner_smul_left, metricInner_comm]

variable (V) in
/-- The induced scalar product as a bilinear form on bilinear forms, for Mathlib's
`LinearMap.BilinForm` API: it is symmetric (`isSymm_metricInnerₗ`) and nondegenerate
(`nondegenerate_metricInnerₗ`) in every signature. -/
@[expose] noncomputable def metricInnerₗ : LinearMap.BilinForm ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  LinearMap.mk₂ ℝ metricInner metricInner_add_left metricInner_smul_left metricInner_add_right
    metricInner_smul_right

@[simp]
lemma metricInnerₗ_apply (h k : V →L[ℝ] V →L[ℝ] ℝ) : metricInnerₗ V h k = metricInner h k :=
  rfl

/-- The induced scalar product is symmetric, for all bilinear forms. -/
lemma isSymm_metricInnerₗ : (metricInnerₗ V).IsSymm :=
  ⟨metricInner_comm⟩

@[simp]
lemma metricInner_zero_left (k : V →L[ℝ] V →L[ℝ] ℝ) : metricInner 0 k = 0 :=
  LinearMap.map_zero₂ (metricInnerₗ V) k

@[simp]
lemma metricInner_zero_right (h : V →L[ℝ] V →L[ℝ] ℝ) : metricInner h 0 = 0 :=
  (metricInnerₗ V h).map_zero

@[simp]
lemma metricInner_neg_left (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner (-h) k = -metricInner h k :=
  LinearMap.map_neg₂ (metricInnerₗ V) h k

@[simp]
lemma metricInner_neg_right (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h (-k) = -metricInner h k :=
  (metricInnerₗ V h).map_neg k

lemma metricInner_sub_left (h h' k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner (h - h') k = metricInner h k - metricInner h' k :=
  LinearMap.map_sub₂ (metricInnerₗ V) h h' k

lemma metricInner_sub_right (h k k' : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h (k - k') = metricInner h k - metricInner h k' :=
  (metricInnerₗ V h).map_sub k k'

/-- The scalar product against a transpose is the trace of the raised forms: if `k'` is the
transpose of `k`, then `⟨h, k⟩_g = tr (h♯ ∘ k'♯)`. -/
lemma metricInner_eq_trace_sharpL_of_transpose (h : V →L[ℝ] V →L[ℝ] ℝ)
    {k k' : V →L[ℝ] V →L[ℝ] ℝ} (hk' : ∀ a b, k' a b = k b a) :
    metricInner h k =
      LinearMap.trace ℝ V (((sharpL V).comp h).comp ((sharpL V).comp k')).toLinearMap := by
  rw [metricInner_eq_trace_symmCompOfNondegenerate, symmCompOfNondegenerate_toBilinForm]
  congr 1
  ext v
  have hv : LinearMap.toContinuousLinearMap (k.toBilinForm.flip v) = k' v := by
    ext w
    simp [hk']
  simp [symmCompOfNondegenerate_metricForm_apply, hv]

/-- On a symmetric second form the scalar product is the trace `tr (h♯ ∘ k♯)` of the raised
forms. -/
lemma metricInner_eq_trace_sharpL (h : V →L[ℝ] V →L[ℝ] ℝ) {k : V →L[ℝ] V →L[ℝ] ℝ}
    (hk : k.toBilinForm.IsSymm) :
    metricInner h k =
      LinearMap.trace ℝ V (((sharpL V).comp h).comp ((sharpL V).comp k)).toLinearMap :=
  metricInner_eq_trace_sharpL_of_transpose h hk.eq

/-- On a symmetric first form the scalar product is the trace `tr (h♯ ∘ k♯)` of the raised
forms. -/
lemma metricInner_eq_trace_sharpL_of_symm_left {h : V →L[ℝ] V →L[ℝ] ℝ}
    (hh : h.toBilinForm.IsSymm) (k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h k =
      LinearMap.trace ℝ V (((sharpL V).comp h).comp ((sharpL V).comp k)).toLinearMap := by
  rw [metricInner_comm, metricInner_eq_trace_sharpL k hh]
  exact LinearMap.trace_comp_comm' (R := ℝ) ((sharpL V).comp h).toLinearMap
    ((sharpL V).comp k).toLinearMap

/-- The scalar product with `⟪L ·, ·⟫` is the metric trace of `h(L ·, ·)` when `h` is
symmetric. -/
lemma metricInner_pseudoInnerSL_comp_of_symm_left {h : V →L[ℝ] V →L[ℝ] ℝ}
    (hh : h.toBilinForm.IsSymm) (L : V →L[ℝ] V) :
    metricInner h ((pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ).comp L) = metricTrace (h.comp L) := by
  have hid : (sharpL V).comp ((pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ).comp L) = L := by
    ext v
    exact sharpL_pseudoInnerSL (L v)
  rw [metricInner_eq_trace_sharpL_of_symm_left hh, hid, metricTrace_eq_trace_sharpL,
    ContinuousLinearMap.comp_assoc]

/-- The scalar product with `⟪L ·, ·⟫` is the metric trace of `h(L ·, ·)` when `L` is
self-adjoint. -/
lemma metricInner_pseudoInnerSL_comp_of_isSelfAdjoint (h : V →L[ℝ] V →L[ℝ] ℝ) {L : V →L[ℝ] V}
    (hL : ∀ a b, pseudoInner ℝ (L a) b = pseudoInner ℝ (L b) a) :
    metricInner h ((pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ).comp L) = metricTrace (h.comp L) := by
  have hid : (sharpL V).comp ((pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ).comp L) = L := by
    ext v
    exact sharpL_pseudoInnerSL (L v)
  rw [metricInner_eq_trace_sharpL h (k := (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ).comp L) ⟨fun a b ↦
      (real_pseudoInnerSL_apply (L a) b).trans
        ((hL a b).trans (real_pseudoInnerSL_apply (L b) a).symm)⟩,
    hid, metricTrace_eq_trace_sharpL, ContinuousLinearMap.comp_assoc]

/-- The scalar product with a tensor product of covectors: `⟨α ⊗ β, k⟩_g = k(α♯, β♯)`, in every
signature. -/
lemma metricInner_smulRight_left (α β : V →L[ℝ] ℝ) (k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner (α.smulRight β) k = k (sharpL V α) (sharpL V β) := by
  rw [metricInner_eq_sum_basis (Module.finBasis ℝ V)]
  set b := Module.finBasis ℝ V
  set d := metricForm.dualBasis (V := V) toBilinForm_nondegenerate b
  have hdd : metricForm.dualBasis toBilinForm_nondegenerate d = b :=
    LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm b
  have hsharp (γ : V →L[ℝ] ℝ) : sharpL V γ = ∑ i, γ (b i) • d i := by
    conv_lhs => rw [← d.sum_repr (sharpL V γ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, metricForm_apply, pseudoInner_sharpL_left]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    hsharp, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The scalar product of tensor products of covectors is the product of their inverse-metric
pairings: `⟨α ⊗ β, γ ⊗ δ⟩_g = g⁻¹(α, γ) g⁻¹(β, δ)`. -/
lemma metricInner_smulRight_smulRight (α β γ δ : V →L[ℝ] ℝ) :
    metricInner (α.smulRight β) (γ.smulRight δ) =
      dualPseudoInnerSL V α γ * dualPseudoInnerSL V β δ := by
  have hs (ω η : V →L[ℝ] ℝ) : ω (sharpL V η) = η (sharpL V ω) := by
    rw [← pseudoInner_sharpL_left, pseudoInner_sharpL_right]
  rw [metricInner_smulRight_left, dualPseudoInnerSL_apply, dualPseudoInnerSL_apply, hs α γ, hs β δ]
  simp

/-- **The induced scalar product is nondegenerate**, in every signature: against `α ⊗ β` it
reads `h(α♯, β♯)`, and every vector is a `♯`. -/
lemma nondegenerate_metricInnerₗ : (metricInnerₗ V).Nondegenerate := by
  have hs (v : V) : sharpL V ((pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) v) = v :=
    sharpL_pseudoInnerSL v
  have hsep : (metricInnerₗ V).SeparatingLeft := fun h hh ↦ by
    ext a c
    have hac := hh (((pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) a).smulRight
      ((pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) c))
    rwa [metricInnerₗ_apply, metricInner_comm, metricInner_smulRight_left, hs, hs] at hac
  exact ⟨hsep, fun k hk ↦ hsep k fun h ↦ by rw [metricInnerₗ_apply, metricInner_comm]; exact hk h⟩

/-- `⟨h, g⟩_g = tr_g h`. -/
@[simp]
lemma metricInner_pseudoInnerSL (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) = metricTrace h := by
  have hid : (sharpL V).comp (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ V := by
    ext v
    exact sharpL_pseudoInnerSL v
  rw [metricInner_eq_trace_sharpL h toBilinForm_isSymm, hid, ContinuousLinearMap.comp_id,
    metricTrace_eq_trace_sharpL]

/-- Contracting the metric in the left slot takes the metric trace. -/
@[simp]
lemma metricInner_pseudoInnerSL_left (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) h = metricTrace h := by
  rw [metricInner_comm, metricInner_pseudoInnerSL]

/-- The metric square of a multiple of the metric: `|a g|² = a² n`, in every signature. -/
lemma metricNormSq_smul_pseudoInnerSL (a : ℝ) :
    metricNormSq (a • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ)) = a ^ 2 * Module.finrank ℝ V := by
  rw [metricNormSq, metricInner_smul_left, metricInner_smul_right, metricInner_pseudoInnerSL,
    metricTrace_pseudoInnerSL]
  ring

/-- The metric square of a multiple of the metric plus a form:
`|a g + S|² = a² n + 2a tr_g S + |S|²`, in every signature. -/
lemma metricNormSq_smul_pseudoInnerSL_add (a : ℝ) (S : V →L[ℝ] V →L[ℝ] ℝ) :
    metricNormSq ((a • pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ) + S) =
      a ^ 2 * Module.finrank ℝ V + 2 * a * metricTrace S + metricNormSq S := by
  have hS : metricInner (a • (pseudoInnerSL : V →L[ℝ] V →L[ℝ] ℝ)) S = a * metricTrace S := by
    rw [metricInner_smul_left, metricInner_pseudoInnerSL_left]
  rw [metricNormSq, metricInner_add_left, metricInner_add_right, metricInner_add_right, hS,
    metricInner_comm S, hS, ← metricNormSq, ← metricNormSq, metricNormSq_smul_pseudoInnerSL]
  ring

/-- The metric square is quadratic: `|a S|² = a² |S|²`. -/
lemma metricNormSq_smul (a : ℝ) (S : V →L[ℝ] V →L[ℝ] ℝ) :
    metricNormSq (a • S) = a ^ 2 * metricNormSq S := by
  rw [metricNormSq, metricInner_smul_left, metricInner_smul_right, metricNormSq]
  ring

@[simp]
lemma metricNormSq_zero : metricNormSq (0 : V →L[ℝ] V →L[ℝ] ℝ) = 0 :=
  metricInner_zero_left 0

@[simp]
lemma metricNormSq_neg (S : V →L[ℝ] V →L[ℝ] ℝ) : metricNormSq (-S) = metricNormSq S := by
  rw [metricNormSq, metricInner_neg_left, metricInner_neg_right, neg_neg, metricNormSq]

/-- The metric square of a sum: `|S + T|² = |S|² + 2 ⟨S, T⟩_g + |T|²`, in every signature. -/
lemma metricNormSq_add (S T : V →L[ℝ] V →L[ℝ] ℝ) :
    metricNormSq (S + T) = metricNormSq S + 2 * metricInner S T + metricNormSq T := by
  rw [metricNormSq, metricInner_add_left, metricInner_add_right, metricInner_add_right,
    metricInner_comm T S, ← metricNormSq, ← metricNormSq]
  ring


/-- A self-adjoint map composed with a skew-adjoint one is traceless, in every signature:
the transpose of `S A` is conjugate, through `♭`, to `(S A)^† = -A S`, and a map and its transpose
have the same trace. -/
lemma trace_comp_eq_zero_of_symm_of_skew {S A : V →ₗ[ℝ] V}
    (hS : ∀ u w, pseudoInner ℝ (S u) w = pseudoInner ℝ u (S w))
    (hA : ∀ u w, pseudoInner ℝ (A u) w = -pseudoInner ℝ u (A w)) :
    LinearMap.trace ℝ V (S ∘ₗ A) = 0 := by
  let e : V ≃ₗ[ℝ] Module.Dual ℝ V :=
    (flatEquiv ℝ V).toLinearEquiv.trans
      (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).symm
  have he (v w : V) : e v w = pseudoInner ℝ v w := flatEquiv_apply v w
  have hesymm (φ : Module.Dual ℝ V) (w : V) : pseudoInner ℝ (e.symm φ) w = φ w := by
    rw [← he, LinearEquiv.apply_symm_apply]
  have key : Module.Dual.transpose (R := ℝ) (S ∘ₗ A) = e.conj (-(A ∘ₗ S)) := by
    ext φ w
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, he, Module.Dual.transpose_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      pseudoInner_neg_left, hA, hS, neg_neg]
    exact (hesymm φ (S (A w))).symm
  have h := LinearMap.trace_transpose' (R := ℝ) (S ∘ₗ A)
  rw [key, LinearMap.trace_conj', map_neg, LinearMap.trace_comp_comm'] at h
  linarith

/-- Metric adjoints have the same trace, in every signature: if `⟪A u, w⟫ = ⟪u, B w⟫` then
`tr A = tr B`, since the transpose of `A` is `B` conjugated by `♭`. -/
lemma trace_eq_of_inner_apply_eq {A B : V →ₗ[ℝ] V}
    (h : ∀ u w, pseudoInner ℝ (A u) w = pseudoInner ℝ u (B w)) :
    LinearMap.trace ℝ V A = LinearMap.trace ℝ V B := by
  let e : V ≃ₗ[ℝ] Module.Dual ℝ V :=
    (flatEquiv ℝ V).toLinearEquiv.trans
      (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).symm
  have he (v w : V) : e v w = pseudoInner ℝ v w := flatEquiv_apply v w
  have hesymm (φ : Module.Dual ℝ V) (w : V) : pseudoInner ℝ (e.symm φ) w = φ w := by
    rw [← he, LinearEquiv.apply_symm_apply]
  have key : Module.Dual.transpose (R := ℝ) A = e.conj B := by
    ext φ w
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, he, Module.Dual.transpose_apply, LinearMap.comp_apply,
      real_pseudoInner_comm, ← h, real_pseudoInner_comm]
    exact (hesymm φ (A w)).symm
  have ht := LinearMap.trace_transpose' (R := ℝ) A
  rw [key, LinearMap.trace_conj'] at ht
  exact ht.symm

/-- The metric trace does not see transposition: if `k(a, d) = h(d, a)` then
`tr_g k = tr_g h`, in every signature. -/
lemma metricTrace_eq_of_apply_eq {h k : V →L[ℝ] V →L[ℝ] ℝ} (hk : ∀ a d, k a d = h d a) :
    metricTrace k = metricTrace h :=
  trace_eq_of_inner_apply_eq fun u w ↦ by
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, pseudoInner_sharpL_left,
      pseudoInner_sharpL_right, hk]

/-- The metric trace evaluated in a basis and its metric dual basis, in the other order:
`tr_g h = ∑ᵢ h(bⁱ♯, bᵢ)`. -/
lemma metricTrace_eq_sum_swap {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace h = ∑ i, h (sharpL V (LinearMap.toContinuousLinearMap (b.coord i))) (b i) := by
  let k : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ LinearMap.toContinuousLinearMap
        { toFun := fun d ↦ h d a
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  rw [← metricTrace_eq_of_apply_eq (h := h) (k := k) fun a d ↦ rfl, metricTrace_eq_sum b]
  rfl

/-- The metric trace is invariant under isometries, in every signature: if `L : U → V` is onto
and `⟪L u, L v⟫ = ⟪u, v⟫`, a form `k = h (L ·, L ·)` has `tr_g k = tr_g h`. Nondegeneracy makes `L`
injective, and the raised forms are conjugate, `♯ k = L⁻¹ (♯ h) L`. Surjectivity is forced: in
codimension one the trace splits off a normal term (`trace_eq_trace_adjoint_comp_add`). -/
lemma metricTrace_eq_of_isometry {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [T2Space U] [FiniteDimensional ℝ U]
    [PseudoInnerProductSpace ℝ U] (L : U →ₗ[ℝ] V) (hL : ∀ u v,
      pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v)
    (hLs : Function.Surjective L) {h : V →L[ℝ] V →L[ℝ] ℝ} {k : U →L[ℝ] U →L[ℝ] ℝ}
    (hk : ∀ u v, k u v = h (L u) (L v)) : metricTrace k = metricTrace h := by
  have hLi : Function.Injective L := fun u u' huu' ↦ sub_eq_zero.mp <|
    eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun v ↦ by
      rw [← hL, map_sub, huu', sub_self, pseudoInner_zero_left]
  have hsharp (u : U) : L (sharpL U (k u)) = sharpL V (h (L u)) := by
    refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
    obtain ⟨v, rfl⟩ := hLs w
    rw [pseudoInner_sub_left, hL, pseudoInner_sharpL_left, pseudoInner_sharpL_left, hk, sub_self]
  have key : ((sharpL U).comp k).toLinearMap =
      (LinearEquiv.ofBijective L ⟨hLi, hLs⟩).symm.conj ((sharpL V).comp h).toLinearMap := by
    ext u
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.eq_symm_apply]
    exact hsharp u
  rw [metricTrace_eq_trace_sharpL, metricTrace_eq_trace_sharpL, key, LinearMap.trace_conj']

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- Two nonorthogonal isotropic vectors give a basis of a plane. -/
lemma exists_basis_of_isotropic_pair (hV : Module.finrank ℝ V = 2) {a b : V}
    (ha : pseudoInner ℝ a a = 0) (hb : pseudoInner ℝ b b = 0) (hab : pseudoInner ℝ a b ≠ 0) :
    ∃ B : Module.Basis (Fin 2) ℝ V, ⇑B = ![a, b] := by
  have hba : pseudoInner ℝ b a ≠ 0 := by rwa [real_pseudoInner_comm]
  have hli : LinearIndependent ℝ ![a, b] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    have h1 := congrArg (pseudoInner ℝ a) hst
    have h2 := congrArg (pseudoInner ℝ b) hst
    simp only [pseudoInner_add_right, pseudoInner_smul_right, ha, hb, mul_zero, zero_add, add_zero,
      pseudoInner_zero_right] at h1 h2
    exact ⟨(mul_eq_zero.mp h2).resolve_right hba, (mul_eq_zero.mp h1).resolve_right hab⟩
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV]),
    coe_basisOfLinearIndependentOfCardEqFinrank hli _⟩

/-- The metric trace in a null frame of a plane: if `⟪a, a⟫ = ⟪b, b⟫ = 0` and `⟪a, b⟫ ≠ 0` in a
two-dimensional space, then `tr_g h = (h(a, b) + h(b, a)) / ⟪a, b⟫`. The pair is a basis, with
metric dual basis `(b / ⟪a, b⟫, a / ⟪a, b⟫)` (`metricTrace_eq_sum`). In Lorentzian signature these
are the light-cone frames of null coordinates. -/
lemma metricTrace_eq_of_isotropic_pair (hV : Module.finrank ℝ V = 2) {a b : V}
    (ha : pseudoInner ℝ a a = 0) (hb : pseudoInner ℝ b b = 0) (hab : pseudoInner ℝ a b ≠ 0)
    (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricTrace h = (h a b + h b a) / pseudoInner ℝ a b := by
  obtain ⟨B, hB⟩ := exists_basis_of_isotropic_pair hV ha hb hab
  have hsharp (i : Fin 2) (v : V) (hv : ∀ j, pseudoInner ℝ v (B j) = B.coord i (B j)) :
      sharpL V (LinearMap.toContinuousLinearMap (B.coord i)) = v := by
    refine (flatEquiv ℝ V).injective (ContinuousLinearMap.ext fun w ↦ ?_)
    have hw : (pseudoInnerSL (𝕜 := ℝ) (E := V) v).toLinearMap = B.coord i :=
      B.ext fun j ↦ by simpa [pseudoInnerSL_apply] using hv j
    rw [show flatEquiv ℝ V (sharpL V (LinearMap.toContinuousLinearMap (B.coord i))) =
      LinearMap.toContinuousLinearMap (B.coord i) from (flatEquiv ℝ V).apply_symm_apply _]
    rw [flatEquiv_apply, ← pseudoInnerSL_apply (𝕜 := ℝ)]
    exact (congrArg (fun L : V →ₗ[ℝ] ℝ ↦ L w) hw).symm
  have h0 : sharpL V (LinearMap.toContinuousLinearMap (B.coord 0)) = (pseudoInner ℝ a b)⁻¹ • b :=
    hsharp 0 _ fun j ↦ by
      fin_cases j <;> simp only [Module.Basis.coord_apply, Module.Basis.repr_self] <;>
        simp [hB, real_pseudoInner_comm a b, hab, hb]
  have h1 : sharpL V (LinearMap.toContinuousLinearMap (B.coord 1)) = (pseudoInner ℝ a b)⁻¹ • a :=
    hsharp 1 _ fun j ↦ by
      fin_cases j <;> simp only [Module.Basis.coord_apply, Module.Basis.repr_self] <;>
        simp [hB, hab, ha]
  rw [metricTrace_eq_sum B h, Fin.sum_univ_two, h0, h1, hB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, smul_eq_mul]
  field_simp

/-- A symmetric form is orthogonal to an antisymmetric one, in every signature: transposing both
changes the sign of the scalar product (`metricInner_transpose`). -/
lemma metricInner_eq_zero_of_symm_of_antisymm {h k : V →L[ℝ] V →L[ℝ] ℝ}
    (hh : h.toBilinForm.IsSymm) (hk : ∀ u w, k u w = -k w u) : metricInner h k = 0 := by
  have ht := metricInner_transpose (h := h) (k := k) (h' := h) (k' := -k) hh.eq fun a b ↦ by
    simp [hk b a]
  rw [metricInner_neg_right] at ht
  linarith

/-!
## D. Orthogonal bases and positivity
-/

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
/-- Every metric has an orthogonal basis, in every signature (Mathlib's
`LinearMap.BilinForm.exists_orthogonal_basis` for the symmetric form `⟪·, ·⟫`). -/
lemma exists_basis_inner_eq_zero :
    ∃ v : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ i j, i ≠ j → pseudoInner ℝ (v i) (v j) = 0 := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.1 (toBilinForm_isSymm (E := V)))
  exact ⟨v, fun i j hij ↦ by simpa [Function.onFun, pseudoInnerSL_apply (𝕜 := ℝ)] using hv hij⟩

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- The vectors of an orthogonal basis have nonzero square, by nondegeneracy. -/
lemma inner_self_ne_zero_of_inner_eq_zero {ι : Type*} [Fintype ι] (v : Module.Basis ι ℝ V)
    (hv : ∀ i j, i ≠ j → pseudoInner ℝ (v i) (v j) = 0) (i : ι) :
    pseudoInner ℝ (v i) (v i) ≠ 0 := by
  intro h0
  refine v.ne_zero i (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun u ↦ ?_)
  have hexp : pseudoInner ℝ (v i) u = ∑ j, v.repr u j * pseudoInner ℝ (v i) (v j) := by
    conv_lhs => rw [← v.sum_repr u]
    rw [← pseudoInnerSL_apply (𝕜 := ℝ), map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, pseudoInnerSL_apply, smul_eq_mul]
  rw [hexp, Finset.sum_eq_single i (fun j _ hji ↦ by rw [hv i j (Ne.symm hji), mul_zero])
    (by simp), h0, mul_zero]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- The metric dual basis of an orthogonal basis is `vᵢ / ⟪vᵢ, vᵢ⟫`. -/
lemma dualBasis_of_inner_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℝ V) (hv : ∀ i j, i ≠ j → pseudoInner ℝ (v i) (v j) = 0) (i : ι) :
    metricForm.dualBasis toBilinForm_nondegenerate v i = (pseudoInner ℝ (v i) (v i))⁻¹ • v i := by
  refine congrFun ((LinearMap.BilinForm.dualBasis_eq_iff toBilinForm_nondegenerate v
    fun a ↦ (pseudoInner ℝ (v a) (v a))⁻¹ • v a).2 fun a c ↦ ?_) i
  rw [metricForm_apply, real_pseudoInner_smul_left]
  split_ifs with hca
  · rw [hca]
    exact inv_mul_cancel₀ (inner_self_ne_zero_of_inner_eq_zero v hv a)
  · rw [hv a c (Ne.symm hca), mul_zero]

/-- The scalar product in an orthogonal basis:
`⟨h, k⟩_g = ∑ᵢⱼ h(vᵢ, vⱼ) k(vᵢ, vⱼ) / (⟪vᵢ, vᵢ⟫ ⟪vⱼ, vⱼ⟫)`, in every signature. -/
lemma metricInner_eq_sum_of_inner_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℝ V) (hv : ∀ i j, i ≠ j → pseudoInner ℝ (v i) (v j) = 0)
    (h k : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner h k = ∑ i, ∑ j, h (v i) (v j) * k (v i) (v j) /
      (pseudoInner ℝ (v i) (v i) * pseudoInner ℝ (v j) (v j)) := by
  rw [metricInner_eq_sum_basis v]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dualBasis_of_inner_eq_zero v hv, map_smul, smul_apply,
    smul_eq_mul]
  ring

/-- The metric square in an orthogonal basis:
`|h|²_g = ∑ᵢⱼ h(vᵢ, vⱼ)² / (⟪vᵢ, vᵢ⟫ ⟪vⱼ, vⱼ⟫)`, for every bilinear form and in every
signature. -/
lemma metricNormSq_eq_sum_of_inner_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℝ V) (hv : ∀ i j, i ≠ j → pseudoInner ℝ (v i) (v j) = 0)
    (h : V →L[ℝ] V →L[ℝ] ℝ) :
    metricNormSq h = ∑ i, ∑ j, h (v i) (v j) ^ 2 /
      (pseudoInner ℝ (v i) (v i) * pseudoInner ℝ (v j) (v j)) := by
  simp only [metricNormSq, metricInner_eq_sum_of_inner_eq_zero v hv, sq]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
/-- In a definite metric, of either sign, the products `⟪vᵢ, vᵢ⟫ ⟪vⱼ, vⱼ⟫` over an orthogonal
basis are positive. -/
lemma mul_inner_self_pos_of_inner_eq_zero (hdef : index V = 0 ∨ coindex V = 0) {ι : Type*}
    [Fintype ι] (v : Module.Basis ι ℝ V) (hv : ∀ i j, i ≠ j → pseudoInner ℝ (v i) (v j) = 0)
    (i j : ι) : 0 < pseudoInner ℝ (v i) (v i) * pseudoInner ℝ (v j) (v j) := by
  have hne := inner_self_ne_zero_of_inner_eq_zero v hv
  rcases hdef with h0 | h0
  · have hp (a : ι) : 0 < pseudoInner ℝ (v a) (v a) := (hne a).lt_or_gt.resolve_left fun hn ↦ by
      have := one_le_index_of_neg (v.ne_zero a) hn
      omega
    exact mul_pos (hp i) (hp j)
  · have hn (a : ι) : pseudoInner ℝ (v a) (v a) < 0 := (hne a).lt_or_gt.resolve_right fun hp ↦ by
      have := one_le_coindex_of_pos (v.ne_zero a) hp
      omega
    exact mul_pos_of_neg_of_neg (hn i) (hn j)

/-- In a definite metric, of either sign, every bilinear form has nonnegative square: on an
orthogonal basis the square is a sum of squares over positive weights. -/
lemma metricNormSq_nonneg_of_index_eq_zero_or_coindex_eq_zero
    (hdef : index V = 0 ∨ coindex V = 0) (h : V →L[ℝ] V →L[ℝ] ℝ) : 0 ≤ metricNormSq h := by
  obtain ⟨v, hv⟩ := exists_basis_inner_eq_zero (V := V)
  rw [metricNormSq_eq_sum_of_inner_eq_zero v hv]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    div_nonneg (sq_nonneg _) (mul_inner_self_pos_of_inner_eq_zero hdef v hv i j).le

/-- **Positivity of the induced scalar product.** In a positive definite metric every bilinear
form has nonnegative square. O'Neill and the usual treatments take `h` symmetric; the induced
scalar product needs no symmetry. -/
lemma metricNormSq_nonneg (hpos : ∀ v : V, v ≠ 0 → 0 < pseudoInner ℝ v v)
    {h : V →L[ℝ] V →L[ℝ] ℝ} : 0 ≤ metricNormSq h :=
  metricNormSq_nonneg_of_index_eq_zero_or_coindex_eq_zero
    (Or.inl (index_eq_zero_of_posDef fun v hv ↦ by simpa using hpos v hv)) h

/-- The metric square detects vanishing in either definite signature, with no symmetry
assumption on the form. Both diagonal factors have the same strict sign. -/
lemma metricNormSq_eq_zero_iff_of_definite (hd : index V = 0 ∨ coindex V = 0)
    {h : V →L[ℝ] V →L[ℝ] ℝ} : metricNormSq h = 0 ↔ h = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, metricNormSq, metricInner_zero_left]⟩
  obtain ⟨v, hv⟩ := exists_basis_inner_eq_zero (V := V)
  have hw (i j : Fin (Module.finrank ℝ V)) :
      0 < pseudoInner ℝ (v i) (v i) * pseudoInner ℝ (v j) (v j) :=
    mul_inner_self_pos_of_inner_eq_zero hd v hv i j
  rw [metricNormSq_eq_sum_of_inner_eq_zero v hv] at h0
  have hij (i j : Fin (Module.finrank ℝ V)) : h (v i) (v j) = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      div_nonneg (sq_nonneg (h (v i) (v j))) (hw i j).le).1 h0 i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      div_nonneg (sq_nonneg (h (v i) (v j))) (hw i j).le).1 h1 j (Finset.mem_univ _)
    rw [div_eq_zero_iff, or_iff_left (hw i j).ne'] at h2
    exact (pow_eq_zero_iff two_ne_zero).1 h2
  have hi (i : Fin (Module.finrank ℝ V)) : h (v i) = 0 := by
    ext c
    rw [← v.sum_repr c, map_sum]
    simp [hij]
  ext a c
  rw [← v.sum_repr a, map_sum]
  simp [hi]

/-- In a positive definite metric a bilinear form of zero square vanishes: every term of the
orthogonal sum `metricNormSq_eq_sum_of_inner_eq_zero` vanishes, so `h` kills a basis. -/
lemma metricNormSq_eq_zero_iff (hpos : ∀ v : V, v ≠ 0 → 0 < pseudoInner ℝ v v)
    {h : V →L[ℝ] V →L[ℝ] ℝ} : metricNormSq h = 0 ↔ h = 0 :=
  metricNormSq_eq_zero_iff_of_definite
    (.inl (index_eq_zero_of_posDef fun v hv ↦ by simpa using hpos v hv))

/-- A nonzero bilinear form has positive square in a positive definite metric. -/
lemma metricNormSq_pos (hpos : ∀ v : V, v ≠ 0 → 0 < pseudoInner ℝ v v)
    {h : V →L[ℝ] V →L[ℝ] ℝ} (h0 : h ≠ 0) : 0 < metricNormSq h :=
  (metricNormSq_nonneg hpos).lt_of_ne fun he ↦ h0 ((metricNormSq_eq_zero_iff hpos).1 he.symm)

/-- In mixed signature a symmetric form of negative square exists: for `⟪u, u⟫ < 0` and `w`
orthogonal to `u` with `⟪w, w⟫ > 0`, the form `u♭ ⊗ w♭ + w♭ ⊗ u♭` has square
`2 ⟪u, u⟫ ⟪w, w⟫ < 0`. -/
lemma exists_symm_metricNormSq_neg (hind : 0 < index V) (hco : 0 < coindex V) :
    ∃ h : V →L[ℝ] V →L[ℝ] ℝ, h.toBilinForm.IsSymm ∧ metricNormSq h < 0 := by
  obtain ⟨u, hu⟩ := exists_inner_self_neg_of_index_ne_zero hind.ne'
  obtain ⟨w, hw⟩ := exists_inner_self_pos_of_coindex_ne_zero hco.ne'
  set w' := w - (pseudoInner ℝ u w / pseudoInner ℝ u u) • u with hw'
  have huw' : pseudoInner ℝ u w' = 0 := by
    rw [hw', pseudoInner_sub_right, pseudoInner_smul_right, div_mul_cancel₀ _ hu.ne, sub_self]
  have hw'w' : 0 < pseudoInner ℝ w' w' := by
    have hval : pseudoInner ℝ w' w' =
        pseudoInner ℝ w w - pseudoInner ℝ u w ^ 2 / pseudoInner ℝ u u := by
      rw [hw', pseudoInner_sub_left, pseudoInner_sub_right, pseudoInner_sub_right,
        real_pseudoInner_smul_left, real_pseudoInner_smul_left, pseudoInner_smul_right,
        pseudoInner_smul_right, real_pseudoInner_comm u w]
      field_simp
      ring
    have hq : pseudoInner ℝ u w ^ 2 / pseudoInner ℝ u u ≤ 0 :=
      div_nonpos_iff.mpr (Or.inl ⟨sq_nonneg _, hu.le⟩)
    linarith
  set g : V →L[ℝ] V →L[ℝ] ℝ := pseudoInnerSL
  have hi (v w : V) : g v w = pseudoInner ℝ v w := pseudoInnerSL_apply v w
  refine ⟨(g u).smulRight (g w') + (g w').smulRight (g u), ⟨fun a b ↦ ?_⟩, ?_⟩
  · simp only [ContinuousLinearMap.toBilinForm_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, hi, smul_eq_mul]
    ring
  · have hs (v : V) : sharpL V (g v) = v := sharpL_pseudoInnerSL v
    rw [metricNormSq, metricInner_add_left, metricInner_smulRight_left,
      metricInner_smulRight_left, hs, hs]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hi, smul_eq_mul, huw',
      real_pseudoInner_comm u w']
    nlinarith [mul_neg_of_neg_of_pos hu hw'w']

/-- **The sign of the metric square detects mixed signature.** A symmetric form of negative
square exists exactly when the metric is indefinite: both hypotheses of
`exists_symm_metricNormSq_neg` are forced, and positivity holds in every definite signature, of
either sign. Beyond O'Neill, who uses the induced scalar product only in Riemannian signature:
an exact criterion in every signature. -/
lemma exists_symm_metricNormSq_neg_iff :
    (∃ h : V →L[ℝ] V →L[ℝ] ℝ, h.toBilinForm.IsSymm ∧ metricNormSq h < 0) ↔
      0 < index V ∧ 0 < coindex V := by
  refine ⟨fun ⟨h, _, hneg⟩ ↦ ?_, fun ⟨hi, hc⟩ ↦ exists_symm_metricNormSq_neg hi hc⟩
  by_contra hcon
  rw [not_and_or, Nat.not_lt, Nat.not_lt, Nat.le_zero, Nat.le_zero] at hcon
  exact (metricNormSq_nonneg_of_index_eq_zero_or_coindex_eq_zero hcon h).not_gt hneg

/-!
## E. The induced scalar product on covariant tensors
-/

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- A change of metric dual bases: `∑ₘ c.repr bₘ l • bᵐ = cˡ`. -/
lemma sum_repr_smul_dualBasis {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (b : Module.Basis ι ℝ V) (c : Module.Basis κ ℝ V) (l : κ) :
    ∑ m, c.repr (b m) l • metricForm.dualBasis toBilinForm_nondegenerate b m =
      metricForm.dualBasis toBilinForm_nondegenerate c l := by
  have hb (y : V) (m : ι) :
      metricForm (metricForm.dualBasis toBilinForm_nondegenerate b m) y = b.repr y m := by
    rw [(toBilinForm_isSymm (E := V)).eq, ← LinearMap.BilinForm.dualBasis_repr_apply
      toBilinForm_nondegenerate (metricForm.dualBasis toBilinForm_nondegenerate b),
      LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm]
  refine (congrFun ((LinearMap.BilinForm.dualBasis_eq_iff toBilinForm_nondegenerate c
    fun l ↦ ∑ m, c.repr (b m) l • metricForm.dualBasis toBilinForm_nondegenerate b m).2
      fun l n ↦ ?_) l).symm
  have hsum : ∑ m, c.repr (b m) l * b.repr (c n) m = c.repr (c n) l := by
    conv_rhs => rw [← b.sum_repr (c n), map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hb]
  rw [hsum, c.repr_self, Finsupp.single_apply]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- The sum defining `tensorInner` is the same in every basis. -/
lemma sum_mul_dualBasis_eq {k : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (b : Module.Basis ι ℝ V) (c : Module.Basis κ ℝ V)
    (A B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    ∑ i : Fin k → ι, A (fun j ↦ b (i j)) *
        B (fun j ↦ metricForm.dualBasis toBilinForm_nondegenerate b (i j)) =
      ∑ r : Fin k → κ, A (fun j ↦ c (r j)) *
        B (fun j ↦ metricForm.dualBasis toBilinForm_nondegenerate c (r j)) := by
  have hA (i : Fin k → ι) : A (fun j ↦ b (i j)) =
      ∑ r : Fin k → κ, (∏ j, c.repr (b (i j)) (r j)) * A (fun j ↦ c (r j)) := by
    have hb : (fun j ↦ b (i j)) = fun j ↦ ∑ l, c.repr (b (i j)) l • c l :=
      funext fun j ↦ (c.sum_repr _).symm
    rw [hb, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [MultilinearMap.map_smul_univ, RingHom.id_apply, smul_eq_mul]
  have hB (r : Fin k → κ) : ∑ i : Fin k → ι, (∏ j, c.repr (b (i j)) (r j)) *
      B (fun j ↦ metricForm.dualBasis toBilinForm_nondegenerate b (i j)) =
      B (fun j ↦ metricForm.dualBasis toBilinForm_nondegenerate c (r j)) := by
    simp only [← sum_repr_smul_dualBasis b c]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [MultilinearMap.map_smul_univ, RingHom.id_apply, smul_eq_mul]
  simp only [hA, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← hB r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
/-- The tensor scalar product in any basis `bᵢ` and its metric dual basis `bⁱ`:
`⟨A, B⟩_g = ∑ A(bᵢ₁, …, bᵢₖ) B(bⁱ¹, …, bⁱᵏ)`. -/
lemma tensorInner_eq_sum_basis {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (A B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tensorInner A B = ∑ i : Fin k → ι,
      A (fun j ↦ b (i j)) * B (fun j ↦ metricForm.dualBasis toBilinForm_nondegenerate b (i j)) :=
  sum_mul_dualBasis_eq (Module.finBasis ℝ V) b A B

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
/-- The tensor scalar product is symmetric: computed in the metric dual basis, whose dual basis is
the original one, the two tensors trade places. -/
lemma tensorInner_comm {k : ℕ} (A B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tensorInner A B = tensorInner B A := by
  rw [tensorInner_eq_sum_basis
      (metricForm.dualBasis toBilinForm_nondegenerate (Module.finBasis ℝ V)),
    LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm, tensorInner]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
lemma tensorInner_add_left {k : ℕ}
    (A A' B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tensorInner (A + A') B = tensorInner A B + tensorInner A' B := by
  simp only [tensorInner, add_apply, add_mul, Finset.sum_add_distrib]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
lemma tensorInner_add_right {k : ℕ}
    (A B B' : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tensorInner A (B + B') = tensorInner A B + tensorInner A B' := by
  rw [tensorInner_comm, tensorInner_add_left, tensorInner_comm B, tensorInner_comm B']

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
lemma tensorInner_smul_left {k : ℕ} (a : ℝ)
    (A B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tensorInner (a • A) B = a * tensorInner A B := by
  simp only [tensorInner, smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
lemma tensorInner_smul_right {k : ℕ} (a : ℝ)
    (A B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tensorInner A (a • B) = a * tensorInner A B := by
  rw [tensorInner_comm, tensorInner_smul_left, tensorInner_comm]

variable (V) in
/-- The tensor scalar product as a symmetric bilinear form on covariant `k`-tensors
(`isSymm_tensorInnerₗ`). At degree two it is `metricInnerₗ` read on multilinear maps
(`tensorInner_two_eq_metricInner`): the two carriers are kept because `metricInner` is stated on
the continuous bilinear forms that the geometry consumes. -/
@[expose] noncomputable def tensorInnerₗ (k : ℕ) :
    LinearMap.BilinForm ℝ (MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :=
  LinearMap.mk₂ ℝ tensorInner tensorInner_add_left tensorInner_smul_left tensorInner_add_right
    tensorInner_smul_right

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
@[simp]
lemma tensorInnerₗ_apply {k : ℕ} (A B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tensorInnerₗ V k A B = tensorInner A B :=
  rfl

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
lemma isSymm_tensorInnerₗ (k : ℕ) : (tensorInnerₗ V k).IsSymm :=
  ⟨tensorInner_comm⟩

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
@[simp]
lemma tensorInner_zero_left {k : ℕ} (B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tensorInner 0 B = 0 :=
  LinearMap.map_zero₂ (tensorInnerₗ V k) B

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
@[simp]
lemma tensorInner_zero_right {k : ℕ}
    (A : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) : tensorInner A 0 = 0 :=
  (tensorInnerₗ V k A).map_zero

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
@[simp]
lemma tensorInner_neg_left {k : ℕ}
    (A B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tensorInner (-A) B = -tensorInner A B :=
  LinearMap.map_neg₂ (tensorInnerₗ V k) A B

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
@[simp]
lemma tensorInner_neg_right {k : ℕ}
    (A B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tensorInner A (-B) = -tensorInner A B :=
  (tensorInnerₗ V k A).map_neg B

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
lemma tensorInner_sub_left {k : ℕ}
    (A A' B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tensorInner (A - A') B = tensorInner A B - tensorInner A' B :=
  LinearMap.map_sub₂ (tensorInnerₗ V k) A A' B

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
lemma tensorInner_sub_right {k : ℕ}
    (A B B' : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tensorInner A (B - B') = tensorInner A B - tensorInner A B' :=
  (tensorInnerₗ V k A).map_sub B B'

/-- On two-tensors the tensor scalar product is `metricInner`. -/
lemma tensorInner_two_eq_metricInner {h k : V →L[ℝ] V →L[ℝ] ℝ}
    {A B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ V) ℝ}
    (hA : ∀ v w, A ![v, w] = h v w) (hB : ∀ v w, B ![v, w] = k v w) :
    tensorInner A B = metricInner h k := by
  rw [tensorInner, metricInner_eq_sum_basis (Module.finBasis ℝ V), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ Fin (Module.finrank ℝ V)) _ _ fun i ↦ ?_
  have hv (f : Fin (Module.finrank ℝ V) → V) : (fun j ↦ f (i j)) = ![f (i 0), f (i 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [hv (Module.finBasis ℝ V),
    hv (metricForm.dualBasis toBilinForm_nondegenerate (Module.finBasis ℝ V)), hA, hB]
  rfl

/-- On covectors the tensor scalar product is the inverse metric, `⟨α, β⟩_g = g⁻¹(α, β)`. -/
lemma tensorInner_one_eq_dualPseudoInnerSL {α β : V →L[ℝ] ℝ}
    {A B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ V) ℝ}
    (hA : ∀ v, A (fun _ ↦ v) = α v) (hB : ∀ v, B (fun _ ↦ v) = β v) :
    tensorInner A B = dualPseudoInnerSL V α β := by
  set b := Module.finBasis ℝ V
  set d := metricForm.dualBasis (V := V) toBilinForm_nondegenerate b with hd_def
  have hsharp : sharpL V α = ∑ i, α (b i) • d i := by
    conv_lhs => rw [← d.sum_repr (sharpL V α)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd_def, LinearMap.BilinForm.dualBasis_repr_apply, metricForm_apply, pseudoInner_sharpL_left]
  rw [tensorInner_eq_sum_basis b, dualPseudoInnerSL_symm, dualPseudoInnerSL_apply, hsharp, map_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun i ↦ ?_
  have hi (w : Fin (Module.finrank ℝ V) → V) : (fun j ↦ w (i j)) = fun _ ↦ w (i 0) :=
    funext fun j ↦ by rw [Subsingleton.elim j 0]
  rw [hi b, hi d, hA, hB, map_smul, smul_eq_mul]
  rfl

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
/-- **Positivity of the tensor scalar product.** In a positive definite metric every covariant
tensor has nonnegative square: in an orthogonal basis it is a sum of squares over positive
weights. -/
lemma tensorInner_self_nonneg {k : ℕ} (hpos : ∀ v : V, v ≠ 0 → 0 < pseudoInner ℝ v v)
    (A : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) : 0 ≤ tensorInner A A := by
  obtain ⟨v, hv⟩ := exists_basis_inner_eq_zero (V := V)
  rw [tensorInner_eq_sum_basis v]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [dualBasis_of_inner_eq_zero v hv]
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_left_comm]
  exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ (inv_pos.mpr (hpos _ (v.ne_zero _))).le)
    (mul_self_nonneg _)

end PseudoInnerProductSpace
