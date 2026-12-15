/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.HodgeStar
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.IndefiniteDiagonal
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricContraction
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# The codifferential of differential forms on a pseudo-inner product space

On a finite-dimensional real pseudo-inner product space `E`, of any signature, the codifferential
of a differential `(n+1)`-form `ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F` with values in a real normed
space `F` is the `n`-form
`δω(x) = -g^{ab} ι_{eₐ} (∂_{e_b} ω)(x)`,
minus the metric contraction (`PseudoInnerProductSpace.metricContraction`) of the bilinear map
`(u, v) ↦ ι_u (Dω(x) v)`, where `ι_u η = η.curryLeft u` is insertion into the first slot.

## i. Overview

The
definition takes neither a frame nor an orientation. In a basis `bᵢ` with metric dual basis `bⁱ` it
is `δω = -∑ᵢ ι_{bⁱ} ∂_{bᵢ} ω` (`codifferential_eq_sum`); in a pseudo-orthonormal basis,
`⟪bᵢ, bⱼ⟫ = εᵢ δᵢⱼ` with `εᵢ = ±1`, it is `δω = -∑ᵢ εᵢ ι_{bᵢ} ∂_{bᵢ} ω`
(`codifferential_eq_sum_of_isOrthoᵢ_of_abs_eq_one`). Degrees follow Mathlib's `extDeriv`, which
raises `n` to `n + 1`; `δ` lowers `n + 1` to `n`, and `δ ∘ δ = 0` at `C²` regularity
(`codifferential_codifferential_apply`). With the pairing of forms induced by the metric, `δ` is the
formal adjoint of `d`: see `SchwartzMap.integral_metricPairing_extDeriv_eq`. On an oriented space of
dimension `m` and index `s`, with the Hodge star `ContinuousAlternatingMap.hodgeStar`, the
codifferential of an `(n+1)`-form is
`δω = (-1)^(m(n+2)+1+s) ⋆d⋆ω`
(`codifferential_eq_hodgeStar_extDeriv_hodgeStar`): the Riemannian sign `(-1)^(m(n+2)+1)` times
`(-1)^s`. This is the one place the sign is stated.

* `ContinuousAlternatingMap.traceCurryLeft`: the metric contraction `g^{ab} ι_{eₐ} f(e_b)` of a
  linear map `f` into `(n+1)`-forms; `traceCurryLeftCLM` bundles it as a continuous map linear
  over the scalars of the values.
* `codifferentialWithin`, `codifferential`: the codifferential within a set and at a point.

**Implementation notes**

The sign makes `δ` the formal adjoint of Mathlib's `extDeriv`, which carries no factor `1/(n+1)`,
for the Gram pairing of forms (`ContinuousAlternatingMap.metricPairing`); with `+` in front the
adjoint relation fails
(`Counterexample.Codifferential.not_integral_metricPairing_extDeriv_eq_neg_codifferential` in
`tests/Counterexamples`). A frame enters only through the metric dual basis: the pseudo-orthonormal
formula fails for an orthogonal frame that is not normalized
(`Counterexample.Codifferential.codifferential_ne_sum_of_not_normalized`), and the Euclidean
weights fail in Lorentzian signature
(`Counterexample.Codifferential.codifferential_minkowski_ne_euclidean`).
Beats lgt's `SchwartzMap.formCodifferential e s`, a frame sum with free weights, by a frame-free
definition valid for every signature and every basis, with no regularity in the definition. The
identity `δ = ±⋆d⋆` is a theorem here, not a definition: it beats the Riemannian textbook statement
(`m`-dimensional, positive definite, smooth forms) by holding in every signature, for every form,
with the index in the sign.

## ii. Key results

* `codifferential_eq_sum`, `codifferential_eq_sum_dualBasis_left`: the codifferential in any basis.
* `codifferential_eq_sum_of_isOrthoᵢ`: in an orthogonal basis, `-∑ᵢ ⟪bᵢ, bᵢ⟫⁻¹ ι_{bᵢ} ∂_{bᵢ} ω`.
* `codifferential_eq_sum_of_isOrthoᵢ_of_abs_eq_one`: in a pseudo-orthonormal basis,
  `-∑ᵢ εᵢ ι_{bᵢ} ∂_{bᵢ} ω` with `εᵢ = ⟪bᵢ, bᵢ⟫`.
* `codifferential_eq_sum_orthonormalBasis`: on an inner product space, `-∑ᵢ ι_{bᵢ} ∂_{bᵢ} ω`.
* `codifferential_eq_inl_add_sum_inr`, `codifferential_minkowski`: a Lorentzian frame indexed by
  `Fin 1 ⊕ Fin d`, and Minkowski space `ℝ^{1,d}` in its standard frame:
  `δω = -ι_{e₀} ∂₀ ω + ∑ⱼ ι_{eⱼ} ∂ⱼ ω`.
* `codifferentialWithin_codifferentialWithin_apply`, `codifferential_codifferential`: `δ ∘ δ = 0`.
* `codifferential_pullback_of_isometry`: `δ` commutes with pullback by linear isometries (Lorentz
  covariance on `ℝ^{1,d}`).
* `codifferential_eq_hodgeStar_extDeriv_hodgeStar`,
  `codifferentialWithin_eq_hodgeStar_extDerivWithin_hodgeStar`: `δ = (-1)^(m(n+2)+1+s) ⋆d⋆`, with no
  regularity assumption, from its pointwise form `hodgeStar_alternatizeUncurryFin_hodgeStar_comp`.
* `codifferential_extDeriv_constOfIsEmpty`,
  `codifferential_extDeriv_constOfIsEmpty_eq_neg_laplacian`: on functions
  `δ d f = -g^{ab} ∂ₐ ∂_b f` in every signature, and `δ d = -Δ` for Mathlib's Laplacian in a
  Euclidean space.

## iii. Table of contents

- A. The codifferential of differential forms on a pseudo-inner product space
- B. The codifferential in a frame
- C. The codifferential on model spaces
- D. Algebra and congruence
- E. Isometry covariance
- F. `δ d` on functions
- G. `δ ∘ δ = 0`
- H. The codifferential is `±⋆d⋆`

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3, p. 86: the divergence, a contraction of the covariant differential,
  and its frame formula `div V = ∑ᵢ εᵢ ⟨D_{Eᵢ} V, Eᵢ⟩`.
-/

/-!
## A. The codifferential of differential forms on a pseudo-inner product space
-/

@[expose] public section

open Filter Set Module PseudoInnerProductSpace
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoInnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

namespace ContinuousAlternatingMap

/-- The metric contraction `g^{ab} ι_{eₐ} f(e_b)` of the interior products of a linear map `f` into
`(n+1)`-forms: the contraction of `(v, u) ↦ ι_u (f v)`. -/
def traceCurryLeft (f : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) : E [⋀^Fin n]→L[ℝ] F :=
  metricContractionCLM ℝ E (E [⋀^Fin n]→L[ℝ] F)
    ((curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := n)).toContinuousLinearMap ∘L f)

/-- `traceCurryLeft` in a basis `bᵢ` and its metric dual basis `bⁱ`: `∑ᵢ ι_{bⁱ} f(bᵢ)`. -/
lemma traceCurryLeft_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (f : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) :
    traceCurryLeft f =
      ∑ i, (f (b i)).curryLeft (metricForm.dualBasis toBilinForm_nondegenerate b i) := by
  rw [traceCurryLeft, metricContractionCLM_eq_sum b]
  rfl

/-- `traceCurryLeft` in a basis `bᵢ` and its metric dual basis `bⁱ`, in the other order:
`∑ᵢ ι_{bᵢ} f(bⁱ)`. -/
lemma traceCurryLeft_eq_sum_dualBasis_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) (f : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) :
    traceCurryLeft f =
      ∑ i, (f (metricForm.dualBasis toBilinForm_nondegenerate b i)).curryLeft (b i) := by
  rw [traceCurryLeft, metricContractionCLM_apply, metricContraction_eq_sum_dualBasis_left b]
  rfl

/-- `traceCurryLeft` in an orthogonal basis: `∑ᵢ ⟪bᵢ, bᵢ⟫⁻¹ ι_{bᵢ} f(bᵢ)`. -/
lemma traceCurryLeft_eq_sum_of_isOrthoᵢ {ι : Type*} [Fintype ι] {b : Basis ι ℝ E}
    (hb : metricForm.IsOrthoᵢ b) (f : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) :
    traceCurryLeft f = ∑ i, (pseudoInner ℝ (b i) (b i))⁻¹ • (f (b i)).curryLeft (b i) := by
  rw [traceCurryLeft, metricContractionCLM_apply, metricContraction_eq_sum_of_isOrthoᵢ hb]
  rfl

/-- `traceCurryLeft` in a pseudo-orthonormal basis: `∑ᵢ εᵢ ι_{bᵢ} f(bᵢ)` with `εᵢ = ⟪bᵢ, bᵢ⟫`. -/
lemma traceCurryLeft_eq_sum_of_isOrthoᵢ_of_abs_eq_one {ι : Type*} [Fintype ι] {b : Basis ι ℝ E}
    (hb : metricForm.IsOrthoᵢ b) (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1)
    (f : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) :
    traceCurryLeft f = ∑ i, pseudoInner ℝ (b i) (b i) • (f (b i)).curryLeft (b i) := by
  rw [traceCurryLeft, metricContractionCLM_apply,
    metricContraction_eq_sum_of_isOrthoᵢ_of_abs_eq_one hb hn]
  rfl

@[simp]
lemma traceCurryLeft_zero : traceCurryLeft (0 : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) = 0 := by
  rw [traceCurryLeft, ContinuousLinearMap.comp_zero]
  exact (metricContractionCLM ℝ E (E [⋀^Fin n]→L[ℝ] F)).map_zero

lemma traceCurryLeft_add (f g : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) :
    traceCurryLeft (f + g) = traceCurryLeft f + traceCurryLeft g := by
  simp only [traceCurryLeft, ContinuousLinearMap.comp_add, map_add]

lemma traceCurryLeft_smul {S : Type*} [Monoid S] [DistribMulAction S F] [SMulCommClass ℝ S F]
    [ContinuousConstSMul S F] (c : S) (f : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) :
    traceCurryLeft (c • f) = c • traceCurryLeft f := by
  ext v
  simp [traceCurryLeft_eq_sum (Module.finBasis ℝ E), Finset.smul_sum]

lemma traceCurryLeft_neg (f : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) :
    traceCurryLeft (-f) = -traceCurryLeft f := by
  rw [← neg_one_smul ℝ f, traceCurryLeft_smul, neg_one_smul]

lemma traceCurryLeft_sub (f g : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) :
    traceCurryLeft (f - g) = traceCurryLeft f - traceCurryLeft g := by
  rw [sub_eq_add_neg, traceCurryLeft_add, traceCurryLeft_neg, sub_eq_add_neg]

variable (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

variable (E F n) in
/-- `traceCurryLeft` as a continuous map, linear over the scalars `𝕜` of the values. -/
def traceCurryLeftCLM : (E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) →L[𝕜] E [⋀^Fin n]→L[ℝ] F where
  toFun := traceCurryLeft
  map_add' := traceCurryLeft_add
  map_smul' := traceCurryLeft_smul
  cont := (metricContractionCLM ℝ E (E [⋀^Fin n]→L[ℝ] F)).continuous.comp
    (ContinuousLinearMap.compL ℝ E _ _
      (curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := n)).toContinuousLinearMap).continuous

@[simp]
lemma traceCurryLeftCLM_apply (f : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) :
    traceCurryLeftCLM E F n 𝕜 f = traceCurryLeft f :=
  rfl

/-- `traceCurryLeft` of `traceCurryLeftCLM ∘ f` vanishes for a symmetric bilinear `f`: the
contraction pairs the antisymmetric `ι_u ι_v` with the symmetric `f(u, v)`. -/
lemma traceCurryLeft_traceCurryLeftCLM_comp_of_symmetric
    {f : E →L[ℝ] E →L[ℝ] E [⋀^Fin (n + 2)]→L[ℝ] F} (hf : ∀ u v, f u v = f v u) :
    traceCurryLeft (traceCurryLeftCLM E F (n + 1) ℝ ∘L f) = 0 := by
  set b := Module.finBasis ℝ E
  set d := metricForm.dualBasis (V := E) toBilinForm_nondegenerate b with hd
  set T : Fin (finrank ℝ E) → Fin (finrank ℝ E) → E [⋀^Fin n]→L[ℝ] F :=
    fun i j ↦ ((f (b i) (b j)).curryLeft (d j)).curryLeft (d i) with hT
  have hexp : traceCurryLeft (traceCurryLeftCLM E F (n + 1) ℝ ∘L f) = ∑ i, ∑ j, T i j := by
    rw [traceCurryLeft_eq_sum b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, traceCurryLeftCLM_apply, traceCurryLeft_eq_sum b]
    ext v
    simp only [hT, ← hd, curryLeft_apply_apply, ContinuousAlternatingMap.sum_apply]
  have hanti (i j : Fin (finrank ℝ E)) : T j i = -T i j := by
    simp only [hT]
    rw [hf (b j) (b i), curryLeft_curryLeft_swap]
  have hS : ∑ i, ∑ j, T i j = -∑ i, ∑ j, T i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hanti j i
  have h2 : (2 : ℝ) • ∑ i, ∑ j, T i j = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hS]
    exact add_neg_cancel _
  rw [hexp]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end ContinuousAlternatingMap

open ContinuousAlternatingMap

variable {ω ω₁ ω₂ : E → E [⋀^Fin (n + 1)]→L[ℝ] F} {s t : Set E} {x : E}

/-- The codifferential within a set: `δω(x) = -g^{ab} ι_{eₐ} (∂_{e_b} ω)(x)`, minus the metric
contraction of `(u, v) ↦ ι_u (Dω(x) v)` for the derivative within `s`. -/
def codifferentialWithin (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (s : Set E) (x : E) :
    E [⋀^Fin n]→L[ℝ] F :=
  -traceCurryLeft (fderivWithin ℝ ω s x)

/-- The codifferential `δω(x) = -g^{ab} ι_{eₐ} (∂_{e_b} ω)(x)` of a differential `(n+1)`-form:
minus the metric contraction of `(u, v) ↦ ι_u (Dω(x) v)`. It takes no frame and no orientation. -/
def codifferential (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) : E [⋀^Fin n]→L[ℝ] F :=
  -traceCurryLeft (fderiv ℝ ω x)

lemma codifferentialWithin_def :
    codifferentialWithin ω s x = -traceCurryLeft (fderivWithin ℝ ω s x) :=
  rfl

lemma codifferential_def : codifferential ω x = -traceCurryLeft (fderiv ℝ ω x) :=
  rfl

@[simp]
lemma codifferentialWithin_univ (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) :
    codifferentialWithin ω univ = codifferential ω := by
  ext1 x
  rw [codifferentialWithin, codifferential, fderivWithin_univ]

/-!
## B. The codifferential in a frame
-/

/-- The codifferential within a set in a basis `bᵢ` with metric dual basis `bⁱ`:
`δω = -∑ᵢ ι_{bⁱ} ∂_{bᵢ} ω`. -/
lemma codifferentialWithin_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    codifferentialWithin ω s x = -∑ i, (fderivWithin ℝ ω s x (b i)).curryLeft
      (metricForm.dualBasis toBilinForm_nondegenerate b i) := by
  rw [codifferentialWithin, traceCurryLeft_eq_sum b]

/-- The codifferential in a basis `bᵢ` with metric dual basis `bⁱ`: `δω = -∑ᵢ ι_{bⁱ} ∂_{bᵢ} ω`. -/
lemma codifferential_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    codifferential ω x = -∑ i, (fderiv ℝ ω x (b i)).curryLeft
      (metricForm.dualBasis toBilinForm_nondegenerate b i) := by
  rw [codifferential, traceCurryLeft_eq_sum b]

/-- The codifferential in a basis, with the metric dual basis differentiated:
`δω = -∑ᵢ ι_{bᵢ} ∂_{bⁱ} ω`. -/
lemma codifferential_eq_sum_dualBasis_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) :
    codifferential ω x = -∑ i,
      (fderiv ℝ ω x (metricForm.dualBasis toBilinForm_nondegenerate b i)).curryLeft (b i) := by
  rw [codifferential, traceCurryLeft_eq_sum_dualBasis_left b]

/-- The codifferential in an orthogonal basis: `δω = -∑ᵢ ⟪bᵢ, bᵢ⟫⁻¹ ι_{bᵢ} ∂_{bᵢ} ω`. -/
lemma codifferential_eq_sum_of_isOrthoᵢ {ι : Type*} [Fintype ι] {b : Basis ι ℝ E}
    (hb : metricForm.IsOrthoᵢ b) :
    codifferential ω x =
      -∑ i, (pseudoInner ℝ (b i) (b i))⁻¹ • (fderiv ℝ ω x (b i)).curryLeft (b i) := by
  rw [codifferential, traceCurryLeft_eq_sum_of_isOrthoᵢ hb]

/-- **Frame independence.** In every pseudo-orthonormal basis, `⟪bᵢ, bⱼ⟫ = 0` for `i ≠ j` and
`|⟪bᵢ, bᵢ⟫| = 1`, the codifferential is `δω = -∑ᵢ εᵢ ι_{bᵢ} ∂_{bᵢ} ω` with `εᵢ = ⟪bᵢ, bᵢ⟫`. -/
lemma codifferential_eq_sum_of_isOrthoᵢ_of_abs_eq_one {ι : Type*} [Fintype ι] {b : Basis ι ℝ E}
    (hb : metricForm.IsOrthoᵢ b) (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1) :
    codifferential ω x =
      -∑ i, pseudoInner ℝ (b i) (b i) • (fderiv ℝ ω x (b i)).curryLeft (b i) := by
  rw [codifferential, traceCurryLeft_eq_sum_of_isOrthoᵢ_of_abs_eq_one hb hn]

/-- **Frame independence, Lorentzian frame.** For a basis indexed by `Fin 1 ⊕ Fin d`, orthogonal,
with `⟪b₀, b₀⟫ = 1` and `⟪bⱼ, bⱼ⟫ = -1`: `δω = -ι_{b₀} ∂_{b₀} ω + ∑ⱼ ι_{bⱼ} ∂_{bⱼ} ω`. -/
lemma codifferential_eq_inl_add_sum_inr {d : ℕ} {b : Basis (Fin 1 ⊕ Fin d) ℝ E}
    (hb : metricForm.IsOrthoᵢ b) (h₀ : pseudoInner ℝ (b (.inl 0)) (b (.inl 0)) = 1)
    (hj : ∀ j, pseudoInner ℝ (b (.inr j)) (b (.inr j)) = -1) :
    codifferential ω x = -(fderiv ℝ ω x (b (.inl 0))).curryLeft (b (.inl 0)) +
      ∑ j, (fderiv ℝ ω x (b (.inr j))).curryLeft (b (.inr j)) := by
  have hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1 := by
    rintro (i | j)
    · rw [Subsingleton.elim i 0, h₀, abs_one]
    · rw [hj, abs_neg, abs_one]
  rw [codifferential_eq_sum_of_isOrthoᵢ_of_abs_eq_one hb hn, Fintype.sum_sum_type,
    Fin.sum_univ_one, h₀, one_smul, neg_add]
  simp only [hj, neg_smul, one_smul, Finset.sum_neg_distrib, neg_neg]

/-!
## C. The codifferential on model spaces
-/

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a Euclidean space every orthonormal basis computes the codifferential:
`δω = -∑ᵢ ι_{bᵢ} ∂_{bᵢ} ω`. -/
lemma codifferential_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (ω : V → V [⋀^Fin (n + 1)]→L[ℝ] F) (x : V) :
    codifferential ω x = -∑ i, (fderiv ℝ ω x (b i)).curryLeft (b i) := by
  have hb : metricForm.IsOrthoᵢ b.toBasis := LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ by
    rw [metricForm_apply, pseudoInner_eq_inner, OrthonormalBasis.coe_toBasis,
      b.orthonormal.inner_eq_zero hij]
  have hn (i : ι) : pseudoInner ℝ (b i) (b i) = 1 := by
    rw [pseudoInner_eq_inner, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  rw [codifferential_eq_sum_of_isOrthoᵢ_of_abs_eq_one hb fun i ↦ by
    rw [OrthonormalBasis.coe_toBasis, hn, abs_one]]
  simp only [OrthonormalBasis.coe_toBasis, hn, one_smul]

end InnerProductSpace

section Minkowski

attribute [local instance] PseudoInnerProductSpace.ofIndefiniteDiagonal

variable (p q : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- The standard frame of `ℝ^{p,q}` is orthogonal. -/
lemma isOrthoᵢ_basisFun_ofIndefiniteDiagonal :
    metricForm.IsOrthoᵢ (Pi.basisFun ℝ (p ⊕ q)) := LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ by
  rw [metricForm_apply, ofIndefiniteDiagonal_inner, Pi.basisFun_apply, Pi.basisFun_apply,
    Matrix.mulVec_single_one, single_dotProduct, one_mul]
  simp [LieAlgebra.Orthogonal.indefiniteDiagonal, hij]

/-- The standard frame of `ℝ^{p,q}` has `⟪eᵢ, eᵢ⟫ = 1` on `p` and `-1` on `q`. -/
lemma pseudoInner_basisFun_ofIndefiniteDiagonal (i : p ⊕ q) :
    pseudoInner ℝ (Pi.basisFun ℝ (p ⊕ q) i) (Pi.basisFun ℝ (p ⊕ q) i) =
      Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) i := by
  rw [ofIndefiniteDiagonal_inner, Pi.basisFun_apply, Matrix.mulVec_single_one, single_dotProduct,
    one_mul]
  rcases i with i | i <;> simp [LieAlgebra.Orthogonal.indefiniteDiagonal]

/-- The standard frame of `ℝ^{p,q}` is pseudo-orthonormal. -/
lemma abs_pseudoInner_basisFun_ofIndefiniteDiagonal (i : p ⊕ q) :
    |pseudoInner ℝ (Pi.basisFun ℝ (p ⊕ q) i) (Pi.basisFun ℝ (p ⊕ q) i)| = 1 := by
  rw [pseudoInner_basisFun_ofIndefiniteDiagonal]
  rcases i with i | i <;> simp

variable {p q}

/-- **The Minkowski codifferential.** On `ℝ^{1,d} = Fin 1 ⊕ Fin d → ℝ` with the metric
`diag(1, -1, …, -1)` and its standard frame `eₘ = Pi.single m 1`:
`δω = -ι_{e₀} ∂₀ ω + ∑ⱼ ι_{eⱼ} ∂ⱼ ω`. -/
lemma codifferential_minkowski {d : ℕ}
    (ω : (Fin 1 ⊕ Fin d → ℝ) → (Fin 1 ⊕ Fin d → ℝ) [⋀^Fin (n + 1)]→L[ℝ] F)
    (x : Fin 1 ⊕ Fin d → ℝ) :
    codifferential ω x =
      -(fderiv ℝ ω x (Pi.single (.inl 0) 1)).curryLeft (Pi.single (.inl 0) 1) +
        ∑ j, (fderiv ℝ ω x (Pi.single (.inr j) 1)).curryLeft (Pi.single (.inr j) 1) := by
  have h := codifferential_eq_inl_add_sum_inr (ω := ω) (x := x)
    (isOrthoᵢ_basisFun_ofIndefiniteDiagonal (Fin 1) (Fin d))
    (pseudoInner_basisFun_ofIndefiniteDiagonal _ _ _)
    fun j ↦ pseudoInner_basisFun_ofIndefiniteDiagonal _ _ _
  simpa only [Pi.basisFun_apply] using h

end Minkowski

/-!
## D. Algebra and congruence
-/

lemma codifferentialWithin_add (hsx : UniqueDiffWithinAt ℝ s x)
    (hω₁ : DifferentiableWithinAt ℝ ω₁ s x) (hω₂ : DifferentiableWithinAt ℝ ω₂ s x) :
    codifferentialWithin (ω₁ + ω₂) s x =
      codifferentialWithin ω₁ s x + codifferentialWithin ω₂ s x := by
  rw [codifferentialWithin, fderivWithin_add hsx hω₁ hω₂, traceCurryLeft_add, neg_add,
    codifferentialWithin, codifferentialWithin]

lemma codifferential_add (hω₁ : DifferentiableAt ℝ ω₁ x) (hω₂ : DifferentiableAt ℝ ω₂ x) :
    codifferential (ω₁ + ω₂) x = codifferential ω₁ x + codifferential ω₂ x := by
  rw [codifferential, fderiv_add hω₁ hω₂, traceCurryLeft_add, neg_add, codifferential,
    codifferential]

lemma codifferential_fun_add (hω₁ : DifferentiableAt ℝ ω₁ x) (hω₂ : DifferentiableAt ℝ ω₂ x) :
    codifferential (fun y ↦ ω₁ y + ω₂ y) x = codifferential ω₁ x + codifferential ω₂ x :=
  codifferential_add hω₁ hω₂

lemma codifferential_smul (c : ℝ) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) :
    codifferential (c • ω) x = c • codifferential ω x := by
  have h := fderiv_const_smul_field (𝕜 := ℝ) (f := ω) c
  rw [codifferential, h, Pi.smul_apply, traceCurryLeft_smul, codifferential, smul_neg]

lemma codifferentialWithin_smul (c : ℝ) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F)
    (hsx : UniqueDiffWithinAt ℝ s x) :
    codifferentialWithin (c • ω) s x = c • codifferentialWithin ω s x := by
  have h := fderivWithin_const_smul_field (𝕜 := ℝ) (f := ω) c hsx
  rw [codifferentialWithin, h, traceCurryLeft_smul, codifferentialWithin, smul_neg]

lemma codifferential_fun_smul (c : ℝ) (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) :
    codifferential (fun y ↦ c • ω y) x = c • codifferential ω x :=
  codifferential_smul c ω

lemma codifferential_neg (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) :
    codifferential (-ω) x = -codifferential ω x := by
  rw [codifferential, fderiv_neg, traceCurryLeft_neg, codifferential]

lemma codifferential_sub (hω₁ : DifferentiableAt ℝ ω₁ x) (hω₂ : DifferentiableAt ℝ ω₂ x) :
    codifferential (ω₁ - ω₂) x = codifferential ω₁ x - codifferential ω₂ x := by
  rw [codifferential, fderiv_sub hω₁ hω₂, traceCurryLeft_sub, codifferential, codifferential]
  abel

/-- A constant form is coclosed. -/
@[simp]
lemma codifferential_const (η : E [⋀^Fin (n + 1)]→L[ℝ] F) :
    codifferential (fun _ : E ↦ η) = 0 := by
  ext1 x
  rw [codifferential, fderiv_const_apply, traceCurryLeft_zero, neg_zero, Pi.zero_apply]

@[simp]
lemma codifferential_zero : codifferential (0 : E → E [⋀^Fin (n + 1)]→L[ℝ] F) = 0 :=
  codifferential_const 0

/-- A constant form is coclosed within any set. -/
@[simp]
lemma codifferentialWithin_const (η : E [⋀^Fin (n + 1)]→L[ℝ] F) (s : Set E) :
    codifferentialWithin (fun _ : E ↦ η) s = 0 := by
  ext1 x
  rw [codifferentialWithin, fderivWithin_const_apply, traceCurryLeft_zero, neg_zero,
    Pi.zero_apply]

@[simp]
lemma codifferentialWithin_zero (s : Set E) :
    codifferentialWithin (0 : E → E [⋀^Fin (n + 1)]→L[ℝ] F) s = 0 :=
  codifferentialWithin_const 0 s

lemma Filter.EventuallyEq.codifferentialWithin_eq (hs : ω₁ =ᶠ[𝓝[s] x] ω₂) (hx : ω₁ x = ω₂ x) :
    codifferentialWithin ω₁ s x = codifferentialWithin ω₂ s x := by
  rw [codifferentialWithin, codifferentialWithin, hs.fderivWithin_eq hx]

lemma Filter.EventuallyEq.codifferentialWithin_eq_of_mem (hs : ω₁ =ᶠ[𝓝[s] x] ω₂)
    (hx : x ∈ s) : codifferentialWithin ω₁ s x = codifferentialWithin ω₂ s x :=
  hs.codifferentialWithin_eq (hs.eq_of_nhdsWithin hx)

lemma Filter.EventuallyEq.codifferentialWithin_eq_of_insert
    (hs : ω₁ =ᶠ[𝓝[insert x s] x] ω₂) :
    codifferentialWithin ω₁ s x = codifferentialWithin ω₂ s x :=
  (hs.filter_mono (nhdsWithin_mono _ (subset_insert x s))).codifferentialWithin_eq
    (mem_of_mem_nhdsWithin (mem_insert x s) hs :)

lemma Filter.EventuallyEq.codifferentialWithin' (hs : ω₁ =ᶠ[𝓝[s] x] ω₂) (ht : t ⊆ s) :
    codifferentialWithin ω₁ t =ᶠ[𝓝[s] x] codifferentialWithin ω₂ t :=
  (eventually_eventually_nhdsWithin.2 hs).mp <| eventually_mem_nhdsWithin.mono fun _ hys hs ↦
    Filter.EventuallyEq.codifferentialWithin_eq (hs.filter_mono <| nhdsWithin_mono _ ht)
      (hs.self_of_nhdsWithin hys)

protected lemma Filter.EventuallyEq.codifferentialWithin (hs : ω₁ =ᶠ[𝓝[s] x] ω₂) :
    codifferentialWithin ω₁ s =ᶠ[𝓝[s] x] codifferentialWithin ω₂ s :=
  hs.codifferentialWithin' subset_rfl

lemma Filter.EventuallyEq.codifferentialWithin_eq_nhds (h : ω₁ =ᶠ[𝓝 x] ω₂) :
    codifferentialWithin ω₁ s x = codifferentialWithin ω₂ s x :=
  (h.filter_mono nhdsWithin_le_nhds).codifferentialWithin_eq h.self_of_nhds

lemma codifferentialWithin_congr (hs : EqOn ω₁ ω₂ s) (hx : ω₁ x = ω₂ x) :
    codifferentialWithin ω₁ s x = codifferentialWithin ω₂ s x :=
  (eventuallyEq_nhdsWithin_of_eqOn hs).codifferentialWithin_eq hx

lemma codifferentialWithin_congr' (hs : EqOn ω₁ ω₂ s) (hx : x ∈ s) :
    codifferentialWithin ω₁ s x = codifferentialWithin ω₂ s x :=
  codifferentialWithin_congr hs (hs hx)

lemma Filter.EventuallyEq.codifferential_eq (h : ω₁ =ᶠ[𝓝 x] ω₂) :
    codifferential ω₁ x = codifferential ω₂ x := by
  rw [codifferential, codifferential, h.fderiv_eq]

protected lemma Filter.EventuallyEq.codifferential (h : ω₁ =ᶠ[𝓝 x] ω₂) :
    codifferential ω₁ =ᶠ[𝓝 x] codifferential ω₂ :=
  h.eventuallyEq_nhds.mono fun _ h ↦ h.codifferential_eq

/-!
## E. Isometry covariance
-/

/-- **Isometry covariance**: the codifferential commutes with pullback by a linear isometry, in
every signature; on `ℝ^{1,d}` this is Lorentz covariance. The companion of Mathlib's
`extDeriv_pullback`. No regularity is assumed: pullback by `L` is a continuous linear equivalence,
so both sides are read through `fderiv`. -/
lemma codifferential_pullback_of_isometry {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [PseudoInnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] (L : E ≃L[ℝ] E')
    (hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v)
    (ω : E' → E' [⋀^Fin (n + 1)]→L[ℝ] F) :
    codifferential (fun y ↦ (ω (L y)).compContinuousLinearMap (L : E →L[ℝ] E')) x =
      (codifferential ω (L x)).compContinuousLinearMap (L : E →L[ℝ] E') := by
  set b := Module.finBasis ℝ E
  have heq : (fun y ↦ (ω (L y)).compContinuousLinearMap (L : E →L[ℝ] E')) =
      ⇑(L.symm.continuousAlternatingMapCongrLeft (ι := Fin (n + 1)) (F := F)) ∘ (ω ∘ ⇑L) :=
    rfl
  have hD : fderiv ℝ (fun y ↦ (ω (L y)).compContinuousLinearMap (L : E →L[ℝ] E')) x =
      compContinuousLinearMapCLM (ι := Fin (n + 1)) (F := F) (L : E →L[ℝ] E') ∘L
        (fderiv ℝ ω (L x) ∘L (L : E →L[ℝ] E')) := by
    rw [heq, ContinuousLinearEquiv.comp_fderiv, L.comp_right_fderiv]
    rfl
  rw [codifferential_eq_sum b, hD, codifferential_eq_sum (b.map L.toLinearEquiv),
    dualBasis_map_of_isometry L.toLinearEquiv hL]
  ext v
  simp [Basis.map_apply, compContinuousLinearMap_apply, Function.comp_def]

/-!
## F. `δ d` on functions
-/

/-- **`δ d` on functions** is minus the metric trace of the Hessian: for a function `f`, read as a
`0`-form, `δ(df) = -g^{ab} ∂ₐ ∂_b f`, in every signature. No regularity is assumed: both sides are
read through `fderiv`. -/
lemma codifferential_extDeriv_constOfIsEmpty (f : E → F) (x : E) :
    codifferential (extDeriv fun y ↦ constOfIsEmpty ℝ E (Fin 0) (f y)) x =
      -constOfIsEmpty ℝ E (Fin 0) (metricContraction (fderiv ℝ (fderiv ℝ f) x).toLinearMap₁₂) := by
  have hd : (extDeriv fun y ↦ constOfIsEmpty ℝ E (Fin 0) (f y)) =
      ⇑(ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (ι := Fin 1) 0) ∘ fderiv ℝ f :=
    funext fun y ↦ extDeriv_constOfIsEmpty f y
  rw [codifferential, hd, LinearIsometryEquiv.comp_fderiv,
    traceCurryLeft_eq_sum (Module.finBasis ℝ E), metricContraction_eq_sum (Module.finBasis ℝ E)]
  ext v
  simp

open Laplacian in
/-- **`δ d = -Δ` on functions** in a Euclidean space, with Mathlib's Laplacian. -/
lemma codifferential_extDeriv_constOfIsEmpty_eq_neg_laplacian {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (f : V → F) (x : V) :
    codifferential (extDeriv fun y ↦ constOfIsEmpty ℝ V (Fin 0) (f y)) x =
      -constOfIsEmpty ℝ V (Fin 0) (Δ f x) := by
  rw [codifferential_extDeriv_constOfIsEmpty,
    metricContraction_eq_sum_orthonormalBasis (stdOrthonormalBasis ℝ V),
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f) x]
  simp [iteratedFDeriv_two_apply]

/-!
## G. `δ ∘ δ = 0`
-/

/-- The derivative within `s` of `codifferentialWithin ω s` is `-traceCurryLeft` of the second
derivative within `s`, when the first derivative is differentiable. -/
lemma fderivWithin_codifferentialWithin
    (hω : DifferentiableWithinAt ℝ (fderivWithin ℝ ω s) s x) (hs : UniqueDiffWithinAt ℝ s x) :
    fderivWithin ℝ (codifferentialWithin ω s) s x =
      -(traceCurryLeftCLM E F n ℝ ∘L fderivWithin ℝ (fderivWithin ℝ ω s) s x) := by
  have h := (HasFDerivAt.comp_hasFDerivWithinAt (𝕜 := ℝ) (g := traceCurryLeftCLM E F n ℝ)
    (f := fderivWithin ℝ ω s) x (traceCurryLeftCLM E F n ℝ).hasFDerivAt hω.hasFDerivWithinAt).neg
  have heq : codifferentialWithin ω s =
      fun y ↦ -(⇑(traceCurryLeftCLM E F n ℝ) ∘ fderivWithin ℝ ω s) y :=
    rfl
  rw [heq]
  exact h.fderivWithin hs

/-- **`δ ∘ δ = 0` within a set**, at a point where `ω` is `C²` within `s`, under the hypotheses of
Mathlib's `extDerivWithin_extDerivWithin_apply`. -/
lemma codifferentialWithin_codifferentialWithin_apply
    {ω : E → E [⋀^Fin (n + 2)]→L[ℝ] F} {r : WithTop ℕ∞} (hω : ContDiffWithinAt ℝ r ω s x)
    (hr : 2 ≤ r) (hs : UniqueDiffOn ℝ s) (hx : x ∈ closure (interior s)) (h'x : x ∈ s) :
    codifferentialWithin (codifferentialWithin ω s) s x = 0 := by
  have hr' : minSmoothness ℝ 2 ≤ r := by rwa [minSmoothness_of_isRCLikeNormedField]
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ ω s) s x :=
    (hω.fderivWithin_right hs (le_minSmoothness.trans hr') h'x).differentiableWithinAt
      one_ne_zero
  rw [codifferentialWithin, fderivWithin_codifferentialWithin hd (hs x h'x), traceCurryLeft_neg,
    neg_neg]
  exact traceCurryLeft_traceCurryLeftCLM_comp_of_symmetric
    (hω.isSymmSndFDerivWithinAt hr' hs hx h'x)

/-- **`δ ∘ δ = 0` within a set**, on the points of `s` in the closure of its interior. -/
lemma codifferentialWithin_codifferentialWithin_eqOn {ω : E → E [⋀^Fin (n + 2)]→L[ℝ] F}
    {r : WithTop ℕ∞} (hω : ContDiffOn ℝ r ω s) (hr : 2 ≤ r) (hs : UniqueDiffOn ℝ s) :
    EqOn (codifferentialWithin (codifferentialWithin ω s) s) 0 (s ∩ closure (interior s)) := by
  rintro x ⟨h'x, hx⟩
  exact codifferentialWithin_codifferentialWithin_apply (hω.contDiffWithinAt h'x) hr hs hx h'x

/-- **`δ ∘ δ = 0`** at a point where `ω` is `C²`. -/
lemma codifferential_codifferential_apply {ω : E → E [⋀^Fin (n + 2)]→L[ℝ] F} {r : WithTop ℕ∞}
    (hω : ContDiffAt ℝ r ω x) (hr : 2 ≤ r) : codifferential (codifferential ω) x = 0 := by
  simp only [← codifferentialWithin_univ]
  exact codifferentialWithin_codifferentialWithin_apply hω.contDiffWithinAt hr uniqueDiffOn_univ
    (by simp) (mem_univ x)

/-- **`δ ∘ δ = 0`** for a `C²` form. -/
lemma codifferential_codifferential {ω : E → E [⋀^Fin (n + 2)]→L[ℝ] F} {r : WithTop ℕ∞}
    (hω : ContDiff ℝ r ω) (hr : 2 ≤ r) : codifferential (codifferential ω) = 0 :=
  funext fun _ ↦ codifferential_codifferential_apply hω.contDiffAt hr

/-!
## H. The codifferential is `±⋆d⋆`
-/

section HodgeStar

/-- **The Hodge star commutes with differentiation**: `D(⋆ ∘ ω) = ⋆ ∘ Dω`. No regularity is
assumed: `⋆` is invertible (`ContinuousAlternatingMap.hodgeStar_hodgeStar`). -/
lemma fderiv_hodgeStar_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (o : Orientation ℝ E (Fin (finrank ℝ E))) {k l : ℕ} (hkl : l + k = finrank ℝ E)
    (ω : G → E [⋀^Fin k]→L[ℝ] F) (x : G) :
    fderiv ℝ (fun y ↦ hodgeStar o hkl (ω y)) x = hodgeStar o hkl ∘L fderiv ℝ ω x := by
  exact (hodgeStarEquiv o hkl (F := F)).comp_fderiv (f := ω) (x := x)

/-- The Hodge star commutes with differentiation within a set at a point of unique
differentiability. -/
lemma fderivWithin_hodgeStar_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (o : Orientation ℝ E (Fin (finrank ℝ E))) {k l : ℕ} (hkl : l + k = finrank ℝ E)
    (ω : G → E [⋀^Fin k]→L[ℝ] F) {s : Set G} {x : G} (hs : UniqueDiffWithinAt ℝ s x) :
    fderivWithin ℝ (fun y ↦ hodgeStar o hkl (ω y)) s x =
      hodgeStar o hkl ∘L fderivWithin ℝ ω s x := by
  exact (hodgeStarEquiv o hkl (F := F)).comp_fderivWithin (f := ω) hs

/-- **`⋆d⋆` at a point**: for a linear map `L` into `(n+1)`-forms, the Hodge dual of the
alternatization of `⋆ ∘ L` is `(-1)^(p(n+2)+s)` times the metric contraction
`g^{ab} ι_{eₐ} L(e_b)` (`traceCurryLeft`), `s` the index. It is `ι_v ⋆ = (-1)^p ⋆(v♭ ∧ ·)`
(`ContinuousAlternatingMap.curryLeft_hodgeStar`) summed over a basis, with `⋆⋆` undone. -/
lemma hodgeStar_alternatizeUncurryFin_hodgeStar_comp (o : Orientation ℝ E (Fin (finrank ℝ E)))
    {n p : ℕ} (h₁ : p + (n + 1) = finrank ℝ E)
    (L : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) :
    hodgeStar o (l := n) (by omega) (alternatizeUncurryFin (hodgeStar o h₁ ∘L L)) =
      (-1 : ℝ) ^ (p * (n + 2) + index E) • traceCurryLeft L := by
  set b := Module.finBasis ℝ E
  set d := metricForm.dualBasis (V := E) toBilinForm_nondegenerate b with hd
  have h₂ : n + (p + 1) = finrank ℝ E := by omega
  have h₃ : n + 1 + p = finrank ℝ E := by omega
  have hcoord (i : Fin (finrank ℝ E)) (u : E) : flatEquiv ℝ E (d i) u = b.repr u i := by
    have h : ((flatEquiv ℝ E (d i) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) = b.coord i := b.ext fun j ↦ by
      rw [ContinuousLinearMap.coe_coe, flatEquiv_apply, ← metricForm_apply, hd,
        LinearMap.BilinForm.apply_dualBasis_left, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply]
    exact LinearMap.congr_fun h u
  have hL : hodgeStar o h₁ ∘L L =
      ∑ i, (flatEquiv ℝ E (d i)).smulRight (hodgeStar o h₁ (L (b i))) := by
    ext1 u
    rw [ContinuousLinearMap.comp_apply, _root_.sum_apply]
    conv_lhs => rw [← b.sum_repr u, _root_.map_sum, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, ContinuousLinearMap.smulRight_apply, hcoord]
  have hterm (i : Fin (finrank ℝ E)) : hodgeStar o h₂ (alternatizeUncurryFin
      ((flatEquiv ℝ E (d i)).smulRight (hodgeStar o h₁ (L (b i))))) =
        (-1 : ℝ) ^ p • (-1 : ℝ) ^ ((n + 1) * p + index E) • (L (b i)).curryLeft (d i) := by
    have h := curryLeft_hodgeStar o h₃ (hodgeStar o h₁ (L (b i))) (d i)
    rw [hodgeStar_hodgeStar o h₁, curryLeft_smul, _root_.smul_apply] at h
    rw [h, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  rw [hL, ← alternatizeUncurryFinCLM_apply, _root_.map_sum, _root_.map_sum, traceCurryLeft_eq_sum b,
    ← hd,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alternatizeUncurryFinCLM_apply, hterm, smul_smul, ← pow_add,
    (by ring : p + ((n + 1) * p + index E) = p * (n + 2) + index E)]

/-- **The codifferential is `±⋆d⋆`**, in every signature: for an `(n+1)`-form `ω` on an oriented
space of dimension `m = p + n + 1` and index `s`,
`δω = (-1)^(m(n+2)+1+s) ⋆d⋆ω`. No regularity is assumed: both sides are read through `fderiv`.
The sign is the Riemannian `(-1)^(m(n+2)+1)` (for `n + 1`-forms) times `(-1)^s`. -/
lemma codifferential_eq_hodgeStar_extDeriv_hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E)))
    {n p : ℕ} (h₁ : p + (n + 1) = finrank ℝ E)
    (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) :
    codifferential ω x = (-1 : ℝ) ^ (finrank ℝ E * (n + 2) + 1 + index E) •
      hodgeStar o (l := n) (by omega) (extDeriv (fun y ↦ hodgeStar o h₁ (ω y)) x) := by
  have hodd : Odd (finrank ℝ E * (n + 2) + 1 + index E + (p * (n + 2) + index E)) := by
    rw [← h₁, (by ring : (p + (n + 1)) * (n + 2) + 1 + index E + (p * (n + 2) + index E) =
      (n + 1) * (n + 1 + 1) + 1 + 2 * (p * (n + 2) + index E))]
    exact (Nat.even_mul_succ_self (n + 1)).add_one.add_even (even_two_mul _)
  rw [extDeriv, fderiv_hodgeStar_comp, hodgeStar_alternatizeUncurryFin_hodgeStar_comp o h₁,
    smul_smul, ← pow_add, hodd.neg_one_pow, neg_one_smul, codifferential_def]

/-- **The codifferential within a set is `±⋆d⋆`**, at a point of unique differentiability. -/
lemma codifferentialWithin_eq_hodgeStar_extDerivWithin_hodgeStar
    (o : Orientation ℝ E (Fin (finrank ℝ E))) {n p : ℕ} (h₁ : p + (n + 1) = finrank ℝ E)
    (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) {s : Set E} {x : E}
    (hs : UniqueDiffWithinAt ℝ s x) :
    codifferentialWithin ω s x = (-1 : ℝ) ^ (finrank ℝ E * (n + 2) + 1 + index E) •
      hodgeStar o (l := n) (by omega) (extDerivWithin (fun y ↦ hodgeStar o h₁ (ω y)) s x) := by
  have hodd : Odd (finrank ℝ E * (n + 2) + 1 + index E + (p * (n + 2) + index E)) := by
    rw [← h₁, (by ring : (p + (n + 1)) * (n + 2) + 1 + index E + (p * (n + 2) + index E) =
      (n + 1) * (n + 1 + 1) + 1 + 2 * (p * (n + 2) + index E))]
    exact (Nat.even_mul_succ_self (n + 1)).add_one.add_even (even_two_mul _)
  rw [extDerivWithin, fderivWithin_hodgeStar_comp o h₁ ω hs,
    hodgeStar_alternatizeUncurryFin_hodgeStar_comp o h₁, smul_smul, ← pow_add,
    hodd.neg_one_pow, neg_one_smul, codifferentialWithin_def]

end HodgeStar
