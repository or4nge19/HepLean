/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Normed.Module.Completion
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.DifferentialForm.Codifferential
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricPairing

/-!
# The exterior derivative and the codifferential of Schwartz forms

Schwartz `n`-forms on a finite-dimensional real space `E` with values in `F` are Schwartz maps
`u : 𝓢(E, E [⋀^Fin n]→L[ℝ] F)`.

## i. Overview

The exterior derivative `SchwartzMap.extDerivCLM 𝕜` and, on a
pseudo-inner product space of any signature, the codifferential `SchwartzMap.codifferentialCLM 𝕜`
are continuous maps between them, linear over the scalars `𝕜` of the values, built from Mathlib's
`SchwartzMap.fderivCLM` and `SchwartzMap.postcompCLM`; pointwise they are Mathlib's `extDeriv` and
the frame-free `codifferential` (`extDerivCLM_apply`, `codifferentialCLM_apply`).

With the pairing of forms induced by the metric and any continuous bilinear pairing `B` of the
values (`ContinuousAlternatingMap.metricPairing`), `δ` is the formal adjoint of `d` for every
additive Haar measure (`integral_metricPairing_extDeriv_eq`):
`∫ ⟪dα, β⟫ dμ = ∫ ⟪α, δβ⟫ dμ`. Its content needs a complete target `H`, since Mathlib's Bochner
integral is `0` otherwise; like Mathlib's integration by parts, the statement omits the hypothesis.
For an incomplete `H`, `integral_metricPairing_extDeriv_eq_completion` states the same identity
with both integrals taken in the completion of `H`.

* `SchwartzMap.extDerivCLM 𝕜`: `d` on Schwartz forms.
* `SchwartzMap.codifferentialCLM 𝕜`: `δ` on Schwartz forms.

**Implementation notes**

Beats lgt's `SchwartzMap.formCodifferential e s` (a frame sum with free weights, with
integration by parts left unstated there) by a frame-free operator whose adjointness is proved
for every signature, every pairing of the values and every additive Haar measure. The sign is
forced: `+∑ᵢ εᵢ ι_{bᵢ} ∂_{bᵢ}` fails the adjoint relation
(`Counterexample.Codifferential.not_integral_metricPairing_extDeriv_eq_neg_codifferential` in
`tests/Counterexamples`).

## ii. Key results

* `SchwartzMap.integral_metricPairing_extDeriv_eq`: formal adjointness for any pairing `B` of the
  values and any additive Haar measure; `integral_metricPairing_extDeriv_eq_completion` takes the
  integrals in the completion of the target; `integral_metricPairing_extDeriv_eq_inner` (values in
  a real inner product space, e.g. a Lie algebra with an invariant inner product) and
  `integral_metricPairing_extDeriv_eq_conj_mul` (complex values, Hermitian product) are its
  instances.
* `SchwartzMap.codifferentialCLM_apply_eq_sum_of_isOrthoᵢ_of_abs_eq_one`: frame independence,
  `δu = -∑ᵢ εᵢ ι_{bᵢ} ∂_{bᵢ} u` in every pseudo-orthonormal basis, with the weights cast to `𝕜`.
* `SchwartzMap.codifferentialCLM_codifferentialCLM`, `extDerivCLM_extDerivCLM`: `δ² = 0`, `d² = 0`.

## iii. Table of contents

- A. The exterior derivative and the codifferential of Schwartz forms
- B. Formal adjointness

## iv. References

* `Mathlib.Analysis.Distribution.SchwartzSpace.Deriv`
* `Mathlib.Analysis.Normed.Module.Completion`
-/

/-!
## A. The exterior derivative and the codifferential of Schwartz forms
-/

@[expose] public section

open MeasureTheory Module PseudoInnerProductSpace ContinuousAlternatingMap LineDeriv

noncomputable section

namespace SchwartzMap

variable {𝕜 E F G H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- Directional derivatives commute with postcomposition by a continuous linear map. -/
lemma lineDerivOp_postcompCLM [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] (L : F →L[𝕜] G)
    (u : 𝓢(E, F)) (v : E) : ∂_{v} (postcompCLM L u) = postcompCLM L (∂_{v} u) := by
  ext x
  have h : HasFDerivAt (postcompCLM L u) ((L.restrictScalars ℝ) ∘L fderiv ℝ u x) x :=
    (L.restrictScalars ℝ).hasFDerivAt.comp x (u.hasFDerivAt x)
  rw [lineDerivOp_apply_eq_fderiv, h.fderiv, postcompCLM_apply, lineDerivOp_apply_eq_fderiv]
  rfl

section ExtDeriv

variable [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

variable (𝕜) in
/-- The exterior derivative of Schwartz forms, `u ↦ du`, linear over the scalars `𝕜` of the
values. -/
def extDerivCLM : 𝓢(E, E [⋀^Fin n]→L[ℝ] F) →L[𝕜] 𝓢(E, E [⋀^Fin (n + 1)]→L[ℝ] F) :=
  postcompCLM
    ({ toFun := alternatizeUncurryFin
       map_add' := alternatizeUncurryFin_add
       map_smul' := alternatizeUncurryFin_smul
       cont := (alternatizeUncurryFinCLM ℝ E F).continuous } :
      (E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) →L[𝕜] E [⋀^Fin (n + 1)]→L[ℝ] F) ∘L
    fderivCLM 𝕜 E (E [⋀^Fin n]→L[ℝ] F)

@[simp]
lemma extDerivCLM_apply (u : 𝓢(E, E [⋀^Fin n]→L[ℝ] F)) (x : E) :
    extDerivCLM 𝕜 u x = extDeriv (⇑u) x :=
  rfl

/-- `d ∘ d = 0` on Schwartz forms. -/
@[simp]
lemma extDerivCLM_extDerivCLM (u : 𝓢(E, E [⋀^Fin n]→L[ℝ] F)) :
    extDerivCLM 𝕜 (extDerivCLM 𝕜 u) = 0 := by
  ext x : 1
  rw [extDerivCLM_apply, zero_apply]
  exact extDeriv_extDeriv_apply (u.smooth ⊤).contDiffAt (by simp)

end ExtDeriv

variable [PseudoInnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Codifferential

variable [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

variable (𝕜) in
/-- The codifferential of Schwartz forms, `u ↦ δu`, linear over the scalars `𝕜` of the values. -/
def codifferentialCLM : 𝓢(E, E [⋀^Fin (n + 1)]→L[ℝ] F) →L[𝕜] 𝓢(E, E [⋀^Fin n]→L[ℝ] F) :=
  -(postcompCLM (traceCurryLeftCLM E F n 𝕜) ∘L fderivCLM 𝕜 E (E [⋀^Fin (n + 1)]→L[ℝ] F))

@[simp]
lemma codifferentialCLM_apply (u : 𝓢(E, E [⋀^Fin (n + 1)]→L[ℝ] F)) (x : E) :
    codifferentialCLM 𝕜 u x = codifferential (⇑u) x :=
  rfl

/-- **Frame independence** on Schwartz forms: in every pseudo-orthonormal basis,
`δu = -∑ᵢ εᵢ ι_{bᵢ} ∂_{bᵢ} u` with `εᵢ = ⟪bᵢ, bᵢ⟫` cast to the scalars `𝕜`. -/
lemma codifferentialCLM_apply_eq_sum_of_isOrthoᵢ_of_abs_eq_one [IsScalarTower ℝ 𝕜 F]
    {ι : Type*} [Fintype ι] {b : Basis ι ℝ E} (hb : metricForm.IsOrthoᵢ b)
    (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1) (u : 𝓢(E, E [⋀^Fin (n + 1)]→L[ℝ] F)) (x : E) :
    codifferentialCLM 𝕜 u x =
      -∑ i, (pseudoInner ℝ (b i) (b i) : 𝕜) • (fderiv ℝ u x (b i)).curryLeft (b i) := by
  rw [codifferentialCLM_apply, codifferential_eq_sum_of_isOrthoᵢ_of_abs_eq_one hb hn]
  simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- `δ ∘ δ = 0` on Schwartz forms. -/
@[simp]
lemma codifferentialCLM_codifferentialCLM (u : 𝓢(E, E [⋀^Fin (n + 2)]→L[ℝ] F)) :
    codifferentialCLM 𝕜 (codifferentialCLM 𝕜 u) = 0 := by
  ext x : 1
  rw [codifferentialCLM_apply, zero_apply]
  exact codifferential_codifferential_apply (u.smooth ⊤).contDiffAt (by simp)

end Codifferential

/-!
## B. Formal adjointness
-/

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Formal adjointness of `d` and `δ`**: for Schwartz forms `α` of degree `n` and `β` of degree
`n + 1`, any continuous bilinear pairing `B` of the values, and any additive Haar measure `μ`,
`∫ ⟪dα, β⟫ dμ = ∫ ⟪α, δβ⟫ dμ` for the pairing `ContinuousAlternatingMap.metricPairing B`
induced by the metric. The content needs `[CompleteSpace H]`: otherwise both Bochner integrals are
`0` (`MeasureTheory.integral_of_not_completeSpace`). As in Mathlib's
`integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable`, the statement omits it; see
`integral_metricPairing_extDeriv_eq_completion` for the substantive form at an incomplete target. -/
lemma integral_metricPairing_extDeriv_eq (B : F →L[ℝ] G →L[ℝ] H)
    (α : 𝓢(E, E [⋀^Fin n]→L[ℝ] F)) (β : 𝓢(E, E [⋀^Fin (n + 1)]→L[ℝ] G)) :
    ∫ x, metricPairing B (n + 1) (extDeriv (⇑α) x) (β x) ∂μ =
      ∫ x, metricPairing B n (α x) (codifferential (⇑β) x) ∂μ := by
  set b := Module.finBasis ℝ E
  set d := metricForm.dualBasis (V := E) toBilinForm_nondegenerate b with hd
  let ι (i : Fin (finrank ℝ E)) : (E [⋀^Fin (n + 1)]→L[ℝ] G) →L[ℝ] E [⋀^Fin n]→L[ℝ] G :=
    ContinuousLinearMap.apply ℝ (E [⋀^Fin n]→L[ℝ] G) (d i) ∘L
      (curryLeftLI (𝕜 := ℝ) (E := E) (F := G) (n := n)).toContinuousLinearMap
  have hι (i : Fin (finrank ℝ E)) (γ : E [⋀^Fin (n + 1)]→L[ℝ] G) : ι i γ = γ.curryLeft (d i) :=
    rfl
  have hL (x : E) : metricPairing B (n + 1) (extDeriv (⇑α) x) (β x) =
      ∑ i, metricPairing B n ((∂_{b i} α) x) (postcompCLM (ι i) β x) := by
    rw [extDeriv, metricPairing_alternatizeUncurryFin_eq_sum B b, ← hd]
    simp only [lineDerivOp_apply_eq_fderiv, postcompCLM_apply, hι]
  have hR (x : E) : metricPairing B n (α x) (codifferential (⇑β) x) =
      -∑ i, metricPairing B n (α x) ((∂_{b i} (postcompCLM (ι i) β)) x) := by
    rw [codifferential_eq_sum b, ← hd, map_neg, _root_.map_sum]
    simp only [lineDerivOp_postcompCLM, postcompCLM_apply, lineDerivOp_apply_eq_fderiv, hι]
  have hint (f : 𝓢(E, E [⋀^Fin n]→L[ℝ] F)) (g : 𝓢(E, E [⋀^Fin n]→L[ℝ] G)) :
      Integrable (fun x ↦ metricPairing B n (f x) (g x)) μ :=
    (bilinLeftCLM (metricPairing B n) g.hasTemperateGrowth f).integrable
  simp only [hL, hR]
  rw [integral_neg, integral_finsetSum _ fun i _ ↦ hint _ _,
    integral_finsetSum _ fun i _ ↦ hint _ _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_bilinear_lineDerivOp_right_eq_neg_left, neg_neg]

open UniformSpace in
/-- Formal adjointness for arbitrary normed pairing targets, embedding the integrands in the
completion before taking their Bochner integrals. -/
lemma integral_metricPairing_extDeriv_eq_completion (B : F →L[ℝ] G →L[ℝ] H)
    (α : 𝓢(E, E [⋀^Fin n]→L[ℝ] F)) (β : 𝓢(E, E [⋀^Fin (n + 1)]→L[ℝ] G)) :
    ∫ x, (metricPairing B (n + 1) (extDeriv (⇑α) x) (β x) : Completion H) ∂μ =
      ∫ x, (metricPairing B n (α x) (codifferential (⇑β) x) : Completion H) ∂μ := by
  simpa only [metricPairing_compL, Completion.coe_toComplL] using
    integral_metricPairing_extDeriv_eq (μ := μ)
      (ContinuousLinearMap.compL ℝ G H (Completion H) Completion.toComplL ∘L B) α β

/-- Formal adjointness for forms with values in a real inner product space, such as a Lie algebra
with an invariant inner product: `∫ ⟪dα, β⟫ = ∫ ⟪α, δβ⟫` for the inner product of the values. -/
lemma integral_metricPairing_extDeriv_eq_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (α : 𝓢(E, E [⋀^Fin n]→L[ℝ] V)) (β : 𝓢(E, E [⋀^Fin (n + 1)]→L[ℝ] V)) :
    ∫ x, metricPairing (innerSL ℝ) (n + 1) (extDeriv (⇑α) x) (β x) ∂μ =
      ∫ x, metricPairing (innerSL ℝ) n (α x) (codifferential (⇑β) x) ∂μ :=
  integral_metricPairing_extDeriv_eq (innerSL ℝ) α β

/-- Formal adjointness for complex (or `RCLike`) forms with the Hermitian product of the values,
`(a, b) ↦ conj a * b`, which is real-bilinear: `∫ ⟪dα, β⟫ = ∫ ⟪α, δβ⟫`. -/
lemma integral_metricPairing_extDeriv_eq_conj_mul (α : 𝓢(E, E [⋀^Fin n]→L[ℝ] 𝕜))
    (β : 𝓢(E, E [⋀^Fin (n + 1)]→L[ℝ] 𝕜)) :
    ∫ x, metricPairing (ContinuousLinearMap.mul ℝ 𝕜 ∘L
        (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap) (n + 1) (extDeriv (⇑α) x) (β x) ∂μ =
      ∫ x, metricPairing (ContinuousLinearMap.mul ℝ 𝕜 ∘L
        (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap) n (α x) (codifferential (⇑β) x) ∂μ :=
  integral_metricPairing_extDeriv_eq _ α β

end SchwartzMap
