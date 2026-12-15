/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Alternating.TriangularTruncation
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Bases.Discrete
public import PhyslibAlpha.Mathematics.ForMathlib.RingTheory.LaurentSeries

/-!
# Analytic alternating precomposition over ultrametric fields

Alternating precomposition `Φ f = compContinuousLinearMapCLM f` is `C^m` for every `m ≤ ∞` over
every nontrivially normed field, and `C^ω` as soon as the alternatization on one of the two spaces
has a bounded linear section
(`ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_of_section`). Over `ℝ` and `ℂ` the
section is `θ / (card ι)!`, which does not exist in characteristic `p ≤ card ι`; Bourbaki,
*Variétés* 7.8, leaves this case open.

## i. Overview

The triangular truncation gives `C^ω` whenever one of the two spaces has a bounded unconditional
basis and the value space `G` is complete ultrametric. This file supplies such a basis in three
situations, each with no restriction on the characteristic, and in a *target* and a *source* form
according to which space carries it; the other space is arbitrary, and nothing is assumed
complete, finite-dimensional or of finite rank. Over the Laurent series field `K⸨X⸩` of
characteristic `p` all hypotheses are discharged, so alternating precomposition into any complete
ultrametric `G` is analytic although `(card ι)!` vanishes in the field.

## ii. Key results

* `ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_of_countable_dense_span_target`:
  `𝕜` complete and the space ultrametric with a countable set of dense span (non-archimedean
  Gram–Schmidt), and its source form.
* `ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_of_separableSpace_target`: a
  separable ultrametric space, and its source form.
* `ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_of_norm_mem_zpow_target`: `𝕜`
  complete and discretely valued, with no countability (Serre), and its source form.
* `contDiff_omega_compContinuousLinearMapCLM_laurentSeries`: the Laurent series case.

## iii. Table of contents

- A. Spaces of countable type
- B. Discretely valued fields
- C. The closed case: Laurent series in characteristic `p`

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 7.8.
-/

@[expose] public section

open scoped ContDiff NNReal Nat

namespace ContinuousAlternatingMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [IsUltrametricDist G] [CompleteSpace G]
  {m : ℕ∞ω}

/-!
## A. Spaces of countable type
-/

section CountableType

variable [CompleteSpace 𝕜]

/-- Target of countable type. If `F` is ultrametric with a countable set of dense span over a
complete `𝕜`, alternating precomposition is `C^m` for every `m`, `ω` included, and every source
`E`. No characteristic, dimension or completeness hypothesis on `F`. -/
lemma contDiff_compContinuousLinearMapCLM_of_countable_dense_span_target [IsUltrametricDist F]
    {S : Set F} (hS : S.Countable) (hd : Dense (Submodule.span 𝕜 S : Set F)) :
    ContDiff 𝕜 m fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) := by
  obtain ⟨_, b, -, hb⟩ := exists_unconditionalSchauderBasis_of_countable_dense_span
    (𝕜 := 𝕜) (X := F) (t := 2⁻¹) (by norm_num) (by norm_num) hS hd
  exact contDiff_compContinuousLinearMapCLM_of_unconditionalBasis_target (C := 2) b
    (by simpa using hb)

/-- Source of countable type. The same hypothesis on `E` instead, for every target `F`. -/
lemma contDiff_compContinuousLinearMapCLM_of_countable_dense_span_source [IsUltrametricDist E]
    {S : Set E} (hS : S.Countable) (hd : Dense (Submodule.span 𝕜 S : Set E)) :
    ContDiff 𝕜 m fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) := by
  obtain ⟨_, b, -, hb⟩ := exists_unconditionalSchauderBasis_of_countable_dense_span
    (𝕜 := 𝕜) (X := E) (t := 2⁻¹) (by norm_num) (by norm_num) hS hd
  exact contDiff_compContinuousLinearMapCLM_of_unconditionalBasis_source (C := 2) b
    (by simpa using hb)

/-- Separable target. A separable ultrametric `F` over a complete `𝕜`. -/
lemma contDiff_compContinuousLinearMapCLM_of_separableSpace_target [IsUltrametricDist F]
    [TopologicalSpace.SeparableSpace F] :
    ContDiff 𝕜 m fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) := by
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense F
  exact contDiff_compContinuousLinearMapCLM_of_countable_dense_span_target hS
    (hd.mono Submodule.subset_span)

/-- Separable source. A separable ultrametric `E` over a complete `𝕜`. -/
lemma contDiff_compContinuousLinearMapCLM_of_separableSpace_source [IsUltrametricDist E]
    [TopologicalSpace.SeparableSpace E] :
    ContDiff 𝕜 m fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) := by
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense E
  exact contDiff_compContinuousLinearMapCLM_of_countable_dense_span_source hS
    (hd.mono Submodule.subset_span)

end CountableType

/-!
## B. Discretely valued fields

Serre's theorem removes every countability hypothesis: over a complete field whose nonzero norms
are the integer powers of a fixed `ρ > 1`, *every* ultrametric normed space has a bounded
unconditional basis.
-/

section Discrete

variable [CompleteSpace 𝕜] {ρ : ℝ}

/-- Discretely valued `𝕜`, target side. `𝕜` complete with `‖𝕜ˣ‖ ⊆ ρ ^ ℤ` and `F` ultrametric
make alternating precomposition `C^m` for every `m`, `ω` included, and every source `E`: no
countability, no completeness of `F`, no hypothesis on the characteristic. -/
lemma contDiff_compContinuousLinearMapCLM_of_norm_mem_zpow_target [IsUltrametricDist F]
    (hρ : 1 < ρ) (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) :
    ContDiff 𝕜 m fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) := by
  obtain ⟨_, b, hb⟩ := exists_unconditionalSchauderBasis_of_norm_mem_zpow_of_one_lt
    (𝕜 := 𝕜) (X := F) (C := 2) hρ (by norm_num) hdisc
  exact contDiff_compContinuousLinearMapCLM_of_unconditionalBasis_target (C := 2) b
    (by simpa using hb)

/-- Discretely valued `𝕜`, source side. The same hypothesis on `E` instead. -/
lemma contDiff_compContinuousLinearMapCLM_of_norm_mem_zpow_source [IsUltrametricDist E]
    (hρ : 1 < ρ) (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) :
    ContDiff 𝕜 m fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) := by
  obtain ⟨_, b, hb⟩ := exists_unconditionalSchauderBasis_of_norm_mem_zpow_of_one_lt
    (𝕜 := 𝕜) (X := E) (C := 2) hρ (by norm_num) hdisc
  exact contDiff_compContinuousLinearMapCLM_of_unconditionalBasis_source (C := 2) b
    (by simpa using hb)

end Discrete

end ContinuousAlternatingMap

/-!
## C. The closed case: Laurent series in characteristic `p`
-/

open LaurentSeries ContinuousAlternatingMap in
/-- Bourbaki 7.8 in characteristic `p`, with nothing left to supply. Let `K` have
characteristic `p` and give `K⸨X⸩` its `X`-adic norm in any base `e > 1`. Then `(card ι)!` is zero
in `K⸨X⸩` as soon as `p ≤ card ι`, so the classical section `θ / (card ι)!` of the alternatization
does not exist; and alternating precomposition is still analytic, for every normed `E`, every
ultrametric `F` and every complete ultrametric `G` over that field.

Feeding it to `ContMDiffVectorBundle.continuousAlternatingMap_of_contDiff` makes the alternating
Hom-bundle, hence `DifferentialForm`, `C^ω` over `K⸨X⸩` on an ultrametric model fibre with a
complete ultrametric value fibre. -/
lemma contDiff_omega_compContinuousLinearMapCLM_laurentSeries {K : Type*} [Field K] {p : ℕ}
    [CharP K p] (hp : 0 < p) {e : ℝ≥0} (he : 1 < e) {ι : Type*} [Fintype ι]
    (hpι : p ≤ Fintype.card ι) :
    letI := LaurentSeries.nontriviallyNormedField K he
    ((Fintype.card ι)! : K⸨X⸩) = 0 ∧
    ∀ {E F G : Type*} [NormedAddCommGroup E] [NormedSpace K⸨X⸩ E]
      [NormedAddCommGroup F] [NormedSpace K⸨X⸩ F] [IsUltrametricDist F]
      [NormedAddCommGroup G] [NormedSpace K⸨X⸩ G] [IsUltrametricDist G] [CompleteSpace G],
      ContDiff K⸨X⸩ ω fun f : E →L[K⸨X⸩] F ↦
        (compContinuousLinearMapCLM (ι := ι) f :
          (F [⋀^ι]→L[K⸨X⸩] G) →L[K⸨X⸩] (E [⋀^ι]→L[K⸨X⸩] G)) := by
  let _ := LaurentSeries.nontriviallyNormedField K he
  refine ⟨(CharP.cast_eq_zero_iff K⸨X⸩ p _).2 (Nat.dvd_factorial hp hpι), ?_⟩
  intro E F G _ _ _ _ _ _ _ _ _
  exact contDiff_compContinuousLinearMapCLM_of_norm_mem_zpow_target
    (ρ := e) (mod_cast he) fun a ha ↦ ⟨_, norm_eq_zpow_log he ha⟩
