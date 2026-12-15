/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Extension

/-!
# Finite reflection identities

## i. Overview

Moment matching reproduces a multilinear map from its compositions with rank-one changes.

## ii. Key results

* `ContinuousMultilinearMap.sum_smul_compContinuousLinearMap_id_add_smulRight`

## iii. Table of contents

- A. Finite reflection identities

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Extension`
-/

/-!
## A. Finite reflection identities
-/

@[expose] public section

open Set Filter
open scoped Topology

/-- **Hestenes matching**: if `∑ aᵢ cᵢ ^ k = 1` for `k ≤ r`, the average of a multilinear map of
arity `m ≤ r` over the maps `id + (cᵢ - 1) • (ℓ ⬝ v)` is the map itself (for `ℓ v = 1` these are
the oblique reflections scaling `ℓ` by `cᵢ`; the identity does not need it). -/
lemma ContinuousMultilinearMap.sum_smul_compContinuousLinearMap_id_add_smulRight
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m r : ℕ} (hm : m ≤ r)
    (φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (ℓ : E →L[𝕜] 𝕜) (v : E)
    {ι : Type*} (s : Finset ι) {a c : ι → 𝕜}
    (hac : ∀ k ≤ r, ∑ i ∈ s, a i * c i ^ k = 1) :
    ∑ i ∈ s, a i • φ.compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.id 𝕜 E + (c i - 1) • ℓ.smulRight v) = φ := by
  classical
  ext h
  calc (∑ i ∈ s, a i • φ.compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.id 𝕜 E + (c i - 1) • ℓ.smulRight v)) h
      = ∑ i ∈ s, a i • φ ((fun k : Fin m ↦ c i • (ℓ (h k) • v)) + fun k ↦ h k - ℓ (h k) • v) := by
        rw [sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
        congr 2
        ext k
        simp [sub_smul, smul_smul]
        abel
    _ = ∑ t : Finset (Fin m), (∑ i ∈ s, a i * c i ^ t.card) •
          φ (t.piecewise (fun k ↦ ℓ (h k) • v) fun k ↦ h k - ℓ (h k) • v) := by
        simp only [φ.map_add_univ, Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_smul, ← Finset.prod_const, ← φ.map_piecewise_smul]
        congr 2
        ext k
        by_cases hk : k ∈ t <;> simp [hk, smul_smul]
    _ = ∑ t : Finset (Fin m), φ (t.piecewise (fun k ↦ ℓ (h k) • v) fun k ↦ h k - ℓ (h k) • v) :=
        Finset.sum_congr rfl fun t _ ↦ by
          rw [hac _ (t.card_le_univ.trans (by simpa using hm)), one_smul]
    _ = φ h := by
        rw [← φ.map_add_univ]
        congr 1
        ext k
        simp
