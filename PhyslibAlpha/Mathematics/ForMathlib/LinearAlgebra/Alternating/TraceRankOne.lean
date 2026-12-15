/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Alternating.Trace

/-!
# The trace identity at rank one: `ℓ ∧ i_u f = ℓ(u) f`

On a free module of rank at most `card ι`, the trace identity
`AlternatingMap.sum_map_update_eq_trace_smul` at the rank-one endomorphism `φ.smulRight u` reads
`∑ i, φ (v i) • f (update v i u) = φ u • f v`.

## i. Overview

Expanding a linear map `ℓ`, with values in any
module, on a basis gives `∑ i, f (update v i u) • ℓ (v i) = f v • ℓ u` for a scalar `f`. In
front-slot form, the alternatization of `v ↦ i_u (f ⊗ ℓ v)` is `f ⊗ ℓ u`; this is the wedge
`dφ ∧ i_X vol = (X φ) vol` in the chart formula for `d (i_X (φ vol))`.

**Implementation notes**

The scalars form any commutative ring with `StrongRankCondition`, and no division enters. The
rank bound is that of the trace identity.

## ii. Key results

* `AlternatingMap.sum_smul_map_update_eq_smul`: the trace identity at rank one.
* `AlternatingMap.sum_map_update_smul_eq_smul`: `ℓ ∧ i_u f = ℓ(u) f` for a scalar top form.
* `ContinuousAlternatingMap.alternatizeUncurryFin_eq_smulRight`: the same in front-slot form.

## iii. Table of contents

- A. The trace identity at rank one

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Alternating.Trace`
-/

/-!
## A. The trace identity at rank one
-/

@[expose] public section

open Function Module

namespace AlternatingMap

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Fintype ι] [DecidableEq ι] [StrongRankCondition R] [Module.Free R M]
  [Module.Finite R M]

/-- The trace identity at rank one: on a free module of rank at most `card ι`,
`Σ_i φ (v_i) • f (v with v_i replaced by u) = φ u • f v`. -/
lemma sum_smul_map_update_eq_smul (h : finrank R M ≤ Fintype.card ι) (f : M [⋀^ι]→ₗ[R] N)
    (φ : M →ₗ[R] R) (u : M) (v : ι → M) :
    ∑ i, φ (v i) • f (update v i u) = φ u • f v := by
  simpa [f.map_update_smul] using sum_map_update_eq_trace_smul h f (φ.smulRight u) v

/-- `ℓ ∧ i_u f = ℓ(u) f` for a scalar top form: on a free module of rank at most `card ι`,
`Σ_i f (v with v_i replaced by u) • ℓ (v_i) = f v • ℓ u`, for `ℓ` with values in any module. -/
lemma sum_map_update_smul_eq_smul (h : finrank R M ≤ Fintype.card ι) (f : M [⋀^ι]→ₗ[R] R)
    (ℓ : M →ₗ[R] N) (u : M) (v : ι → M) :
    ∑ i, f (update v i u) • ℓ (v i) = f v • ℓ u := by
  calc ∑ i, f (update v i u) • ℓ (v i)
      = ∑ i, ∑ j, ((Free.chooseBasis R M).coord j (v i) • f (update v i u)) •
          ℓ (Free.chooseBasis R M j) := Finset.sum_congr rfl fun i _ ↦ by
        conv_lhs => rw [← (Free.chooseBasis R M).sum_repr (v i)]
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Basis.coord_apply, smul_eq_mul, mul_comm, mul_smul]
    _ = ∑ j, ((Free.chooseBasis R M).coord j u • f v) • ℓ (Free.chooseBasis R M j) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul, sum_smul_map_update_eq_smul h]
    _ = f v • ℓ u := by
        conv_rhs => rw [← (Free.chooseBasis R M).sum_repr u]
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Basis.coord_apply, smul_eq_mul, mul_comm, mul_smul]

end AlternatingMap

namespace ContinuousAlternatingMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 E]

/-- `ℓ ∧ i_u f = ℓ(u) f` in front-slot form: on a space of dimension at most `n + 1`, the
alternatization of `v ↦ i_u (f ⊗ ℓ v)` is `f ⊗ ℓ u`, for a scalar top form `f`. -/
lemma alternatizeUncurryFin_eq_smulRight {n : ℕ} (h : finrank 𝕜 E ≤ n + 1)
    (f : E [⋀^Fin (n + 1)]→L[𝕜] 𝕜) (ℓ : E →L[𝕜] F) (u : E)
    {L : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F} (hL : ∀ v, L v = (f.smulRight (ℓ v)).curryLeft u) :
    alternatizeUncurryFin L = f.smulRight (ℓ u) :=
  ext fun v ↦ by
    simpa [alternatizeUncurryFin_apply, hL, ← smul_assoc, ← Fin.insertNth_removeNth,
      AlternatingMap.map_insertNth] using
      AlternatingMap.sum_map_update_smul_eq_smul (by simpa using h) f.toAlternatingMap
        (ℓ : E →ₗ[𝕜] F) u v

end ContinuousAlternatingMap
