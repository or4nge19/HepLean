/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Schauder bases: coordinates, density, transport, and the rank one bound

The span of a Schauder basis is dense, and a Schauder basis transports along a continuous linear
equivalence, basis vectors pushed forward and coordinates pulled back.

## i. Overview

An unconditional basis has
_bounded coordinates_ if `‖b.coord i x‖ * ‖b i‖ ≤ C * ‖x‖`; the constant transports with the norms
of the equivalence, and in a complete space the bound holds with `C = b.nnNormProjBound`, since
`‖b.coord i x‖ * ‖b i‖` is the norm of the rank one projection `b.proj {i} x`.

* `GeneralSchauderBasis.map`: transport of a Schauder basis along a continuous linear
  equivalence.

## ii. Key results

* `GeneralSchauderBasis.coord_apply_self`, `GeneralSchauderBasis.coord_apply_of_ne`:
  biorthogonality, one pair at a time.
* `GeneralSchauderBasis.dense_span_range`: the span of a Schauder basis is dense, for any summation
  filter that is `NeBot`.
* `GeneralSchauderBasis.norm_coord_map_mul_norm_le`: a coordinate bound transports along `map`.
* `UnconditionalSchauderBasis.norm_coord_mul_norm_le`: in a complete space the coordinates of an
  unconditional basis are bounded by `b.nnNormProjBound`.

## iii. Table of contents

- A. Schauder bases

## iv. References

* `Mathlib.Analysis.Normed.Module.Bases`
* `Mathlib.Topology.Algebra.InfiniteSum.Module`
-/

/-!
## A. Schauder bases
-/

@[expose] public section

open Filter Topology NNReal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {β : Type*} {L : SummationFilter β}

namespace GeneralSchauderBasis

variable (b : GeneralSchauderBasis β 𝕜 X L)

@[simp]
lemma coord_apply_self (i : β) : b.coord i (b i) = 1 := by
  classical
  simpa using b.ortho i i

lemma coord_apply_of_ne {i j : β} (h : i ≠ j) : b.coord i (b j) = 0 := by
  classical
  simpa [Pi.single_apply, h] using b.ortho i j

lemma proj_singleton (i : β) (x : X) : b.proj {i} x = b.coord i x • b i := by
  simp

/-- The span of a Schauder basis is dense. -/
lemma dense_span_range [L.NeBot] : Dense (Submodule.span 𝕜 (Set.range b) : Set X) :=
  fun x ↦ mem_closure_of_tendsto (b.tendsto_proj x) <| Eventually.of_forall fun A ↦ by
    rw [b.proj_apply]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- Transport of a Schauder basis along a continuous linear equivalence. -/
@[simps]
def map (e : X ≃L[𝕜] Y) : GeneralSchauderBasis β 𝕜 Y L where
  basis i := e (b i)
  coord i := b.coord i ∘L (e.symm : Y →L[𝕜] X)
  ortho i j := by simpa using b.ortho i j
  expansion y := by
    simpa using (e : X →L[𝕜] Y).hasSum (b.expansion (e.symm y))

/-- A bound on the coordinates transports along a continuous linear equivalence, with the
constant multiplied by the norms of the equivalence and of its inverse. -/
lemma norm_coord_map_mul_norm_le (e : X ≃L[𝕜] Y) {C : ℝ≥0}
    (hC : ∀ i x, ‖b.coord i x‖ * ‖b i‖ ≤ C * ‖x‖) (i : β) (y : Y) :
    ‖(b.map e).coord i y‖ * ‖b.map e i‖ ≤
      C * ‖(e : X →L[𝕜] Y)‖ * ‖(e.symm : Y →L[𝕜] X)‖ * ‖y‖ := by
  simp only [map_coord, map_basis, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  calc ‖b.coord i (e.symm y)‖ * ‖e (b i)‖
      ≤ ‖b.coord i (e.symm y)‖ * (‖(e : X →L[𝕜] Y)‖ * ‖b i‖) := by
        gcongr; exact (e : X →L[𝕜] Y).le_opNorm _
    _ = ‖(e : X →L[𝕜] Y)‖ * (‖b.coord i (e.symm y)‖ * ‖b i‖) := by ring
    _ ≤ ‖(e : X →L[𝕜] Y)‖ * (C * ‖e.symm y‖) :=
        mul_le_mul_of_nonneg_left (hC i _) (norm_nonneg _)
    _ ≤ ‖(e : X →L[𝕜] Y)‖ * (C * (‖(e.symm : Y →L[𝕜] X)‖ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((e.symm : Y →L[𝕜] X).le_opNorm _) C.coe_nonneg) (norm_nonneg _)
    _ = C * ‖(e : X →L[𝕜] Y)‖ * ‖(e.symm : Y →L[𝕜] X)‖ * ‖y‖ := by ring

end GeneralSchauderBasis

namespace UnconditionalSchauderBasis

variable (b : UnconditionalSchauderBasis β 𝕜 X)

/-- In a complete space the coordinates of an unconditional Schauder basis are bounded by the
basis constant: `‖b.coord i x‖ * ‖b i‖` is the norm of the rank one projection `b.proj {i} x`. -/
lemma norm_coord_mul_norm_le [CompleteSpace X] (i : β) (x : X) :
    ‖b.coord i x‖ * ‖b i‖ ≤ b.nnNormProjBound * ‖x‖ := by
  rw [← norm_smul, ← GeneralSchauderBasis.proj_singleton]
  exact (b.proj {i}).le_of_opNorm_le (b.norm_proj_le_nnNormProjBound {i}) x

end UnconditionalSchauderBasis
