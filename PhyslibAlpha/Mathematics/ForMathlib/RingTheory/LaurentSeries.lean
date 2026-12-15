/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import PhyslibAlpha.Mathematics.ForMathlib.RingTheory.HahnSeries.Multiplication
public import PhyslibAlpha.Mathematics.ForMathlib.RingTheory.Valuation.Discrete.RankOne

/-!
# The `X`-adic valuation and norm on Laurent series

Mathlib gives `K⸨X⸩` its `Valued` and `CompleteSpace` instances and stops before a norm: it has no
`Valuation.IsRankOneDiscrete` for `Valued.v`, so neither `Valuation.IsRankOneDiscrete.rankOne` nor
the norm of `Valued.toNontriviallyNormedField` is available on it. That valuation is the adic
valuation of the height-one prime `PowerSeries.idealX K`, for which the class is inferred; the
instance here restates it for `Valued.v`, which instance search does not unfold.

## i. Overview

`LaurentSeries.nontriviallyNormedField` is then the norm `‖f‖ = e ^ log (v f)`, in any base
`e > 1`. It is a definition, not an instance: no base is canonical unless `K` is finite. For that
norm `K⸨X⸩` is complete and ultrametric by `inferInstance`, its nonzero norms are the integer
powers of `e`, and it has the characteristic of `K` (`HahnSeries.charP`). Over `ZMod p` this is a
complete, discretely valued, nontrivially normed field of characteristic `p`.

* `LaurentSeries.nontriviallyNormedField`: the `X`-adic norm in base `e`.

## ii. Key results

* `LaurentSeries.norm_eq`: the norm is the valuation read in base `e`.
* `LaurentSeries.norm_eq_zpow_log`: the norm of a nonzero Laurent series is an integer power of
  `e`.
* `LaurentSeries.norm_X`: `‖X‖ = e⁻¹`.

## iii. Table of contents

- A. The `X`-adic valuation and norm on Laurent series

## iv. References

* `Mathlib.RingTheory.LaurentSeries`
* `Mathlib.Topology.Algebra.Valued.NormedValued`
-/

/-!
## A. The `X`-adic valuation and norm on Laurent series
-/

@[expose] public section

open scoped LaurentSeries PowerSeries WithZero NNReal
open Valuation.IsRankOneDiscrete

namespace LaurentSeries

variable (K : Type*) [Field K]

/-- The `X`-adic valuation of `K⸨X⸩` is discrete of rank one: it is the adic valuation of the
height-one prime `PowerSeries.idealX K`. -/
instance : (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).IsRankOneDiscrete :=
  inferInstanceAs ((PowerSeries.idealX K).valuation K⸨X⸩).IsRankOneDiscrete

variable {e : ℝ≥0} (he : 1 < e)

/-- The `X`-adic norm on `K⸨X⸩` in base `e`, with `‖X‖ = e⁻¹`. Not an instance: the base is a
choice. -/
@[instance_reducible]
noncomputable def nontriviallyNormedField : NontriviallyNormedField K⸨X⸩ :=
  letI := rankOne (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰) he
  Valued.toNontriviallyNormedField K⸨X⸩ ℤᵐ⁰

/-- Completeness is Mathlib's `instLaurentSeriesComplete`: the norm does not change the uniformity.
The characteristic is that of `K`. -/
example (p : ℕ) [CharP K p] :
    letI := nontriviallyNormedField K he
    CompleteSpace K⸨X⸩ ∧ IsUltrametricDist K⸨X⸩ ∧ CharP K⸨X⸩ p :=
  ⟨inferInstance, inferInstance, inferInstance⟩

variable {K}

/-- The `X`-adic norm is the valuation read in base `e`. -/
lemma norm_eq (f : K⸨X⸩) :
    letI := nontriviallyNormedField K he
    ‖f‖ = WithZeroMulInt.toNNReal (zero_lt_one.trans he).ne' (Valued.v f) :=
  congrArg NNReal.toReal (rankOne_hom_restrict (valuation_surjective K) he f)

/-- The norm of a nonzero Laurent series is an integer power of the base: the norm is discrete. -/
lemma norm_eq_zpow_log {f : K⸨X⸩} (hf : f ≠ 0) :
    letI := nontriviallyNormedField K he
    ‖f‖ = (e : ℝ) ^ WithZero.log (Valued.v f) := by
  rw [norm_eq, WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hf),
    NNReal.coe_zpow]

variable (K) in
/-- The variable has norm `e⁻¹`. -/
lemma norm_X :
    letI := nontriviallyNormedField K he
    ‖((PowerSeries.X : K⟦X⟧) : K⸨X⸩)‖ = (e : ℝ)⁻¹ := by
  have h := valuation_X_pow K 1
  rw [pow_one] at h
  have hX : ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ≠ 0 := by
    rw [← Valuation.ne_zero_iff Valued.v, h]
    exact WithZero.exp_ne_zero
  rw [norm_eq_zpow_log he hX, h, WithZero.log_exp, Nat.cast_one, zpow_neg_one]

end LaurentSeries
