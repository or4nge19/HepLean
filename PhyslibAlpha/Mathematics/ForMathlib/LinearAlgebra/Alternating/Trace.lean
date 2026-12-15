/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Alternating.Expansion
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Trace

/-!
# The trace identity for top-degree alternating maps

On a free module of rank at most `card ι`, an endomorphism `A` acts on an alternating map `f` of
degree `ι` as a derivation by its trace: `∑ i, f (update v i (A (v i))) = trace A • f v`.

## i. Overview

With the
slot moved to the front this is `alternatizeUncurryFin (f.curryLeft ∘ A) = trace A • f`, the
linear part of `d ∘ i(X)` on a volume form: in a chart, `θ_X (φ vol) = (X φ + φ div X) vol`.

**Implementation notes**

The scalars form any commutative ring, with `StrongRankCondition` where `finrank` enters; the
target is any module, and no division enters. The rank bound is needed: on `K²` with
`ι = Fin 1`, `f` the first coordinate and `A` the projection onto the second, the left side
vanishes at the first basis vector while `trace A • f` takes the value `1` there.

## ii. Key results

* `AlternatingMap.sum_map_update_eq_trace_smul_of_basis`: the trace identity when the degree is
  indexed like a basis.
* `AlternatingMap.sum_map_update_eq_trace_smul`: the trace identity on a free module of rank at
  most `card ι`.
* `AlternatingMap.alternatizeUncurryFin_curryLeft_comp_eq_trace_smul`,
  `ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft_comp_eq_trace_smul`: the front-slot
  form, algebraic and continuous.
* `ContinuousAlternatingMap.fderivCompContinuousLinearMap_id_eq_trace_smul`: the same identity as
  the slot-sum derivation `θ_A f`.

## iii. Table of contents

- A. The trace identity for top-degree alternating maps

## iv. References

* `Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin`
* `Mathlib.LinearAlgebra.Trace`
-/

/-!
## A. The trace identity for top-degree alternating maps
-/

@[expose] public section

open Function Module

namespace AlternatingMap

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Fintype ι] [DecidableEq ι]

/-- The trace identity on a basis: for an alternating map `f` whose degree is indexed like
a basis `e`, `Σ_i f (v with v_i replaced by A v_i) = tr A • f v`. -/
lemma sum_map_update_eq_trace_smul_of_basis (e : Basis ι R M) (f : M [⋀^ι]→ₗ[R] N)
    (A : M →ₗ[R] M) (v : ι → M) :
    ∑ i, f (update v i (A (v i))) = LinearMap.trace R M A • f v := by
  let G : MultilinearMap (RingHom.id R) (fun _ : ι => M) N :=
    ∑ i, f.toMultilinearMap.compLinearMap (update (fun _ => LinearMap.id) i A)
  have hG : ∀ w, G w = ∑ i, f (update w i (A (w i))) := fun w => by
    simp only [G, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg f (funext fun l => ?_)
    rcases eq_or_ne l i with rfl | hl <;> simp [*]
  let g : M [⋀^ι]→ₗ[R] N :=
    { G with
      map_eq_zero_of_eq' := fun w j k hw hjk => by
        refine (hG w).trans ?_
        rw [Finset.sum_eq_add j k hjk (fun c _ hc => f.map_eq_zero_of_eq _ (i := j) (j := k)
          (by rw [update_of_ne hc.1.symm, update_of_ne hc.2.symm, hw]) hjk) (by simp) (by simp),
          (congrArg f (funext (f := update w k (A (w k))) fun l => ?_)).trans
            (f.map_swap (update w j (A (w j))) hjk),
          add_neg_cancel]
        rcases eq_or_ne l j with rfl | hlj
        · simp [hjk, hjk.symm, hw]
        rcases eq_or_ne l k with rfl | hlk
        · simp [hw]
        · simp [Equiv.swap_apply_of_ne_of_ne hlj hlk, hlj, hlk] }
  refine (hG v).symm.trans ((DFunLike.congr_fun (eq_smulRight_basis_det e g) v).trans ?_)
  rw [smulRight_apply, DFunLike.congr_fun (eq_smulRight_basis_det e f) v, smulRight_apply,
    smul_comm]
  refine congrArg (e.det v • ·) ((hG e).trans ?_)
  rw [LinearMap.trace_eq_matrix_trace R e, Matrix.trace, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_repr (A (e i)), f.map_update_sum, Finset.sum_eq_single i
    (fun b _ hb => by rw [f.map_update_smul, f.map_update_self _ hb.symm, smul_zero])
    (by simp), f.map_update_smul, update_eq_self, Matrix.diag_apply, LinearMap.toMatrix_apply]

/-- The trace identity for top-degree alternating maps: on a free module of rank at most
`card ι`, `Σ_i f (v with v_i replaced by A v_i) = tr A • f v`. -/
lemma sum_map_update_eq_trace_smul [StrongRankCondition R] [Module.Free R M]
    [Module.Finite R M] (h : finrank R M ≤ Fintype.card ι) (f : M [⋀^ι]→ₗ[R] N)
    (A : M →ₗ[R] M) (v : ι → M) :
    ∑ i, f (update v i (A (v i))) = LinearMap.trace R M A • f v := by
  rcases h.eq_or_lt with h | h
  · exact sum_map_update_eq_trace_smul_of_basis
      ((finBasisOfFinrankEq R M h).reindex (Fintype.equivFin ι).symm) f A v
  · obtain rfl : f = 0 := (finBasis R M).ext_alternating fun g hg =>
      (((Fintype.card_le_of_injective g hg).trans_eq (Fintype.card_fin _)).not_gt h).elim
    simp

/-- The front-slot form of the derivation, in every rank:
`alternatizeUncurryFin (f.curryLeft ∘ A) v = Σ_i f (v with v_i replaced by A v_i)`. -/
lemma alternatizeUncurryFin_curryLeft_comp_apply {n : ℕ} (f : M [⋀^Fin (n + 1)]→ₗ[R] N)
    (A : M →ₗ[R] M) (v : Fin (n + 1) → M) :
    alternatizeUncurryFin (f.curryLeft ∘ₗ A) v = ∑ i, f (update v i (A (v i))) := by
  simp [alternatizeUncurryFin_apply, ← Fin.insertNth_removeNth, map_insertNth]

/-- The trace identity in front-slot form: on a free module of rank at most `n + 1`,
`alternatizeUncurryFin (f.curryLeft ∘ A) = tr A • f`. -/
lemma alternatizeUncurryFin_curryLeft_comp_eq_trace_smul [StrongRankCondition R]
    [Module.Free R M] [Module.Finite R M] {n : ℕ} (h : finrank R M ≤ n + 1)
    (f : M [⋀^Fin (n + 1)]→ₗ[R] N) (A : M →ₗ[R] M) :
    alternatizeUncurryFin (f.curryLeft ∘ₗ A) = LinearMap.trace R M A • f :=
  ext fun v => by
    rw [alternatizeUncurryFin_curryLeft_comp_apply,
      sum_map_update_eq_trace_smul (by simpa using h), smul_apply]

end AlternatingMap

namespace ContinuousAlternatingMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 E]

/-- The trace identity for continuous top-degree alternating maps: on a space of dimension
at most `n + 1`, `alternatizeUncurryFin (f.curryLeft ∘L A) = tr A • f`. -/
lemma alternatizeUncurryFin_curryLeft_comp_eq_trace_smul {n : ℕ} (h : finrank 𝕜 E ≤ n + 1)
    (f : E [⋀^Fin (n + 1)]→L[𝕜] F) (A : E →L[𝕜] E) :
    alternatizeUncurryFin (f.curryLeft ∘L A) = LinearMap.trace 𝕜 E A • f :=
  ext fun v => by
    simpa [alternatizeUncurryFin_apply, AlternatingMap.alternatizeUncurryFin_apply] using
      DFunLike.congr_fun
        (AlternatingMap.alternatizeUncurryFin_curryLeft_comp_eq_trace_smul h f.toAlternatingMap A) v

/-- The trace identity as the slot-sum derivation: on a space of dimension at most `card ι`,
`θ_A f = Σ_i f (· with slot i through A)` is `tr A • f`; this is the zeroth-order part of the chart
formula for a Lie derivative in top degree. -/
lemma fderivCompContinuousLinearMap_id_eq_trace_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : finrank 𝕜 E ≤ Fintype.card ι) (f : E [⋀^ι]→L[𝕜] F) (A : E →L[𝕜] E) :
    f.fderivCompContinuousLinearMap (ContinuousLinearMap.id 𝕜 E) A =
      LinearMap.trace 𝕜 E A • f := by
  ext v
  rw [fderivCompContinuousLinearMap_apply, smul_apply]
  exact (Finset.sum_congr rfl fun i _ => congrArg f (funext fun j => by
    rcases eq_or_ne j i with rfl | hj <;> simp [*])).trans
      (AlternatingMap.sum_map_update_eq_trace_smul h f.toAlternatingMap A v)

end ContinuousAlternatingMap
