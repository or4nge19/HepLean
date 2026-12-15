/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Taylor series of the identity

## i. Overview

On a set with unique derivatives the Taylor series of the identity has only two terms.

## ii. Key results

* `FormalMultilinearSeries.ftaylorSeriesWithin_id`

## iii. Table of contents

- A. Taylor series of the identity

## iv. References

* `Mathlib.Analysis.Calculus.ContDiff.Operations`
-/

/-!
## A. Taylor series of the identity
-/

@[expose] public section

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The canonical Taylor series within the set equals the affine identity series. -/
@[simp] lemma FormalMultilinearSeries.ftaylorSeriesWithin_id
    (s : Set E) (hs : UniqueDiffOn 𝕜 s) {x : E} (hx : x ∈ s) :
    ftaylorSeriesWithin 𝕜 (fun y : E => y) s x =
      FormalMultilinearSeries.id 𝕜 E x := by
  have hfirst :
      Set.EqOn
        (fun z => iteratedFDerivWithin 𝕜 1 (fun y : E => y) s z)
        (fun _ => (continuousMultilinearCurryFin1 𝕜 E E).symm (ContinuousLinearMap.id 𝕜 E))
        s := by
    intro z hz
    ext v
    rw [iteratedFDerivWithin_one_apply (hs z hz)]
    simp [fderivWithin_fun_id (hs z hz), continuousMultilinearCurryFin1_symm_apply]
  have hzero :
      ∀ m : ℕ,
        Set.EqOn
          (fun z => iteratedFDerivWithin 𝕜 (m + 2) (fun y : E => y) s z)
          (fun _ => 0)
          s := by
    intro m
    induction m with
    | zero =>
        intro z hz
        ext v
        rw [iteratedFDerivWithin_succ_apply_left]
        let A : ContinuousMultilinearMap 𝕜 (fun _ : Fin 1 => E) E :=
          (continuousMultilinearCurryFin1 𝕜 E E).symm (ContinuousLinearMap.id 𝕜 E)
        have hEq :
            iteratedFDerivWithin 𝕜 1 (fun y : E => y) s =ᶠ[nhdsWithin z s] fun _ => A := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact hfirst hy
        have hfderiv :
            fderivWithin 𝕜 (iteratedFDerivWithin 𝕜 1 (fun y : E => y) s) s z =
              fderivWithin 𝕜 (fun _ : E => A) s z := by
          exact Filter.EventuallyEq.fderivWithin_eq (𝕜 := 𝕜)
            (E := E) (F := ContinuousMultilinearMap 𝕜 (fun _ : Fin 1 => E) E)
            hEq (hfirst hz)
        rw [hfderiv]
        simp [A]
    | succ m hm =>
        intro z hz
        ext v
        rw [iteratedFDerivWithin_succ_apply_left]
        let Z : ContinuousMultilinearMap 𝕜 (fun _ : Fin (m + 2) => E) E := 0
        have hEq :
            iteratedFDerivWithin 𝕜 (m + 2) (fun y : E => y) s =ᶠ[nhdsWithin z s] fun _ => Z := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact hm hy
        have hfderiv :
            fderivWithin 𝕜 (iteratedFDerivWithin 𝕜 (m + 2) (fun y : E => y) s) s z =
              fderivWithin 𝕜 (fun _ : E => Z) s z := by
          exact Filter.EventuallyEq.fderivWithin_eq (𝕜 := 𝕜)
            (E := E) (F := ContinuousMultilinearMap 𝕜 (fun _ : Fin (m + 2) => E) E)
            hEq (by simpa [Z] using hm hz)
        rw [hfderiv]
        simp [Z]
  ext n v
  cases n with
  | zero =>
      simp [ftaylorSeriesWithin, FormalMultilinearSeries.id]
  | succ n =>
      cases n with
      | zero =>
          rw [ftaylorSeriesWithin]
          rw [iteratedFDerivWithin_one_apply (hs x hx)]
          simp [FormalMultilinearSeries.id, fderivWithin_fun_id (hs x hx),
            continuousMultilinearCurryFin1_symm_apply]
      | succ n =>
          have hone : 1 < Nat.succ (Nat.succ n) := Nat.succ_lt_succ (Nat.succ_pos n)
          simpa [ftaylorSeriesWithin,
            FormalMultilinearSeries.id_apply_of_one_lt (𝕜 := 𝕜) (E := E) x hone] using
            congrArg (fun p => p v) (hzero n hx)
