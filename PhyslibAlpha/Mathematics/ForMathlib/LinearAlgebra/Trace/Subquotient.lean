/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Traces on a subquotient

For linear maps `f : V → W` and `g : W → V` between finite free modules over a commutative ring,
`g ∘ f` and `f ∘ g` have the same trace in every positive power
(`LinearMap.trace_comp_pow_succ`).

## i. Overview

Hence if an endomorphism `f` of `V` maps `V` into a submodule
`P` and kills a submodule `L` of `P`, every positive power of `f` has the trace of the induced
endomorphism of `P ⧸ L` (`LinearMap.trace_pow_succ_eq_trace_subquotient`). No complement and no
basis enters; `P` and `P ⧸ L` are asked to be finite free.

## ii. Key results

* `trace_comp_pow_succ`
* `trace_pow_succ_eq_trace_subquotient`

## iii. Table of contents

- A. Traces on a subquotient

## iv. References

* `Mathlib.LinearAlgebra.Trace`
* `Mathlib.LinearAlgebra.Quotient.Basic`
-/

/-!
## A. Traces on a subquotient
-/

public section

namespace LinearMap

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V]

/-- In positive degree rectangular products have the same trace moments. -/
lemma trace_comp_pow_succ {W : Type*} [AddCommGroup W] [Module R W]
    [Module.Free R W] [Module.Finite R W] (f : V →ₗ[R] W) (g : W →ₗ[R] V) (n : ℕ) :
    trace R V ((g.comp f) ^ (n + 1)) = trace R W ((f.comp g) ^ (n + 1)) := by
  have h (j : ℕ) : f.comp ((g.comp f) ^ j) = ((f.comp g) ^ j).comp f := by
    induction j with
    | zero => rfl
    | succ j ih =>
      ext x
      change f (((g.comp f) ^ j) (g (f x))) = ((f.comp g) ^ j) (f (g (f x)))
      exact LinearMap.congr_fun ih _
  calc
    _ = trace R V (g.comp (f.comp ((g.comp f) ^ n))) := by rw [pow_succ']; rfl
    _ = trace R W ((f.comp ((g.comp f) ^ n)).comp g) := trace_comp_comm' _ _
    _ = _ := by rw [h, pow_succ]; rfl

/-- Restrict to the range-containing submodule and descend to its quotient by a
submodule of the kernel. All positive trace moments agree with the ambient ones. -/
lemma trace_pow_succ_eq_trace_subquotient (P : Submodule R V) (L : Submodule R P)
    [Module.Free R P] [Module.Finite R P] [Module.Free R (P ⧸ L)] [Module.Finite R (P ⧸ L)]
    (f : V →ₗ[R] V) (hP : ∀ v, f v ∈ P)
    (hL : L ≤ ker ((f.codRestrict P hP).comp P.subtype)) (n : ℕ) :
    trace R V (f ^ (n + 1)) =
      trace R (P ⧸ L) ((L.mkQ.comp (L.liftQ ((f.codRestrict P hP).comp P.subtype) hL)) ^
        (n + 1)) := by
  let B := f.codRestrict P hP
  let G := L.liftQ (B.comp P.subtype) hL
  calc
    _ = trace R P ((B.comp P.subtype) ^ (n + 1)) := trace_comp_pow_succ B P.subtype n
    _ = trace R (P ⧸ L) ((L.mkQ.comp G) ^ (n + 1)) := by
      rw [← trace_comp_pow_succ L.mkQ G n]
      rfl

end LinearMap
