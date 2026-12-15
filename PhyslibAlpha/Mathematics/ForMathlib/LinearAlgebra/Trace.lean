/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Trace

/-!
# Traces along semilinear equivalences and of block endomorphisms

For a semilinear equivalence `e : M₁ ≃ₛₗ[σ] M₂` along a ring isomorphism `σ : R₁ →+* R₂`, the
trace is `σ`-equivariant: `trace (e ∘ f ∘ e⁻¹) = σ (trace f)`.

## i. Overview

This is the semilinear form of
`LinearMap.trace_conj'`. For an antilinear bijection `Θ : E ≃ₗ⋆[ℂ] E` it reads
`trace (Θ X Θ⁻¹) = conj (trace X)`, with no unitarity, no condition on `Θ²` and no finiteness
(both sides are the junk value `0` when `E` has no finite basis). The proof transports a basis
along `e` (`Module.Basis.mapₛₗ`), in which `e ∘ f ∘ e⁻¹` has matrix `(toMatrix b b f).map σ`.

In matrix form, `Θ = U ∘ (entrywise star)` with `U` invertible conjugates `X` to
`U * X.map star * U⁻¹`, and `trace (U * X.map star * V) = star (trace X)` holds for any left
inverse `V * U = 1` (`U` possibly rectangular) over any commutative semiring with an additive
star; the antiunitary case is `V = star U`.

An endomorphism `T` of `M × N` is a block matrix with diagonal blocks `fst ∘ T ∘ inl` and
`snd ∘ T ∘ inr`; its trace is the sum of the traces of the diagonal blocks, and the off-diagonal
blocks do not contribute (`LinearMap.trace_prodMap'` is the block-diagonal case). This is the
trace of a curvature or Ricci operator of a product or warped product.

* `Module.Basis.mapₛₗ`: transport of a basis along a semilinear equivalence.

**Implementation notes**

`Module.Basis.mapₛₗ` extends `Module.Basis.map` from linear to semilinear equivalences;
`Module.Free.of_equiv` builds the same basis inline.

## ii. Key results

* `LinearMap.trace_eq_trace_inl_add_trace_inr`: the block trace,
  `tr T = tr (fst ∘ T ∘ inl) + tr (snd ∘ T ∘ inr)`.
* `LinearMap.trace_conjRingEquiv`: `trace (e.conjRingEquiv f) = σ (trace f)`.
* `LinearEquiv.conjRingEquiv_conjRingEquiv_eq_self_iff`: conjugating twice by `e` fixes `f`
  exactly when `f` commutes with `e ∘ e`.
* `LinearEquiv.conjRingEquiv_conjRingEquiv_of_apply_apply_eq_smul`: conjugation by `e` is an
  involution when `e ∘ e` is a scalar, e.g. an antiunitary `Θ` with `Θ² = ±1`.
* `Matrix.trace_mul_map_star_mul_of_mul_eq_one`, `Matrix.trace_mul_map_star_mul_star`: the matrix
  form, for a left inverse and for `star U * U = 1`.

## iii. Table of contents

- A. Traces along semilinear equivalences and of block endomorphisms

## iv. References

* `Mathlib.LinearAlgebra.Trace`
-/

/-!
## A. Traces along semilinear equivalences and of block endomorphisms
-/

@[expose] public section

open Module

namespace Module.Basis

variable {ι R₁ R₂ M₁ M₂ : Type*} [Semiring R₁] [Semiring R₂] [AddCommMonoid M₁]
  [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂] {σ : R₁ →+* R₂} {σ' : R₂ →+* R₁}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- The basis `e ∘ b` of `M₂` obtained by transporting `b` along a semilinear equivalence: its
coordinates are those of `e.symm x` in `b`, pushed along `σ`. For `σ = RingHom.id` this is
`Module.Basis.map`. -/
noncomputable def mapₛₗ (b : Basis ι R₁ M₁) (e : M₁ ≃ₛₗ[σ] M₂) : Basis ι R₂ M₂ :=
  .ofRepr
    { (e.symm.toAddEquiv.trans b.repr.toAddEquiv).trans
        (Finsupp.mapRange.addEquiv (RingHomInvPair.toRingEquiv σ σ').toAddEquiv) with
      map_smul' c x := by
        ext i
        simp [map_smulₛₗ] }

/-- The `i`-th coordinate of `x` in the transported basis is `σ` of the `i`-th coordinate of
`e.symm x` in `b`; this holds by definition. -/
@[simp]
lemma mapₛₗ_repr_apply (b : Basis ι R₁ M₁) (e : M₁ ≃ₛₗ[σ] M₂) (x : M₂) (i : ι) :
    (b.mapₛₗ e).repr x i = σ (b.repr (e.symm x) i) :=
  rfl

/-- The transported basis is `e ∘ b`: the coordinates of `e (b i)` are `σ` of those of `b i`,
i.e. `σ` of a Kronecker delta, and `σ` fixes `0` and `1`. -/
@[simp]
lemma mapₛₗ_apply (b : Basis ι R₁ M₁) (e : M₁ ≃ₛₗ[σ] M₂) (i : ι) : b.mapₛₗ e i = e (b i) := by
  classical
  rw [Basis.apply_eq_iff]
  ext j
  simp [Finsupp.single_apply, apply_ite σ]

end Module.Basis

end

public section

open Module

namespace LinearMap

variable {ι R₁ R₂ M₁ M₂ : Type*} [CommSemiring R₁] [CommSemiring R₂] [AddCommMonoid M₁]
  [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂] {σ : R₁ →+* R₂} {σ' : R₂ →+* R₁}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- In the transported basis, `e ∘ f ∘ e⁻¹` has the matrix of `f` pushed along `σ`: its `(i, j)`
entry is `σ` of the `i`-th coordinate of `f (b j)`, since `e⁻¹ (e (b j)) = b j`. -/
lemma toMatrix_mapₛₗ_conjRingEquiv [Fintype ι] [DecidableEq ι] (b : Basis ι R₁ M₁)
    (e : M₁ ≃ₛₗ[σ] M₂) (f : Module.End R₁ M₁) :
    toMatrix (b.mapₛₗ e) (b.mapₛₗ e) (e.conjRingEquiv f) = (toMatrix b b f).map σ := by
  ext i j
  simp [LinearMap.toMatrix_apply]

/-- The trace is semilinearly equivariant: `trace (e ∘ f ∘ e⁻¹) = σ (trace f)` for every
semilinear equivalence `e`. With a finite basis `b` of `M₁`, the basis `b.mapₛₗ e` of `M₂` gives
`e ∘ f ∘ e⁻¹` the matrix of `f` pushed along `σ` (`LinearMap.toMatrix_mapₛₗ_conjRingEquiv`), and
`σ` commutes with the sum of the diagonal. Without one, `M₂` has none either (it would transport
back along `e.symm`), and both traces are the junk value `0`. -/
lemma trace_conjRingEquiv (e : M₁ ≃ₛₗ[σ] M₂) (f : Module.End R₁ M₁) :
    trace R₂ M₂ (e.conjRingEquiv f) = σ (trace R₁ M₁ f) := by
  classical
  by_cases hM : ∃ s : Finset M₁, Nonempty (Basis s R₁ M₁)
  · obtain ⟨s, ⟨b⟩⟩ := hM
    rw [trace_eq_matrix_trace R₂ (b.mapₛₗ e), trace_eq_matrix_trace R₁ b,
      toMatrix_mapₛₗ_conjRingEquiv, AddMonoidHom.map_trace]
  · rw [trace, trace, dite_eq_right hM, dite_eq_right ?_, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]
    rintro ⟨s, ⟨b⟩⟩
    exact hM ⟨s.image e.symm, ⟨(b.mapₛₗ e.symm).reindex
      ((e.symm.toEquiv.image s).trans (Set.equivOfEq Finset.coe_image.symm))⟩⟩

end LinearMap

namespace LinearEquiv

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {σ σ' : R →+* R}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- Conjugating twice by a semilinear automorphism `e` gives `e ∘ e ∘ f ∘ e⁻¹ ∘ e⁻¹`, which is
`f` exactly when `f` commutes with `e ∘ e` (compose with the bijection `e ∘ e` on the right). The
map `e ∘ e` is `σ ∘ σ`-semilinear, not an element of `Module.End R M`, so commutation is stated
pointwise. -/
lemma conjRingEquiv_conjRingEquiv_eq_self_iff (e : M ≃ₛₗ[σ] M) (f : Module.End R M) :
    e.conjRingEquiv (e.conjRingEquiv f) = f ↔ ∀ v, e (e (f v)) = f (e (e v)) := by
  refine ⟨fun h v ↦ ?_, fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  · simpa using LinearMap.congr_fun h (e (e v))
  · simpa using h (e.symm (e.symm v))

/-- Conjugation by a semilinear automorphism `e` with `e ∘ e = c • id` (an antiunitary `Θ` with
`Θ² = ±1`) is an involution of `Module.End R M`: `e ∘ e` is a scalar, hence commutes with every
`R`-linear `f` (`LinearEquiv.conjRingEquiv_conjRingEquiv_eq_self_iff`), even over a
noncommutative `R`. The scalar `c` is arbitrary: it need not be a unit of `R`. -/
lemma conjRingEquiv_conjRingEquiv_of_apply_apply_eq_smul (e : M ≃ₛₗ[σ] M) (c : R)
    (h : ∀ v, e (e v) = c • v) (f : Module.End R M) : e.conjRingEquiv (e.conjRingEquiv f) = f :=
  (conjRingEquiv_conjRingEquiv_eq_self_iff e f).2 fun v ↦ by rw [h, h, f.map_smul]

end LinearEquiv

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n] [CommSemiring R]
  [StarAddMonoid R]

/-- Matrix form of `LinearMap.trace_conjRingEquiv` for `Θ = U ∘ star`, needing only a left
inverse `V` of `U` (for invertible `U`, `Θ X Θ⁻¹` is `U * X.map star * U⁻¹`); `U` may be
rectangular, e.g. an isometric embedding with `V = Uᴴ`. Cycling the trace brings `V * U` together,
and entrywise `star` commutes with the diagonal sum. -/
lemma trace_mul_map_star_mul_of_mul_eq_one {U : Matrix m n R} {V : Matrix n m R} (h : V * U = 1)
    (X : Matrix n n R) : (U * X.map star * V).trace = star X.trace := by
  rw [trace_mul_cycle, h, Matrix.one_mul]
  simp [Matrix.trace, star_sum]

/-- The antiunitary case `V = star U` of `Matrix.trace_mul_map_star_mul_of_mul_eq_one`:
`Θ = U ∘ star` with `star U * U = 1`. -/
lemma trace_mul_map_star_mul_star {U : Matrix n n R} (hU : star U * U = 1)
    (X : Matrix n n R) : (U * X.map star * star U).trace = star X.trace :=
  trace_mul_map_star_mul_of_mul_eq_one hU X

end Matrix

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]

/-- Block trace. The trace of an endomorphism of `M × N` is the sum of the traces of its two
diagonal blocks. The proof inserts `id = inl ∘ fst + inr ∘ snd` and cycles each term. -/
lemma trace_eq_trace_inl_add_trace_inr (T : (M × N) →ₗ[R] M × N) :
    trace R (M × N) T =
      trace R M (fst R M N ∘ₗ T ∘ₗ inl R M N) + trace R N (snd R M N ∘ₗ T ∘ₗ inr R M N) := by
  have hid : T = (T ∘ₗ inl R M N) ∘ₗ fst R M N + (T ∘ₗ inr R M N) ∘ₗ snd R M N := by
    refine LinearMap.ext fun v ↦ ?_
    simp [← map_add]
  conv_lhs => rw [hid]
  rw [map_add, trace_comp_comm' (fst R M N) (T ∘ₗ inl R M N),
    trace_comp_comm' (snd R M N) (T ∘ₗ inr R M N)]

end LinearMap
