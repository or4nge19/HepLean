/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Orientation
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Density.Defs
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Tactic.NormNum

/-!
# The sign of a frame against an orientation

For an orientation `o` of a module `E` over an ordered field, in degree `ι`, the _frame sign_
`o.frameSign v` of a frame `v : ι → E` is the sign, `1`, `-1` or `0`, of the value at `v` of the ray
representative of `o` (`Orientation.frameSign`, defined with the density definitions).

## i. Overview

It vanishes
on linearly dependent frames and not on bases, it is odd in `o`, it determines `o` on any one basis,
and against the orientation of a nonzero top-degree map `a` it is the sign of `a v`. An
orientation of `E` and a transverse vector induce an orientation of a hyperplane.

**Implementation notes**

The frame sign is read through the ray representative `Module.Ray.someVector o`, and no topology
on `E` is used. The continuous companions are in
`PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating.Determinant`.

## ii. Key results

* `Orientation.frameSign_neg`: reversing the orientation reverses every frame sign.
* `Orientation.eq_of_frameSign_eq`: an orientation is determined by its frame sign on one basis.
* `Orientation.frameSign_rayOfNeZero`: against `rayOfNeZero ℝ a h`, the frame sign of `v` is the
  sign of `a v`; `Module.Basis.frameSign_orientation` is the case of a basis orientation.
* `Orientation.frameSign_ne_zero`, `Orientation.linearIndependent_of_frameSign_ne_zero`: a basis
  has nonzero frame sign, and a frame of nonzero sign is linearly independent.
* `Orientation.exists_frameSign_eq_frameSign_cons`: for `ℓ n = 1` and `L : E₁ → E` injective into
  `ker ℓ` with `finrank E = finrank E₁ + 1`, the frames `(n, L ∘ w)` define an orientation of
  `E₁`.
* `AlternatingMap.apply_comp_eq_det_mul`: a top-degree scalar alternating map scales by `det L`.

## iii. Table of contents

- A. The sign of a frame against an orientation

## iv. References

* `Mathlib.LinearAlgebra.Alternating.Curry`
* `Mathlib.LinearAlgebra.Orientation`
* `Mathlib.Basic.Real.Basic`
-/

/-!
## A. The sign of a frame against an orientation
-/

@[expose] public section

open Module

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup E]
  [Module K E] {ι : Type*}

/-- The sign of an inverse is the sign (`Real.sign_inv` is the `Real.sign` version). -/
lemma sign_inv {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] (a : α) :
    SignType.sign a⁻¹ = SignType.sign a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (inv_lt_zero.2 h)]
  · simp
  · rw [sign_pos h, sign_pos (inv_pos.2 h)]

/-- The ray representative of an orientation is nonzero on every basis. -/
lemma Orientation.someVector_apply_basis_ne_zero [Fintype ι] (o : Orientation K E ι)
    (e : Basis ι K E) : Module.Ray.someVector o e ≠ 0 := fun h ↦
  Module.Ray.someVector_ne_zero o <| by
    classical
    rw [AlternatingMap.eq_smul_basis_det e (Module.Ray.someVector o), h, zero_smul]

/-- A basis has nonzero frame sign against every orientation. -/
lemma Orientation.frameSign_ne_zero [Fintype ι] (o : Orientation K E ι) (e : Basis ι K E) :
    o.frameSign e ≠ 0 := by
  rw [Orientation.frameSign]
  rcases (o.someVector_apply_basis_ne_zero e).lt_or_gt with h | h
  · rw [sign_neg h]
    norm_num
  · rw [sign_pos h]
    norm_num

/-- Reversing the orientation reverses every frame sign. -/
lemma Orientation.frameSign_neg (o : Orientation K E ι) (v : ι → E) :
    (-o).frameSign v = -o.frameSign v := by
  obtain ⟨r₁, r₂, h₁, h₂, h⟩ := ((ray_eq_iff (Module.Ray.someVector_ne_zero (-o))
    (neg_ne_zero.2 (Module.Ray.someVector_ne_zero o))).1 (by
      rw [Module.Ray.someVector_ray]
      exact (congrArg Neg.neg (Module.Ray.someVector_ray o)).symm)).exists_pos
    (Module.Ray.someVector_ne_zero (-o)) (neg_ne_zero.2 (Module.Ray.someVector_ne_zero o))
  have hv := congrArg (fun a : E [⋀^ι]→ₗ[K] K ↦ a v) h
  simp only [smul_apply, neg_apply, smul_eq_mul] at hv
  have e₁ := sign_mul r₁ (Module.Ray.someVector (-o) v)
  have e₂ := sign_mul r₂ (-Module.Ray.someVector o v)
  rw [sign_pos h₁, one_mul] at e₁
  rw [sign_pos h₂, one_mul, Left.sign_neg] at e₂
  rw [Orientation.frameSign, Orientation.frameSign, ← e₁, hv, e₂, SignType.coe_neg]

/-- Frame signs are `-1`, `0` or `1`: two of them less than `1` apart agree. -/
lemma Orientation.frameSign_eq_of_abs_sub_lt_one {o₁ o₂ : Orientation K E ι}
    {v w : ι → E} (h : |o₁.frameSign v - o₂.frameSign w| < 1) :
    o₁.frameSign v = o₂.frameSign w := by
  unfold Orientation.frameSign at h ⊢
  generalize SignType.sign (Module.Ray.someVector o₁ v) = s at h ⊢
  generalize SignType.sign (Module.Ray.someVector o₂ w) = t at h ⊢
  cases s <;> cases t <;> first | rfl | norm_num at h

/-- The frame sign of the orientation of a nonzero top-degree map is the sign of its value:
`rayOfNeZero K a h` orients exactly the frames on which `a` is positive. -/
lemma Orientation.frameSign_rayOfNeZero (a : E [⋀^ι]→ₗ[K] K) (h : a ≠ 0) (v : ι → E) :
    Orientation.frameSign (rayOfNeZero K a h) v = (SignType.sign (a v) : K) := by
  obtain ⟨r₁, r₂, h₁, h₂, hr⟩ := ((ray_eq_iff (Module.Ray.someVector_ne_zero
    (rayOfNeZero K a h : Orientation K E ι)) h).1
      (by rw [Module.Ray.someVector_ray])).exists_pos (Module.Ray.someVector_ne_zero _) h
  have hv := congrArg (fun b : E [⋀^ι]→ₗ[K] K ↦ b v) hr
  simp only [smul_apply, smul_eq_mul] at hv
  have e₁ := sign_mul r₁ (Module.Ray.someVector (rayOfNeZero K a h : Orientation K E ι) v)
  have e₂ := sign_mul r₂ (a v)
  rw [sign_pos h₁, one_mul] at e₁
  rw [sign_pos h₂, one_mul] at e₂
  rw [Orientation.frameSign, ← e₁, hv, e₂]

/-- The frame sign against a basis orientation is the sign of the basis determinant. -/
lemma Module.Basis.frameSign_orientation [Fintype ι] [DecidableEq ι] (b : Basis ι K E)
    (v : ι → E) : b.orientation.frameSign v = (SignType.sign (b.det v) : K) :=
  Orientation.frameSign_rayOfNeZero b.det b.det_ne_zero v

/-- A frame of nonzero sign against an orientation is linearly independent. -/
lemma Orientation.linearIndependent_of_frameSign_ne_zero (o : Orientation K E ι)
    {v : ι → E} (h : o.frameSign v ≠ 0) : LinearIndependent K v := by
  by_contra hv
  exact h (by rw [Orientation.frameSign, AlternatingMap.map_linearDependent _ v hv, sign_zero,
    SignType.coe_zero])

section Real

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- A top-degree scalar alternating map scales by `det L` under `L`. -/
lemma AlternatingMap.apply_comp_eq_det_mul [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n)]
    (a : E [⋀^Fin n]→ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] E) (b : Fin n → E) :
    a (⇑L ∘ b) = LinearMap.det L * a b := by
  rw [AlternatingMap.eq_smul_basis_det (e := Module.finBasisOfFinrankEq ℝ E Fact.out) a]
  simp only [smul_apply, Basis.det_comp, smul_eq_mul]
  ring

/-- An orientation is determined by its sign on one basis. -/
lemma Orientation.eq_of_frameSign_eq [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n)]
    {o₁ o₂ : Orientation ℝ E (Fin n)} (e : Basis (Fin n) ℝ E)
    (h : o₁.frameSign e = o₂.frameSign e) : o₁ = o₂ := by
  rcases o₁.eq_or_eq_neg o₂ ((Fintype.card_fin n).trans (Fact.out : finrank ℝ E = n).symm)
    with h' | h'
  · exact h'
  · rw [h', Orientation.frameSign_neg] at h
    exact absurd (by linarith) (o₂.frameSign_ne_zero e)

section Hyperplane

variable [FiniteDimensional ℝ E] {E₁ : Type*} [AddCommGroup E₁] [Module ℝ E₁] {k : ℕ}

/-- The frame sign of an outward-first frame: for `L` injective into `ker ℓ` (dimensions `k`,
`k + 1`) and `ℓ n = 1`, the frame `(u, L ∘ w)` has `sign (ℓ u)` times the sign of `(n, L ∘ w)`. -/
lemma Orientation.frameSign_cons_eq_sign_mul (hk : finrank ℝ E = k + 1)
    (hk₁ : finrank ℝ E₁ = k) (o : Orientation ℝ E (Fin (k + 1))) {ℓ : E →ₗ[ℝ] ℝ} {n : E}
    (hn : ℓ n = 1) {L : E₁ →ₗ[ℝ] E} (hL : Function.Injective L) (hℓL : ∀ w, ℓ (L w) = 0)
    (u : E) (w : Fin k → E₁) :
    o.frameSign (Fin.cons u (⇑L ∘ w)) =
      (SignType.sign (ℓ u) : ℝ) * o.frameSign (Fin.cons n (⇑L ∘ w)) := by
  have hℓ : ℓ ≠ 0 := fun h ↦ zero_ne_one (by rw [← hn, h, LinearMap.zero_apply] : (0 : ℝ) = 1)
  have : Module.Finite ℝ E₁ := Module.Finite.of_injective L hL
  obtain ⟨w', hw'⟩ := LinearMap.exists_apply_eq_of_injective hk hk₁ hℓ hL hℓL
    (v := u - ℓ u • n) (by simp [hn])
  have hdep : ¬ LinearIndependent ℝ (Fin.cons (L w') (⇑L ∘ w) : Fin (k + 1) → E) := fun hli ↦ by
    rw [← Fin.comp_cons] at hli
    simpa [hk₁] using (LinearIndependent.of_comp L hli).fintype_card_le_finrank
  have hsplit : ℓ u • n + L w' = u := by rw [hw']; abel
  have h1 := (Module.Ray.someVector o).toMultilinearMap.cons_add (⇑L ∘ w) (ℓ u • n) (L w')
  have h2 := (Module.Ray.someVector o).toMultilinearMap.cons_smul (⇑L ∘ w) (ℓ u) n
  simp only [AlternatingMap.coe_multilinearMap, RingHom.id_apply] at h1 h2
  rw [hsplit, h2, (Module.Ray.someVector o).map_linearDependent _ hdep, add_zero, smul_eq_mul]
    at h1
  rw [Orientation.frameSign, Orientation.frameSign, h1, sign_mul, SignType.coe_mul]

/-- The orientation induced on a hyperplane by an outward-first normal: for `L` injective into
`ker ℓ` (dimensions `k`, `k + 1`) and `ℓ n = 1`, some orientation of `E₁` has frame sign
`o.frameSign (n, L ∘ w)` on every frame `w`. -/
lemma Orientation.exists_frameSign_eq_frameSign_cons (hk : finrank ℝ E = k + 1)
    (hk₁ : finrank ℝ E₁ = k) (o : Orientation ℝ E (Fin (k + 1))) {ℓ : E →ₗ[ℝ] ℝ} {n : E}
    (hn : ℓ n = 1) {L : E₁ →ₗ[ℝ] E} (hL : Function.Injective L) (hℓL : ∀ w, ℓ (L w) = 0) :
    ∃ ξ : Orientation ℝ E₁ (Fin k), ∀ w, ξ.frameSign w = o.frameSign (Fin.cons n (⇑L ∘ w)) := by
  have : Module.Finite ℝ E₁ := Module.Finite.of_injective L hL
  set a : E₁ [⋀^Fin k]→ₗ[ℝ] ℝ := ((Module.Ray.someVector o).curryLeft n).compLinearMap L
  have ha : ∀ w, a w = Module.Ray.someVector o (Fin.cons n (⇑L ∘ w)) := fun w ↦ rfl
  set b₁ := finBasisOfFinrankEq ℝ E₁ hk₁
  have hli : LinearIndependent ℝ (Fin.cons n (⇑L ∘ b₁) : Fin (k + 1) → E) := by
    refine linearIndependent_finCons.2 ⟨b₁.linearIndependent.map' L
      (LinearMap.ker_eq_bot.2 hL), fun hspan ↦ one_ne_zero (α := ℝ) ?_⟩
    rw [← hn]
    exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hℓL (b₁ i)) :
      Submodule.span ℝ (Set.range (⇑L ∘ b₁)) ≤ LinearMap.ker ℓ) hspan
  have hne : a ≠ 0 := fun h0 ↦ o.someVector_apply_basis_ne_zero
    (basisOfLinearIndependentOfCardEqFinrank hli (by simp [hk])) (by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank, ← ha, h0, zero_apply])
  refine ⟨rayOfNeZero ℝ a hne, fun w ↦ ?_⟩
  obtain ⟨r₁, r₂, h₁, h₂, h⟩ := ((ray_eq_iff (Module.Ray.someVector_ne_zero
    (rayOfNeZero ℝ a hne)) hne).1 (by rw [Module.Ray.someVector_ray])).exists_pos
    (Module.Ray.someVector_ne_zero _) hne
  have hv := congrArg (fun f : E₁ [⋀^Fin k]→ₗ[ℝ] ℝ ↦ f w) h
  simp only [smul_apply, smul_eq_mul] at hv
  have e₁ := sign_mul r₁ (Module.Ray.someVector (rayOfNeZero ℝ a hne) w)
  have e₂ := sign_mul r₂ (a w)
  rw [sign_pos h₁, one_mul] at e₁
  rw [sign_pos h₂, one_mul] at e₂
  rw [Orientation.frameSign, Orientation.frameSign, ← e₁, hv, e₂, ha]

end Hyperplane

end Real
