/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.ExteriorPower.HodgeStar

/-!
# The interior product on exterior powers

For a linear form `d : Module.Dual R M` on a module over a commutative ring, the interior product
`exteriorPower.contractLeft n d : ⋀[R]^(n+1) M →ₗ[R] ⋀[R]^n M` is Mathlib's contraction
`CliffordAlgebra.contractLeft d` of the exterior algebra (the Clifford algebra of the zero form),
restricted to the graded pieces it maps one into the other.

## i. Overview

On decomposables it is
`ι_d (v₀ ∧ ⋯ ∧ vₙ) = ∑ᵢ (-1)^i d(vᵢ) v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₙ` (`contractLeft_ιMulti`). Its partner is
left multiplication by a vector, `exteriorPower.ιMul R n v : ⋀[R]^n M →ₗ[R] ⋀[R]^(n+1) M`, and the
two are adjoint for the form a bilinear form induces on exterior powers:
`B^n(x, ι_{B v} y) = B^(n+1)(v ∧ x, y)` (`LinearMap.BilinForm.exteriorPower_apply_contractLeft`),
by the expansion of the Gram determinant along its first column. For a bijective form and a
volume, Mathlib's Hodge star intertwines them: `ι_{Bᵀ v} (★x) = (-1)^j ★(v ∧ x)` for `x` of degree
`j` (`exteriorPower.contractLeft_hodgeStar`).

* `exteriorPower.contractLeft n`: the interior product `⋀^(n+1) M → ⋀^n M`, bilinear in the form.
* `exteriorPower.ιMul R n`: left multiplication `x ↦ v ∧ x`, `⋀^n M → ⋀^(n+1) M`.

**Implementation notes**

The interior product is the restriction of Mathlib's `CliffordAlgebra.contractLeft`, not a second
contraction; the open Mathlib PR #43708 defines the Koszul differential `koszulComplex.d φ n` by the
formula of `contractLeft_eq_alternatingMapLinearEquiv`, so the two agree. Every statement holds
over any commutative ring and for any bilinear form, symmetric or not: adjointness needs no
nondegeneracy, and the Hodge star relation no discriminant. Beats Mathlib (no interior product on
exterior powers at this pin) and the coordinate interior products of the physics libraries by a
basis-free contraction with its adjointness and its Hodge star relation over any commutative ring.

## ii. Key results

* `ExteriorAlgebra.involute_eq_of_mem_exteriorPower`: the grade involution is `(-1)^n` on `⋀^n`.
* `ExteriorAlgebra.mul_anticomm_of_mem_exteriorPower`: graded commutativity of the wedge product.
* `ExteriorAlgebra.contractLeft_mul_of_mem_exteriorPower`: the graded Leibniz rule
  `ι_d (x ∧ y) = ι_d x ∧ y + (-1)^k x ∧ ι_d y` for `x` of degree `k`.
* `exteriorPower.contractLeft_ιMulti`, `exteriorPower.contractLeft_contractLeft`,
  `exteriorPower.contractLeft_comm`: evaluation on decomposables, `ι_d ∘ ι_d = 0`, and
  anticommutativity.
* `exteriorPower.contractLeft_eq_alternatingMapLinearEquiv`: the interior product is the
  linearization of `AlternatingMap.alternatizeUncurryFin (d.smulRight (ιMulti R n))`.
* `exteriorPower.alternatingMapLinearEquiv_alternatizeUncurryFin_smulRight`: the wedge `d ∧ f` of
  a linear form with an alternating map, read on `⋀^(n+1) M`, is `f` read on `⋀^n M` after `ι_d`.
* `exteriorPower.contractLeft_ιMul`: the Cartan–Koszul identity `ι_d (v ∧ x) = d(v) x - v ∧ ι_d x`.
* `LinearMap.BilinForm.exteriorPower_apply_contractLeft`: adjointness of `ι_{B v}` and `v ∧ ·`.
* `exteriorPower.contractLeft_hodgeStar`: the Hodge star intertwines `ι` and `v ∧ ·`.

## iii. Table of contents

- A. The interior product on exterior powers

## iv. References

* N. Bourbaki, *Algebra I*, Chapter III, §11, no. 9 (the inner product `z* ⌟ t` of `⋀(M)` by
  `⋀(M*)`, an antiderivation) and no. 11, Proposition 12 (`⋀^p` and `⋀^(n-p)` dual through the inner
  product with a volume).
* D. Grinberg, *The Clifford algebra and the Chevalley map: a computational approach* (2016),
  Theorems 6–8 (Mathlib's `contractLeft_ι_mul`, `contractLeft_contractLeft`, `contractLeft_comm`).
-/

/-!
## A. The interior product on exterior powers
-/

@[expose] public section

noncomputable section

open Function Module

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

namespace ExteriorAlgebra

/-- The grade involution is `(-1)^n` on decomposables of degree `n`. -/
@[simp]
lemma involute_ιMulti {n : ℕ} (v : Fin n → M) :
    CliffordAlgebra.involute (ιMulti R n v) = (-1 : R) ^ n • ιMulti R n v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ιMulti_succ_apply, map_mul, CliffordAlgebra.involute_ι, ih, mul_smul_comm, neg_mul,
      pow_succ, mul_neg_one, neg_smul, ← smul_neg]

/-- The grade involution is `(-1)^n` on the `n`-th exterior power. -/
lemma involute_eq_of_mem_exteriorPower {n : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) : CliffordAlgebra.involute x = (-1 : R) ^ n • x := by
  rw [← ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    exact involute_ιMulti v
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a _ _ hx => rw [map_smul, hx, smul_comm]

/-- **Graded commutativity**: `x ∧ y = (-1)^(i j) y ∧ x` for `x` of degree `i` and `y` of
degree `j`. -/
lemma mul_anticomm_of_mem_exteriorPower {i j : ℕ} {x y : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^i M) (hy : y ∈ ⋀[R]^j M) : x * y = (-1 : R) ^ (i * j) • (y * x) := by
  rw [← ιMulti_span_fixedDegree] at hx hy
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      rw [ιMulti_mul_ιMulti_anticomm, Units.smul_def, ← Int.cast_smul_eq_zsmul R,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Nat.mul_comm]
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add, hx, hy, add_mul, smul_add]
    | smul a _ _ hx => rw [mul_smul_comm, hx, smul_mul_assoc, smul_comm]
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_mul, hx, hy, mul_add, smul_add]
  | smul a _ _ hx => rw [smul_mul_assoc, hx, mul_smul_comm, smul_comm]

/-- A vector lies in the first exterior power. -/
lemma ι_mem_exteriorPower_one (v : M) : ι R v ∈ ⋀[R]^1 M := by
  rw [exteriorPower, pow_one]
  exact LinearMap.mem_range_self _ v

/-- Left multiplication by a vector raises the degree by one. -/
lemma ι_mul_mem_exteriorPower (v : M) {n : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M) :
    ι R v * x ∈ ⋀[R]^(n + 1) M := by
  rw [exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) hx

/-- The contraction of a decomposable: `ι_d (v₀ ∧ ⋯ ∧ vₙ) = ∑ᵢ (-1)^i d(vᵢ) v₀ ∧ ⋯ v̂ᵢ ⋯ ∧ vₙ`. -/
lemma contractLeft_ιMulti (d : Module.Dual R M) {n : ℕ} (v : Fin (n + 1) → M) :
    CliffordAlgebra.contractLeft d (ιMulti R (n + 1) v) =
      ∑ i : Fin (n + 1), ((-1 : R) ^ (i : ℕ) * d (v i)) • ιMulti R n (i.removeNth v) := by
  induction n with
  | zero =>
    rw [ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul, ιMulti_zero_apply,
      CliffordAlgebra.contractLeft_one, mul_zero, sub_zero, Fin.sum_univ_one, Fin.val_zero,
      pow_zero, one_mul, ιMulti_zero_apply]
  | succ n ih =>
    have hremove (i : Fin (n + 1)) :
        i.succ.removeNth v = Matrix.vecCons (v 0) (i.removeNth (Matrix.vecTail v)) := by
      ext j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simp [Fin.removeNth]
      · simp [Fin.removeNth, Matrix.vecTail]
    rw [ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul, ih, sub_eq_add_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · rw [Fin.val_zero, pow_zero, one_mul, Fin.removeNth_zero]
      rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hremove, ιMulti_succ_apply, Matrix.cons_val_zero, Matrix.tail_cons, mul_smul_comm,
        ← neg_smul, Fin.val_succ, pow_succ]
      congr 1
      simp only [Matrix.vecTail, Function.comp_apply]
      ring

/-- The interior product lowers the degree by one. -/
lemma contractLeft_mem_exteriorPower (d : Module.Dual R M) {n : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^(n + 1) M) : CliffordAlgebra.contractLeft d x ∈ ⋀[R]^n M := by
  rw [← ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    rw [contractLeft_ιMulti]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (ιMulti_range R n ⟨_, rfl⟩)
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- **The graded Leibniz rule**: `ι_d (x ∧ y) = ι_d x ∧ y + (-1)^k x ∧ ι_d y` for `x` of
degree `k`. -/
lemma contractLeft_mul_of_mem_exteriorPower (d : Module.Dual R M) {k : ℕ}
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^k M) (y : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft d (x * y) = CliffordAlgebra.contractLeft d x * y +
      (-1 : R) ^ k • (x * CliffordAlgebra.contractLeft d y) := by
  rw [CliffordAlgebra.contractLeft_mul, involute_eq_of_mem_exteriorPower hx, smul_mul_assoc]

end ExteriorAlgebra

namespace exteriorPower

/-- The **interior product** `ι_d : ⋀^(n+1) M → ⋀^n M` by a linear form `d`: Mathlib's contraction
`CliffordAlgebra.contractLeft d` of the exterior algebra, on the graded pieces. -/
def contractLeft (n : ℕ) : Module.Dual R M →ₗ[R] ⋀[R]^(n + 1) M →ₗ[R] ⋀[R]^n M :=
  LinearMap.mk₂ R (fun d x ↦ ⟨CliffordAlgebra.contractLeft d x,
      ExteriorAlgebra.contractLeft_mem_exteriorPower d x.2⟩)
    (fun _ _ _ ↦ Subtype.ext <| by simp) (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp) (fun _ _ _ ↦ Subtype.ext <| by simp)

@[simp]
lemma coe_contractLeft (n : ℕ) (d : Module.Dual R M) (x : ⋀[R]^(n + 1) M) :
    (contractLeft n d x : ExteriorAlgebra R M) = CliffordAlgebra.contractLeft d x :=
  rfl

/-- The interior product of a decomposable:
`ι_d (v₀ ∧ ⋯ ∧ vₙ) = ∑ᵢ (-1)^i d(vᵢ) v₀ ∧ ⋯ v̂ᵢ ⋯ ∧ vₙ`. -/
@[simp]
lemma contractLeft_ιMulti (n : ℕ) (d : Module.Dual R M) (v : Fin (n + 1) → M) :
    contractLeft n d (ιMulti R (n + 1) v) =
      ∑ i : Fin (n + 1), ((-1 : R) ^ (i : ℕ) * d (v i)) • ιMulti R n (i.removeNth v) := by
  ext
  rw [coe_contractLeft, ιMulti_apply_coe, ExteriorAlgebra.contractLeft_ιMulti]
  simp

/-- The interior product is the linearization of the alternatization of `v ↦ d(v) ιMulti`,
the formula by which the open Mathlib PR #43708 defines the Koszul differential. -/
lemma contractLeft_eq_alternatingMapLinearEquiv (n : ℕ) (d : Module.Dual R M) :
    contractLeft n d = alternatingMapLinearEquiv
      (AlternatingMap.alternatizeUncurryFin (d.smulRight (ιMulti R n))) := by
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
    alternatingMapLinearEquiv_apply_ιMulti, contractLeft_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [← Int.cast_smul_eq_zsmul R, smul_smul]

/-- **The wedge of a linear form with an alternating map is the transpose of the interior
product**: `d ∧ f` read on `⋀^(n+1) M` is `f` read on `⋀^n M` after `ι_d`. -/
lemma alternatingMapLinearEquiv_alternatizeUncurryFin_smulRight {n : ℕ} (d : Module.Dual R M)
    (f : M [⋀^Fin n]→ₗ[R] N) :
    alternatingMapLinearEquiv (AlternatingMap.alternatizeUncurryFin (d.smulRight f)) =
      alternatingMapLinearEquiv f ∘ₗ contractLeft n d := by
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
    alternatingMapLinearEquiv_apply_ιMulti, LinearMap.comp_apply, contractLeft_ιMulti, map_sum,
    AlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [← Int.cast_smul_eq_zsmul R, smul_smul]

/-- **The graded Leibniz rule over the wedge product**:
`ι_d (x ∧ y) = ι_d x ∧ y + (-1)^(k+1) x ∧ ι_d y` for `x` of degree `k + 1`, read in the exterior
algebra. -/
lemma coe_contractLeft_wedge {k l : ℕ} (d : Module.Dual R M) (x : ⋀[R]^(k + 1) M)
    (y : ⋀[R]^(l + 1) M) :
    (contractLeft (k + 1 + l) d (wedge R M (k + 1) (l + 1) x y) : ExteriorAlgebra R M) =
      contractLeft k d x * y +
        (-1 : R) ^ (k + 1) • (x * (contractLeft l d y : ExteriorAlgebra R M)) := by
  simp only [coe_contractLeft, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul]
  exact ExteriorAlgebra.contractLeft_mul_of_mem_exteriorPower d x.2 y

/-- **`ι_d ∘ ι_d = 0`.** -/
@[simp]
lemma contractLeft_contractLeft (n : ℕ) (d : Module.Dual R M) (x : ⋀[R]^(n + 2) M) :
    contractLeft n d (contractLeft (n + 1) d x) = 0 := by
  ext
  simp [CliffordAlgebra.contractLeft_contractLeft]

/-- Interior products anticommute: `ι_d ι_{d'} = -ι_{d'} ι_d`. -/
lemma contractLeft_comm (n : ℕ) (d d' : Module.Dual R M) (x : ⋀[R]^(n + 2) M) :
    contractLeft n d (contractLeft (n + 1) d' x) =
      -contractLeft n d' (contractLeft (n + 1) d x) := by
  ext
  simpa using CliffordAlgebra.contractLeft_comm d d' (x : ExteriorAlgebra R M)

/-- On `⋀^1 M ≃ M`, the interior product is evaluation. -/
@[simp]
lemma zeroEquiv_contractLeft (d : Module.Dual R M) (x : ⋀[R]^1 M) :
    zeroEquiv R M (contractLeft 0 d x) = d (oneEquiv R M x) := by
  suffices (zeroEquiv R M).toLinearMap ∘ₗ contractLeft 0 d = d ∘ₗ (oneEquiv R M).toLinearMap from
    LinearMap.congr_fun this x
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp

/-- The interior product is natural: `ι_d ∘ ⋀f = ⋀f ∘ ι_{d ∘ f}`. -/
lemma contractLeft_map (n : ℕ) (f : M →ₗ[R] N) (d : Module.Dual R N) (x : ⋀[R]^(n + 1) M) :
    contractLeft n d (map (n + 1) f x) = map n f (contractLeft n (d ∘ₗ f) x) := by
  suffices contractLeft n d ∘ₗ map (n + 1) f = map n f ∘ₗ contractLeft n (d ∘ₗ f) from
    LinearMap.congr_fun this x
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, map_apply_ιMulti,
    contractLeft_ιMulti, map_sum, map_smul, Function.comp_apply]
  rfl

variable (R) in
/-- Left multiplication `x ↦ v ∧ x` by a vector, `⋀^n M → ⋀^(n+1) M`. -/
def ιMul (n : ℕ) : M →ₗ[R] ⋀[R]^n M →ₗ[R] ⋀[R]^(n + 1) M :=
  LinearMap.mk₂ R (fun v x ↦ ⟨ExteriorAlgebra.ι R v * x,
      ExteriorAlgebra.ι_mul_mem_exteriorPower v x.2⟩)
    (fun _ _ _ ↦ Subtype.ext <| by simp [add_mul]) (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp [mul_add]) (fun _ _ _ ↦ Subtype.ext <| by simp)

@[simp]
lemma coe_ιMul (n : ℕ) (v : M) (x : ⋀[R]^n M) :
    (ιMul R n v x : ExteriorAlgebra R M) = ExteriorAlgebra.ι R v * x :=
  rfl

@[simp]
lemma ιMul_ιMulti (n : ℕ) (v : M) (u : Fin n → M) :
    ιMul R n v (ιMulti R n u) = ιMulti R (n + 1) (Matrix.vecCons v u) := by
  ext
  simp

/-- `v ∧ v ∧ x = 0`. -/
@[simp]
lemma ιMul_ιMul_self (n : ℕ) (v : M) (x : ⋀[R]^n M) :
    ιMul R (n + 1) v (ιMul R n v x) = 0 := by
  ext
  simp [← mul_assoc]

/-- **The Cartan–Koszul identity** `ι_d (v ∧ x) = d(v) x - v ∧ ι_d x`. -/
lemma contractLeft_ιMul (n : ℕ) (d : Module.Dual R M) (v : M) (x : ⋀[R]^(n + 1) M) :
    contractLeft (n + 1) d (ιMul R (n + 1) v x) = d v • x - ιMul R n v (contractLeft n d x) := by
  ext
  simp [CliffordAlgebra.contractLeft_ι_mul]

/-- Left multiplication by a vector is natural: `⋀f (v ∧ x) = f(v) ∧ ⋀f x`. -/
lemma map_ιMul (n : ℕ) (f : M →ₗ[R] N) (v : M) (x : ⋀[R]^n M) :
    map (n + 1) f (ιMul R n v x) = ιMul R n (f v) (map n f x) := by
  ext
  simp [coe_map]

/-- Left multiplication by a vector is Mathlib's `exteriorPower.wedge` with the vector read in
`⋀^1 M`, up to the degree identification `1 + n = n + 1`. -/
lemma coe_ιMul_eq_coe_wedge (n : ℕ) (v : M) (x : ⋀[R]^n M) :
    (ιMul R n v x : ExteriorAlgebra R M) = wedge R M 1 n ((oneEquiv R M).symm v) x := by
  simp [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, oneEquiv_symm_apply]

/-- In degree zero the Cartan–Koszul identity is `ι_d (v ∧ x) = d(v) x`. -/
lemma contractLeft_ιMul_zero (d : Module.Dual R M) (v : M) (x : ⋀[R]^0 M) :
    contractLeft 0 d (ιMul R 0 v x) = d v • x := by
  have hx : (x : ExteriorAlgebra R M) ∈ (1 : Submodule R (ExteriorAlgebra R M)) := by
    simpa [ExteriorAlgebra.exteriorPower, pow_zero] using x.2
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 hx
  ext
  rw [coe_contractLeft, coe_ιMul, Submodule.coe_smul, CliffordAlgebra.contractLeft_ι_mul, ← hr,
    CliffordAlgebra.contractLeft_algebraMap, mul_zero, sub_zero]

end exteriorPower

namespace LinearMap.BilinForm

open exteriorPower

variable (B : LinearMap.BilinForm R M)

/-- **Adjointness of the interior product and the wedge product**:
`B^n(x, ι_{B v} y) = B^(n+1)(v ∧ x, y)` for the forms `B` induces on exterior powers, by the
expansion of the Gram determinant along its first column. -/
lemma exteriorPower_apply_contractLeft (n : ℕ) (v : M) (x : ⋀[R]^n M) (y : ⋀[R]^(n + 1) M) :
    B.exteriorPower n x (contractLeft n (B v) y) = B.exteriorPower (n + 1) (ιMul R n v x) y := by
  suffices (B.exteriorPower n).compl₂ (contractLeft n (B v)) =
      (B.exteriorPower (n + 1)).comp (ιMul R n v) from LinearMap.congr_fun₂ this x y
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (ιMulti_span R n M)]
  rintro ⟨_, ⟨u, rfl⟩⟩
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (ιMulti_span R (n + 1) M)]
  rintro ⟨_, ⟨w, rfl⟩⟩
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, contractLeft_ιMulti, ιMul_ιMulti,
    map_sum, map_smul, bilinForm_ιMulti_ιMulti, smul_eq_mul]
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.submatrix, Matrix.cons_val_succ]
  rfl

/-- Adjointness in the other slot: `B^n(ι_{Bᵀ v} y, x) = B^(n+1)(y, v ∧ x)`. -/
lemma exteriorPower_contractLeft_apply (n : ℕ) (v : M) (x : ⋀[R]^n M) (y : ⋀[R]^(n + 1) M) :
    B.exteriorPower n (contractLeft n (B.flip v) y) x =
      B.exteriorPower (n + 1) y (ιMul R n v x) := by
  rw [← flip_exteriorPower, exteriorPower_apply_contractLeft, flip_exteriorPower]

end LinearMap.BilinForm

namespace exteriorPower

open LinearMap.BilinForm

variable (B : LinearMap.BilinForm R M) (hB : Bijective B) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)

/-- The wedge pairing moves a vector across the left factor with the sign `(-1)^j`. -/
lemma wedgePairing_ιMul {j k : ℕ} (h : j + (k + 1) = finrank R M)
    (v : M) (x : ⋀[R]^j M) (z : ⋀[R]^k M) :
    wedgePairing vol h x (ιMul R k v z) =
      (-1 : R) ^ j * wedgePairing vol (by omega) (ιMul R j v x) z := by
  have h' : j + 1 + k = finrank R M := by omega
  have hcoe : (wedge R M j (k + 1) x (ιMul R k v z) : ExteriorAlgebra R M) =
      (((-1 : R) ^ j • wedge R M (j + 1) k (ιMul R j v x) z : ⋀[R]^(j + 1 + k) M) :
        ExteriorAlgebra R M) := by
    simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, coe_ιMul, SetLike.val_smul,
      ← mul_assoc]
    rw [ExteriorAlgebra.mul_anticomm_of_mem_exteriorPower x.2
      (ExteriorAlgebra.ι_mem_exteriorPower_one v), mul_one, smul_mul_assoc]
  simp only [wedgePairing, LinearMap.compr₂_apply]
  rw [apply_eqRec_eq_apply_eqRec h h' (vol : ⋀[R]^(finrank R M) M →ₗ[R] R) hcoe, map_smul,
    smul_eq_mul]

variable [Module.Finite R M] [Module.Free R M]

/-- **The Hodge star intertwines the interior product and the wedge product**:
`ι_{Bᵀ v} (★x) = (-1)^j ★(v ∧ x)` for `x` of degree `j`, for any bijective bilinear form `B` and
any volume. -/
lemma contractLeft_hodgeStar {j k : ℕ} (h : j + (k + 1) = finrank R M)
    (v : M) (x : ⋀[R]^j M) :
    contractLeft k (B.flip v) (hodgeStar B hB vol h x) =
      (-1 : R) ^ j • hodgeStar B hB vol (l := k) (by omega) (ιMul R j v x) := by
  refine (B.bijective_exteriorPower k hB).injective (LinearMap.ext fun z ↦ ?_)
  rw [exteriorPower_contractLeft_apply, exteriorPower_hodgeStar_eq_wedgePairing, map_smul,
    LinearMap.smul_apply, exteriorPower_hodgeStar_eq_wedgePairing, wedgePairing_ιMul vol h,
    smul_eq_mul]

end exteriorPower
