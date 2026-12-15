/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricContraction
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Alternating.Curry
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# The pairing of alternating forms induced by a pseudo-inner product

On a finite-dimensional real pseudo-inner product space `E`, of any signature, a continuous
bilinear pairing `B : F × G → H` of the values and the metric induce a continuous bilinear pairing
of `n`-forms, `ContinuousAlternatingMap.metricPairing B n`:
`⟪α, β⟫₀ = B(α(), β())` and `⟪α, β⟫_{n+1} = (n + 1)⁻¹ g^{ab} ⟪ι_{eₐ} α, ι_{e_b} β⟫ₙ`,
where `ι_u α = α.curryLeft u`.

## i. Overview

In a basis `bᵢ` with metric dual basis `bⁱ` this is
`⟪α, β⟫ₙ = (n!)⁻¹ ∑_{i₁ … iₙ} B(α(b_{i₁}, …, b_{iₙ}), β(b^{i₁}, …, b^{iₙ}))`
(`metricPairing_eq_sum`). On one-forms it is the inverse metric on covectors
(`metricPairing_ofSubsingleton`). The factor `(n!)⁻¹` matches Mathlib's normalization of
`alternatizeUncurryFin` and `extDeriv`, which carry no factor `1/n!`: with it the exterior
derivative satisfies the pointwise identity
`⟪alternatizeUncurryFin f, β⟫_{n+1} = g^{ab} ⟪f(eₐ), ι_{e_b} β⟫ₙ`
(`metricPairing_alternatizeUncurryFin`), the algebraic half of the formal adjointness of `d` and the
codifferential, and it is the normalization under which decomposable forms pair by the Gram
determinant `det(g⁻¹(αᵢ, βⱼ))` (that identity is not stated here). In a Euclidean space the pairing
by an inner product of the values is positive definite (`metricPairing_innerSL_self_nonneg`,
`metricPairing_innerSL_self_eq_zero_iff`); in mixed signature positivity can fail, in degree one
on `⟪v, ·⟫` for a nonzero spacelike `v` (`metricPairing_ofSubsingleton_pseudoInnerSL_self_neg`).

* `ContinuousAlternatingMap.curryLeftPairing`: `(α, β) ↦ ((v, u) ↦ P(ι_u α, ι_v β))`.
* `ContinuousAlternatingMap.metricPairing B n`: the induced pairing of `n`-forms.

**Implementation notes**

The values are paired by an arbitrary continuous bilinear map `B : F →L[ℝ] G →L[ℝ] H`, so one
definition covers real forms (`B` the product), forms with values in a Lie algebra with an
invariant inner product (`B = innerSL ℝ`), and complex forms with the Hermitian product
(`B (a, b) = conj a * b`, real-bilinear). Beats lgt's frame sums and Mathlib's exterior-power
form `LinearMap.BilinForm.exteriorPower` (scalar-valued, on multivectors) by pairing continuous
alternating maps with values in arbitrary normed spaces, frame-free.

## ii. Key results

* `ContinuousAlternatingMap.metricPairing_succ_apply`: the frame-free recursion.
* `ContinuousAlternatingMap.metricPairing_succ_eq_sum`: the recursion in any basis.
* `ContinuousAlternatingMap.metricPairing_eq_sum`: the full contraction in any basis,
  `⟪α, β⟫ₙ = (n!)⁻¹ ∑_I B(α(b_I), β(b^I))`.
* `ContinuousAlternatingMap.metricPairing_alternatizeUncurryFin`: the pointwise adjointness
  identity `⟪alternatizeUncurryFin f, β⟫_{n+1} = g^{ab} ⟪f(eₐ), ι_{e_b} β⟫ₙ`.

## iii. Table of contents

- A. The pairing of alternating forms induced by a pseudo-inner product

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 2, pp. 82–83 (metric contraction).
-/

/-!
## A. The pairing of alternating forms induced by a pseudo-inner product
-/

@[expose] public section

open Module PseudoInnerProductSpace

noncomputable section

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoInnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

namespace ContinuousAlternatingMap

/-- The bilinear map `(α, β) ↦ ((v, u) ↦ P(ι_u α, ι_v β))` of `(n+1)`-forms, for a pairing `P`
of `n`-forms. -/
def curryLeftPairing (P : (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] G) →L[ℝ] H) :
    (E [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] (E [⋀^Fin (n + 1)]→L[ℝ] G) →L[ℝ] E →L[ℝ] E →L[ℝ] H :=
  (ContinuousLinearMap.compL ℝ E (E [⋀^Fin n]→L[ℝ] G) (E →L[ℝ] H)).bilinearComp
    (ContinuousLinearMap.precompL E P ∘L
      (curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := n)).toContinuousLinearMap)
    (curryLeftLI (𝕜 := ℝ) (E := E) (F := G) (n := n)).toContinuousLinearMap

omit [PseudoInnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
lemma curryLeftPairing_apply (P : (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] G) →L[ℝ] H)
    (α : E [⋀^Fin (n + 1)]→L[ℝ] F) (β : E [⋀^Fin (n + 1)]→L[ℝ] G) (v u : E) :
    curryLeftPairing P α β v u = P (α.curryLeft u) (β.curryLeft v) :=
  rfl

/-- The pairing of `n`-forms induced by the metric and a pairing `B` of the values:
`⟪α, β⟫₀ = B(α(), β())` and `⟪α, β⟫_{n+1} = (n + 1)⁻¹ g^{ab} ⟪ι_{eₐ} α, ι_{e_b} β⟫ₙ`. -/
def metricPairing (B : F →L[ℝ] G →L[ℝ] H) :
    (n : ℕ) → (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] G) →L[ℝ] H
  | 0 => B.bilinearComp
      ((constOfIsEmptyLIE (𝕜 := ℝ) (E := E) (ι := Fin 0) (F := F)).symm.toContinuousLinearEquiv :
        (E [⋀^Fin 0]→L[ℝ] F) →L[ℝ] F)
      ((constOfIsEmptyLIE (𝕜 := ℝ) (E := E) (ι := Fin 0) (F := G)).symm.toContinuousLinearEquiv :
        (E [⋀^Fin 0]→L[ℝ] G) →L[ℝ] G)
  | n + 1 => ((n : ℝ) + 1)⁻¹ •
      ContinuousLinearMap.compL ℝ (E [⋀^Fin (n + 1)]→L[ℝ] G) (E →L[ℝ] E →L[ℝ] H) H
        (metricContractionCLM ℝ E H) ∘L curryLeftPairing (metricPairing B n)

variable (B : F →L[ℝ] G →L[ℝ] H)

/-- On `0`-forms the pairing is `B` on the values. -/
@[simp]
lemma metricPairing_zero_apply (α : E [⋀^Fin 0]→L[ℝ] F) (β : E [⋀^Fin 0]→L[ℝ] G) :
    metricPairing B 0 α β = B (α 0) (β 0) :=
  rfl

/-- The frame-free recursion: `⟪α, β⟫_{n+1} = (n + 1)⁻¹ g^{ab} ⟪ι_{eₐ} α, ι_{e_b} β⟫ₙ`. -/
lemma metricPairing_succ_apply (α : E [⋀^Fin (n + 1)]→L[ℝ] F)
    (β : E [⋀^Fin (n + 1)]→L[ℝ] G) :
    metricPairing B (n + 1) α β = ((n : ℝ) + 1)⁻¹ • metricContraction
      ((metricPairing B n).bilinearComp α.curryLeft β.curryLeft).toLinearMap₁₂ := by
  rw [← metricContraction_flip]
  rfl

/-- The recursion in a basis `bᵢ` with metric dual basis `bⁱ`:
`⟪α, β⟫_{n+1} = (n + 1)⁻¹ ∑ᵢ ⟪ι_{bᵢ} α, ι_{bⁱ} β⟫ₙ`. -/
lemma metricPairing_succ_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (α : E [⋀^Fin (n + 1)]→L[ℝ] F) (β : E [⋀^Fin (n + 1)]→L[ℝ] G) :
    metricPairing B (n + 1) α β = ((n : ℝ) + 1)⁻¹ • ∑ i, metricPairing B n (α.curryLeft (b i))
      (β.curryLeft (metricForm.dualBasis toBilinForm_nondegenerate b i)) := by
  rw [metricPairing_succ_apply, metricContraction_eq_sum b]
  rfl

/-- The recursion in a basis, with the metric dual basis in the first form:
`⟪α, β⟫_{n+1} = (n + 1)⁻¹ ∑ᵢ ⟪ι_{bⁱ} α, ι_{bᵢ} β⟫ₙ`. -/
lemma metricPairing_succ_eq_sum_dualBasis_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) (α : E [⋀^Fin (n + 1)]→L[ℝ] F) (β : E [⋀^Fin (n + 1)]→L[ℝ] G) :
    metricPairing B (n + 1) α β = ((n : ℝ) + 1)⁻¹ • ∑ i, metricPairing B n
      (α.curryLeft (metricForm.dualBasis toBilinForm_nondegenerate b i)) (β.curryLeft (b i)) := by
  rw [metricPairing_succ_apply, metricContraction_eq_sum_dualBasis_left b]
  rfl

/-- On one-forms the pairing is the metric contraction `g^{ab} B(α(eₐ), β(e_b))`, the inverse metric
on covectors when `B` is the product. -/
lemma metricPairing_ofSubsingleton (α : E →L[ℝ] F) (β : E →L[ℝ] G) :
    metricPairing B 1 (ofSubsingleton ℝ E F (0 : Fin 1) α)
      (ofSubsingleton ℝ E G (0 : Fin 1) β) =
        metricContraction (B.bilinearComp α β).toLinearMap₁₂ := by
  rw [metricPairing_succ_apply, Nat.cast_zero, zero_add, inv_one, one_smul]
  rfl

/-- The real one-forms `⟪v, ·⟫` and `⟪w, ·⟫` pair to `⟪v, w⟫`: the pairing of covectors is the
inverse metric, of either sign in mixed signature. -/
lemma metricPairing_ofSubsingleton_pseudoInnerSL (v w : E) :
    metricPairing (ContinuousLinearMap.mul ℝ ℝ) 1
      (ofSubsingleton ℝ E ℝ (0 : Fin 1) (pseudoInnerSL (𝕜 := ℝ) v))
      (ofSubsingleton ℝ E ℝ (0 : Fin 1) (pseudoInnerSL (𝕜 := ℝ) w)) = pseudoInner ℝ v w := by
  set b := Module.finBasis ℝ E
  rw [metricPairing_ofSubsingleton, metricContraction_eq_sum b, ← metricForm_apply]
  conv_rhs => rw [← (metricForm.dualBasis toBilinForm_nondegenerate b).sum_repr v]
  rw [_root_.map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.map_smul, LinearMap.smul_apply, LinearMap.BilinForm.dualBasis_repr_apply, smul_eq_mul,
    metricForm_apply, metricForm_apply, real_pseudoInner_comm w]
  rfl

/-- **Positivity fails in mixed signature**, already in degree one: `⟪v, ·⟫` pairs with itself to
`⟪v, v⟫ < 0` for a nonzero spacelike `v`. -/
lemma metricPairing_ofSubsingleton_pseudoInnerSL_self_neg {v : E} (hv : pseudoInner ℝ v v < 0) :
    metricPairing (ContinuousLinearMap.mul ℝ ℝ) 1
      (ofSubsingleton ℝ E ℝ (0 : Fin 1) (pseudoInnerSL (𝕜 := ℝ) v))
      (ofSubsingleton ℝ E ℝ (0 : Fin 1) (pseudoInnerSL (𝕜 := ℝ) v)) < 0 := by
  rwa [metricPairing_ofSubsingleton_pseudoInnerSL]

/-- The pairing in a basis `bᵢ` with metric dual basis `bⁱ`:
`⟪α, β⟫ₙ = (n!)⁻¹ ∑_{i₁ … iₙ} B(α(b_{i₁}, …, b_{iₙ}), β(b^{i₁}, …, b^{iₙ}))`, the contraction of
all slots normalized by `n!`. -/
lemma metricPairing_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    ∀ (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G),
      metricPairing B n α β = ((n.factorial : ℕ) : ℝ)⁻¹ • ∑ I : Fin n → ι,
        B (α (b ∘ I)) (β (metricForm.dualBasis toBilinForm_nondegenerate b ∘ I))
  | 0, α, β => by
    rw [metricPairing_zero_apply, Fintype.sum_unique, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, Subsingleton.elim (b ∘ (default : Fin 0 → ι)) 0, Subsingleton.elim
        (metricForm.dualBasis toBilinForm_nondegenerate b ∘ (default : Fin 0 → ι)) 0]
  | n + 1, α, β => by
    rw [metricPairing_succ_eq_sum B b, ← (Fin.consEquiv fun _ ↦ ι).sum_comp,
      Fintype.sum_prod_type]
    simp only [metricPairing_eq_sum b n, ← Finset.smul_sum, smul_smul, Fin.consEquiv_apply,
      Fin.comp_cons]
    refine congrArg₂ (· • ·) ?_ rfl
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_succ]

/-- Swapping the forms swaps the slots of `B`: `⟪β, α⟫_{Bᵀ} = ⟪α, β⟫_B`. -/
lemma metricPairing_flip :
    ∀ (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G),
      metricPairing B.flip n β α = metricPairing B n α β
  | 0, α, β => rfl
  | n + 1, α, β => by
    rw [metricPairing_succ_apply, metricPairing_succ_apply, ← metricContraction_flip]
    congr 2
    ext u v
    exact metricPairing_flip n _ _

/-- The pairing is natural in the pairing of the values: `⟪α, β⟫_{L ∘ B} = L ⟪α, β⟫_B`. -/
lemma metricPairing_compL {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℝ H']
    (L : H →L[ℝ] H') :
    ∀ (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G),
      metricPairing (ContinuousLinearMap.compL ℝ G H H' L ∘L B) n α β = L (metricPairing B n α β)
  | 0, α, β => rfl
  | n + 1, α, β => by
    rw [metricPairing_succ_eq_sum B (Module.finBasis ℝ E),
      metricPairing_succ_eq_sum _ (Module.finBasis ℝ E), map_smul, _root_.map_sum]
    simp only [metricPairing_compL L n]

/-- **The pointwise adjointness identity**, in a basis `bᵢ` with metric dual basis `bⁱ`:
`⟪alternatizeUncurryFin f, β⟫_{n+1} = ∑ᵢ ⟪f(bᵢ), ι_{bⁱ} β⟫ₙ`. -/
lemma metricPairing_alternatizeUncurryFin_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) :
    ∀ (n : ℕ) (f : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin (n + 1)]→L[ℝ] G),
      metricPairing B (n + 1) (alternatizeUncurryFin f) β = ∑ i, metricPairing B n (f (b i))
        (β.curryLeft (metricForm.dualBasis toBilinForm_nondegenerate b i))
  | 0, f, β => by
    rw [metricPairing_succ_eq_sum B b]
    simp only [curryLeft_alternatizeUncurryFin_fin_zero, Nat.cast_zero, zero_add, inv_one,
      one_smul]
  | m + 1, f, β => by
    set d := metricForm.dualBasis (V := E) toBilinForm_nondegenerate b with hd
    have hsum (X : E [⋀^Fin (m + 1)]→L[ℝ] F) (Y : E [⋀^Fin (m + 1)]→L[ℝ] G) :
        ∑ i, metricPairing B m (X.curryLeft (b i)) (Y.curryLeft (d i)) =
          ((m : ℝ) + 1) • metricPairing B (m + 1) X Y := by
      rw [metricPairing_succ_eq_sum B b, ← hd, smul_smul, mul_inv_cancel₀ (by positivity),
        one_smul]
    have hterm (i : ι) : metricPairing B (m + 1)
        (alternatizeUncurryFin (((curryLeftLI (𝕜 := ℝ) (E := E) (F := F)
          (n := m)).toContinuousLinearMap ∘L f).flip (b i))) (β.curryLeft (d i)) =
        -∑ j, metricPairing B m ((f (b j)).curryLeft (b i))
          ((β.curryLeft (d j)).curryLeft (d i)) := by
      rw [metricPairing_alternatizeUncurryFin_eq_sum b m, ← hd, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [curryLeft_curryLeft_swap β (d i) (d j), map_neg]
      rfl
    have hc : (((m + 1 : ℕ) : ℝ) + 1)⁻¹ + (((m + 1 : ℕ) : ℝ) + 1)⁻¹ * ((m : ℝ) + 1) = 1 := by
      rw [← mul_one_add, Nat.cast_succ, add_comm 1, inv_mul_cancel₀ (by positivity)]
    rw [metricPairing_succ_eq_sum B b, ← hd]
    simp only [curryLeft_alternatizeUncurryFin, map_sub, _root_.sub_apply, hterm, sub_neg_eq_add,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ metricPairing B m ((f (b j)).curryLeft (b i))
      ((β.curryLeft (d j)).curryLeft (d i)))]
    simp only [hsum]
    rw [← Finset.smul_sum, smul_add, smul_smul, ← add_smul, hc, one_smul]

/-- **The pointwise adjointness identity**: `⟪alternatizeUncurryFin f, β⟫_{n+1}` is the metric
contraction `g^{ab} ⟪f(eₐ), ι_{e_b} β⟫ₙ`. -/
lemma metricPairing_alternatizeUncurryFin (f : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F)
    (β : E [⋀^Fin (n + 1)]→L[ℝ] G) :
    metricPairing B (n + 1) (alternatizeUncurryFin f) β =
      metricContraction ((metricPairing B n).bilinearComp f β.curryLeft).toLinearMap₁₂ := by
  rw [metricPairing_alternatizeUncurryFin_eq_sum B (Module.finBasis ℝ E),
    metricContraction_eq_sum (Module.finBasis ℝ E)]
  rfl

section InnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- In an orthonormal basis, the pairing of forms by the inner product of the values is
`(n!)⁻¹ ∑_I ⟪α(b_I), β(b_I)⟫`. -/
lemma metricPairing_innerSL_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ V) (n : ℕ) (α β : V [⋀^Fin n]→L[ℝ] W) :
    metricPairing (innerSL ℝ) n α β =
      ((n.factorial : ℕ) : ℝ)⁻¹ * ∑ I : Fin n → ι, inner ℝ (α (b ∘ I)) (β (b ∘ I)) := by
  rw [metricPairing_eq_sum _ b.toBasis, dualBasis_toBasis_orthonormalBasis, smul_eq_mul,
    OrthonormalBasis.coe_toBasis]
  rfl

/-- In a Euclidean space the pairing of forms by the inner product of the values is positive
semidefinite. In mixed signature positivity can fail, depending on the degree: in degree `0` the
pairing is `B(α(), α())` (`metricPairing_zero_apply`), still nonnegative; in degree one it is the
inverse metric on covectors, negative on `⟪v, ·⟫` for a nonzero spacelike `v`
(`metricPairing_ofSubsingleton_pseudoInnerSL_self_neg`); on top forms it has the sign `(-1)^s` of
the index `s` (`metricPairing_hodgeStar`), positive in signature `(+, -, -)`. -/
lemma metricPairing_innerSL_self_nonneg (n : ℕ) (α : V [⋀^Fin n]→L[ℝ] W) :
    0 ≤ metricPairing (innerSL ℝ) n α α := by
  rw [metricPairing_innerSL_eq_sum (stdOrthonormalBasis ℝ V)]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun I _ ↦ real_inner_self_nonneg)

/-- In a Euclidean space the pairing of forms by the inner product of the values is definite. -/
lemma metricPairing_innerSL_self_eq_zero_iff {n : ℕ} {α : V [⋀^Fin n]→L[ℝ] W} :
    metricPairing (innerSL ℝ) n α α = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, _root_.map_zero]⟩
  set b := stdOrthonormalBasis ℝ V
  rw [metricPairing_innerSL_eq_sum b, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at h
  have hsum := h.resolve_left (Nat.factorial_ne_zero n)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun I _ ↦ real_inner_self_nonneg] at hsum
  refine toAlternatingMap_injective (b.toBasis.ext_alternating fun I _ ↦ ?_)
  have hI := inner_self_eq_zero.1 (hsum I (Finset.mem_univ _))
  simpa [Function.comp_def] using hI

end InnerProductSpace

end ContinuousAlternatingMap
