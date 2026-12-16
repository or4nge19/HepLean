/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricPairing
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.DualBasis
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.ExteriorPower.Basis
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.ExteriorPower.Contraction
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating.Determinant

/-!
# The metric volume form and the Hodge star of an oriented pseudo-inner product space

On a finite-dimensional real pseudo-inner product space `E` of dimension `m` and index `s`, with an
orientation `o`, the metric volume form `PseudoInnerProductSpace.volumeForm o` is the top-degree
continuous alternating map equal to `1` on every positively oriented pseudo-orthonormal basis
(`volumeForm_apply_of_isOrthoᵢ`), in every signature. Its linearization
`PseudoInnerProductSpace.volumeEquiv o : ⋀^m E ≃ₗ ℝ` is the volume that Mathlib's
`exteriorPower.hodgeStar` takes, and the discriminant of the metric against it is `(-1)^s`
(`discr_volumeEquiv`), by Sylvester's law of inertia (`neg_one_pow_index_eq_prod`).

## i. Overview

The Hodge star of `F`-valued forms, `ContinuousAlternatingMap.hodgeStar o hkl`, `k`-forms to
`l`-forms for `l + k = m`, is the transpose of Mathlib's Hodge star on multivectors:
`(⋆β)(w) = (-1)^(k l) β̃(★(w₁ ∧ ⋯ ∧ w_l))`, where `β̃` is `β` read on `⋀^k E`
(`hodgeStar_apply`). The sign makes `⋆` agree with the usual convention `α ∧ ⋆β = ⟪α, β⟫ vol`
(for example `⋆dx = dy` on the oriented Euclidean plane). It inherits from Mathlib's involution
(ported in `PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.ExteriorPower.HodgeStar`)
`⋆⋆ = (-1)^(k l + s)` (`hodgeStar_hodgeStar`), and from Mathlib's isometry
`⟪⋆α, ⋆β⟫ = (-1)^s ⟪α, β⟫` for the metric pairing of forms (`metricPairing_hodgeStar`), through
the pairing in any basis of `⋀ⁿ E` against its dual basis (`metricPairing_eq_sum_dualBasis`).
Insertion of a vector into a Hodge dual is the dual of the wedge with its metric covector,
`ι_v ⋆α = (-1)^k ⋆(v♭ ∧ α)` for a `k`-form `α` (`curryLeft_hodgeStar`), from the interior product
on exterior powers (`exteriorPower.contractLeft_hodgeStar`).

* `PseudoInnerProductSpace.volumeForm o`, `PseudoInnerProductSpace.volumeEquiv o`: the metric
  volume form and the volume on the top exterior power.
* `AlternatingMap.toContinuousAlternatingMap`: an alternating map on a finite-dimensional space
  as a continuous one.
* `ContinuousAlternatingMap.hodgeStar o hkl` and `ContinuousAlternatingMap.hodgeStarEquiv o hkl`
  give the star on `F`-valued forms and its continuous linear equivalence.

**Implementation notes**

Mathlib's `exteriorPower.hodgeStar` works for any bijective bilinear form, so it applies to the
metric of any signature; this file only supplies the metric volume and transports the star to
continuous alternating maps, instead of building a second Hodge star. Beats Mathlib (whose Hodge
star at this pin acts on multivectors and takes the volume as data) and the frame-based stars of
the physics libraries by a frame-free, orientation-only star on vector-valued forms in every
signature.

## ii. Key results

* `PseudoInnerProductSpace.exists_basis_isOrthoᵢ_abs_eq_one`: pseudo-orthonormal bases exist.
* `PseudoInnerProductSpace.neg_one_pow_index_eq_prod`: `(-1)^s = ∏ᵢ ⟪bᵢ, bᵢ⟫` in every
  pseudo-orthonormal basis.
* `PseudoInnerProductSpace.volumeForm_apply_of_isOrthoᵢ`: the volume form is `1` on positively
  oriented pseudo-orthonormal bases.
* `PseudoInnerProductSpace.toAlternatingMap_volumeForm` identifies the Euclidean specialization
  with `Orientation.volumeForm`, including in dimension zero.
* `ContinuousAlternatingMap.hodgeStar_neg_orientation` describes reversal of orientation.
* `PseudoInnerProductSpace.discr_volumeEquiv`: the discriminant is `(-1)^s`.
* `ContinuousAlternatingMap.hodgeStar_hodgeStar`: `⋆⋆ = (-1)^(k l + s)`.
* `ContinuousAlternatingMap.metricPairing_eq_sum_dualBasis`: the pairing of `n`-forms is the
  contraction against the bilinear form the metric induces on `⋀ⁿ E`, in any basis.
* `ContinuousAlternatingMap.metricPairing_hodgeStar`: `⟪⋆α, ⋆β⟫ = (-1)^s ⟪α, β⟫`.
* `ContinuousAlternatingMap.alternatingMapLinearEquiv_alternatizeUncurryFin_smulRight`: the wedge
  `θ ∧ α` of a linear form with a form is the transpose of the interior product `ι_θ`.
* `ContinuousAlternatingMap.curryLeft_hodgeStar`: `ι_v ⋆α = (-1)^k ⋆(v♭ ∧ α)` for a `k`-form `α`.

## iii. Table of contents

- A. The metric volume form and the Hodge star of an oriented pseudo-inner product space
- B. The Hodge star is an isometry up to the sign `(-1)^s`
- C. The Hodge star and insertion

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 2, Lemma 26 (the index is the number of negative signs in an orthonormal
  basis).
-/

/-!
## A. The metric volume form and the Hodge star of an oriented pseudo-inner product space
-/

@[expose] public section

noncomputable section

open Module exteriorPower

namespace PseudoInnerProductSpace

section Basis

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every finite-dimensional pseudo-inner product space has a pseudo-orthonormal basis:
orthogonal, with `⟪bᵢ, bᵢ⟫ = ±1`. -/
lemma exists_basis_isOrthoᵢ_abs_eq_one :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V,
      metricForm.IsOrthoᵢ b ∧ ∀ i, |pseudoInner ℝ (b i) (b i)| = 1 := by
  obtain ⟨v, hv⟩ := exists_basis_inner_eq_zero (V := V)
  have hne := inner_self_ne_zero_of_inner_eq_zero v hv
  have hpos (i : Fin (finrank ℝ V)) : 0 < √|pseudoInner ℝ (v i) (v i)| :=
    Real.sqrt_pos.2 (abs_pos.2 (hne i))
  let w : Fin (finrank ℝ V) → ℝˣ := fun i ↦ Units.mk0 (√|pseudoInner ℝ (v i) (v i)|)⁻¹
    (inv_ne_zero (hpos i).ne')
  refine ⟨v.unitsSMul w, LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [Basis.unitsSMul_apply, Basis.unitsSMul_apply, Units.smul_def, Units.smul_def,
      metricForm_apply, real_pseudoInner_smul_left, pseudoInner_smul_right, hv i j hij,
      mul_zero, mul_zero]
  · have hsq := Real.mul_self_sqrt (abs_nonneg (pseudoInner ℝ (v i) (v i)))
    rw [Basis.unitsSMul_apply, Units.smul_def, real_pseudoInner_smul_left,
      pseudoInner_smul_right, ← mul_assoc, Units.val_mk0, ← mul_inv, hsq, abs_mul, abs_inv,
      abs_abs, inv_mul_cancel₀ (abs_ne_zero.2 (hne i))]

omit [FiniteDimensional ℝ V] in
/-- **Sylvester's law of inertia, in a pseudo-orthonormal basis**: the product of the signs
`⟪bᵢ, bᵢ⟫` is `(-1)^s`, `s` the index. -/
lemma neg_one_pow_index_eq_prod {b : Basis (Fin (finrank ℝ V)) ℝ V}
    (hb : metricForm.IsOrthoᵢ b) (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1) :
    (-1 : ℝ) ^ index V = ∏ i, pseudoInner ℝ (b i) (b i) := by
  have hQ : (QuadraticMap.associated (R := ℝ) (toQuadraticForm V)).IsOrthoᵢ b :=
    LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ by
      rw [toQuadraticForm, QuadraticMap.associated_toQuadraticMap, hb hij, hb (Ne.symm hij),
        add_zero, smul_zero]
  have hidx : index V = {i | pseudoInner ℝ (b i) (b i) < 0}.ncard := by
    rw [index, QuadraticMap.Equivalent.sigNeg_eq
      ⟨(toQuadraticForm V).isometryEquivWeightedSumSquares b hQ⟩,
      QuadraticForm.sigNeg_weightedSumSquares]
    rfl
  have hε (i : Fin (finrank ℝ V)) : pseudoInner ℝ (b i) (b i) =
      if pseudoInner ℝ (b i) (b i) < 0 then -1 else 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 (hn i) with h | h <;> simp [h]
  rw [hidx, Finset.prod_congr rfl fun i _ ↦ hε i, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, ← Set.ncard_coe_finset]
  congr 2
  ext i
  simp

omit [FiniteDimensional ℝ V] in
/-- The Gram determinant of a pseudo-orthonormal basis is `±1`. -/
lemma abs_det_toMatrix₂_of_isOrthoᵢ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ V} (hb : metricForm.IsOrthoᵢ b) (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1) :
    |(LinearMap.toMatrix₂ b b (metricForm (V := V))).det| = 1 := by
  have hdiag : LinearMap.toMatrix₂ b b (metricForm (V := V)) =
      Matrix.diagonal fun i ↦ pseudoInner ℝ (b i) (b i) := by
    ext i j
    rw [LinearMap.toMatrix₂_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.diagonal_apply_eq, metricForm_apply]
    · rw [Matrix.diagonal_apply_ne _ hij, hb hij]
  rw [hdiag, Matrix.det_diagonal, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ ↦ hn i

omit [FiniteDimensional ℝ V] in
/-- The change of basis between two pseudo-orthonormal bases has determinant `±1`. -/
lemma abs_det_of_isOrthoᵢ {ι : Type*} [Fintype ι] [DecidableEq ι] {b c : Basis ι ℝ V}
    (hb : metricForm.IsOrthoᵢ b) (hbn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1)
    (hc : metricForm.IsOrthoᵢ c) (hcn : ∀ i, |pseudoInner ℝ (c i) (c i)| = 1) :
    |b.det c| = 1 := by
  have h := congrArg Matrix.det (LinearMap.toMatrix₂_mul_basis_toMatrix b b c c
    (metricForm (V := V)))
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← b.det_apply] at h
  have h' := congrArg abs h
  rw [abs_mul, abs_mul, abs_det_toMatrix₂_of_isOrthoᵢ hb hbn,
    abs_det_toMatrix₂_of_isOrthoᵢ hc hcn, mul_one, ← abs_mul, ← sq, abs_sq] at h'
  have h0 : 0 ≤ |b.det c| := abs_nonneg _
  nlinarith [sq_abs (b.det c)]

end Basis

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoInnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The metric is a bijective bilinear form: Mathlib's `exteriorPower.hodgeStar` applies to it. -/
lemma bijective_metricForm : Function.Bijective (metricForm (V := E)) := by
  have h : ⇑(metricForm.toDual (toBilinForm_nondegenerate (E := E))) = ⇑(metricForm (V := E)) :=
    funext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.BilinForm.toDual_def _
  exact h ▸ (metricForm.toDual toBilinForm_nondegenerate).bijective

/-- The bilinear form the metric induces on `⋀ⁿ E` is nondegenerate. -/
lemma nondegenerate_exteriorPower_metricForm (n : ℕ) :
    ((metricForm (V := E)).exteriorPower n).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.2 <| LinearMap.ker_eq_bot.2
    (LinearMap.BilinForm.bijective_exteriorPower _ n bijective_metricForm).injective

/-- The metric volume form of an oriented pseudo-inner product space, in every signature: the
determinant of a chosen pseudo-orthonormal basis, signed by the orientation. It does not depend on
the choice: it is `1` on every positively oriented pseudo-orthonormal basis
(`volumeForm_apply_of_isOrthoᵢ`). -/
def volumeForm (o : Orientation ℝ E (Fin (finrank ℝ E))) : E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ :=
  o.frameSign (exists_basis_isOrthoᵢ_abs_eq_one (V := E)).choose •
    (exists_basis_isOrthoᵢ_abs_eq_one (V := E)).choose.detCLM

/-- **The volume form is `1` on every positively oriented pseudo-orthonormal basis.** -/
lemma volumeForm_apply_of_isOrthoᵢ (o : Orientation ℝ E (Fin (finrank ℝ E)))
    {b : Basis (Fin (finrank ℝ E)) ℝ E} (hb : metricForm.IsOrthoᵢ b)
    (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1) (ho : b.orientation = o) :
    volumeForm o b = 1 := by
  set e := (exists_basis_isOrthoᵢ_abs_eq_one (V := E)).choose with he
  have hdet := abs_det_of_isOrthoᵢ (exists_basis_isOrthoᵢ_abs_eq_one (V := E)).choose_spec.1
    (exists_basis_isOrthoᵢ_abs_eq_one (V := E)).choose_spec.2 hb hn
  have hinv : e.det b * b.det e = 1 := by rw [e.det_mul_det, e.det_self]
  have hv : volumeForm o b = o.frameSign e * e.det b := by
    rw [he]
    rfl
  rw [hv, ← ho, Module.Basis.frameSign_orientation]
  rcases abs_eq (zero_le_one' ℝ) |>.1 hdet with h | h
  · rw [h, one_mul] at hinv
    rw [hinv, h, sign_one, SignType.coe_one, one_mul]
  · rw [h, neg_one_mul, neg_eq_iff_eq_neg] at hinv
    rw [hinv, h, sign_neg (by norm_num : (-1 : ℝ) < 0), SignType.coe_neg, SignType.coe_one,
      mul_neg, mul_one, neg_neg]

/-- Reversing the orientation reverses the volume form. -/
@[simp]
lemma volumeForm_neg (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    volumeForm (-o) = -volumeForm o := by
  rw [volumeForm, volumeForm, Orientation.frameSign_neg, neg_smul]

/-- The volume form on a pseudo-orthonormal basis is `±1`. -/
lemma abs_volumeForm_apply_of_isOrthoᵢ (o : Orientation ℝ E (Fin (finrank ℝ E)))
    {b : Basis (Fin (finrank ℝ E)) ℝ E} (hb : metricForm.IsOrthoᵢ b)
    (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1) : |volumeForm o b| = 1 := by
  rcases o.eq_or_eq_neg b.orientation (by simp) with ho | ho
  · rw [volumeForm_apply_of_isOrthoᵢ o hb hn ho.symm, abs_one]
  · rw [ho, volumeForm_neg, ContinuousAlternatingMap.neg_apply,
      volumeForm_apply_of_isOrthoᵢ _ hb hn rfl, abs_neg, abs_one]

/-- The volume on the top exterior power: the linearization of `volumeForm o`, the volume that
Mathlib's `exteriorPower.hodgeStar` takes. -/
def volumeEquiv (o : Orientation ℝ E (Fin (finrank ℝ E))) : ⋀[ℝ]^(finrank ℝ E) E ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective (alternatingMapLinearEquiv (volumeForm o).toAlternatingMap) <| by
    set f := alternatingMapLinearEquiv (volumeForm o).toAlternatingMap
    obtain ⟨e, he, hen⟩ := exists_basis_isOrthoᵢ_abs_eq_one (V := E)
    have hv : |f (ιMulti ℝ _ e)| = 1 := by
      rw [alternatingMapLinearEquiv_apply_ιMulti]
      exact abs_volumeForm_apply_of_isOrthoᵢ o he hen
    have hsurj : Function.Surjective f := fun r ↦
      ⟨(r / f (ιMulti ℝ _ e)) • ιMulti ℝ _ e, by
        rw [map_smul, smul_eq_mul,
          div_mul_cancel₀ _ (abs_ne_zero.1 (by rw [hv]; exact one_ne_zero))]⟩
    refine ⟨?_, hsurj⟩
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj
    rw [exteriorPower.finrank_eq, Nat.choose_self, finrank_self]

@[simp]
lemma volumeEquiv_ιMulti (o : Orientation ℝ E (Fin (finrank ℝ E))) (v : Fin (finrank ℝ E) → E) :
    volumeEquiv o (ιMulti ℝ _ v) = volumeForm o v :=
  alternatingMapLinearEquiv_apply_ιMulti _ v

/-- The linearized volume changes sign under reversal of orientation. -/
@[simp]
lemma volumeEquiv_neg_apply (o : Orientation ℝ E (Fin (finrank ℝ E))) (x : ⋀[ℝ]^(finrank ℝ E) E) :
    volumeEquiv (-o) x = -volumeEquiv o x := by
  have h : (volumeEquiv (-o)).toLinearMap = -(volumeEquiv o).toLinearMap := by
    refine exteriorPower.linearMap_ext ?_
    ext w
    simp only [LinearMap.compAlternatingMap_apply, LinearEquiv.coe_coe, LinearMap.neg_apply,
      volumeEquiv_ιMulti, volumeForm_neg, ContinuousAlternatingMap.neg_apply]
  exact LinearMap.congr_fun h x

/-- **The discriminant of the metric is `(-1)^s`** against the metric volume, `s` the index. -/
lemma discr_volumeEquiv (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    (metricForm (V := E)).discr (volumeEquiv o) = (-1) ^ index E := by
  obtain ⟨e, he, hen⟩ := exists_basis_isOrthoᵢ_abs_eq_one (V := E)
  have h := (metricForm (V := E)).discr_mul_vol_mul_vol (volumeEquiv o) (ιMulti ℝ _ e)
    (ιMulti ℝ _ e)
  have hv := abs_volumeForm_apply_of_isOrthoᵢ o he hen
  have hsq : volumeForm o e * volumeForm o e = 1 := by
    rw [← abs_mul_abs_self, hv, one_mul]
  rw [volumeEquiv_ιMulti, hsq, mul_one, LinearMap.BilinForm.bilinForm_ιMulti_ιMulti] at h
  rw [h, neg_one_pow_index_eq_prod he hen]
  have hdiag : (Matrix.of fun i j ↦ metricForm (e j) (e i)) =
      Matrix.diagonal fun i ↦ pseudoInner ℝ (e i) (e i) := by
    ext i j
    rw [Matrix.of_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.diagonal_apply_eq, metricForm_apply]
    · rw [Matrix.diagonal_apply_ne _ hij, he (Ne.symm hij)]
  rw [hdiag, Matrix.det_diagonal]

end Volume

/-- For the pseudo-inner product induced by a real inner product, the metric volume form is
Mathlib's oriented volume form. Both orientations are covered even in dimension zero. -/
lemma toAlternatingMap_volumeForm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (o : Orientation ℝ V (Fin (finrank ℝ V))) :
    letI : Fact (finrank ℝ V = finrank ℝ V) := ⟨rfl⟩
    (volumeForm o).toAlternatingMap = o.volumeForm := by
  let : Fact (finrank ℝ V = finrank ℝ V) := ⟨rfl⟩
  let b := stdOrthonormalBasis ℝ V
  have hb : metricForm.IsOrthoᵢ b.toBasis := LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ by
    rw [metricForm_apply, pseudoInner_eq_inner, OrthonormalBasis.coe_toBasis,
      b.orthonormal.inner_eq_zero hij]
  have hn (i) : |pseudoInner ℝ (b.toBasis i) (b.toBasis i)| = 1 := by
    rw [pseudoInner_eq_inner, OrthonormalBasis.coe_toBasis, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, abs_one]
  rw [AlternatingMap.eq_smul_basis_det b.toBasis (volumeForm o).toAlternatingMap]
  by_cases ho : b.toBasis.orientation = o
  · rw [o.volumeForm_robust b ho, ContinuousAlternatingMap.coe_toAlternatingMap,
      volumeForm_apply_of_isOrthoᵢ o hb hn ho, one_smul]
  · rw [o.volumeForm_robust_neg b ho, (b.toBasis.orientation_ne_iff_eq_neg o).1 (Ne.symm ho),
      volumeForm_neg, ContinuousAlternatingMap.coe_toAlternatingMap,
      ContinuousAlternatingMap.neg_apply, volumeForm_apply_of_isOrthoᵢ _ hb hn rfl]
    ext v
    rw [_root_.smul_apply, smul_eq_mul, neg_one_mul, _root_.neg_apply]

end PseudoInnerProductSpace

namespace AlternatingMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- On a finite-dimensional space every alternating map is continuous: it is the sum of its values
on increasing basis tuples times the minors of the coordinates
(`AlternatingMap.apply_eq_sum_det_smul`). -/
lemma continuous_of_finiteDimensional (f : E [⋀^Fin n]→ₗ[ℝ] F) : Continuous f := by
  set b := Module.finBasis ℝ E
  have heq : ⇑f = fun v ↦ ∑ s : Set.powersetCard (Fin (finrank ℝ E)) n,
      (Matrix.of fun i j ↦ b.coord (Set.powersetCard.ofFinEmbEquiv.symm s j) (v i)).det •
        f (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) :=
    funext fun v ↦ f.apply_eq_sum_det_smul b v
  rw [heq]
  refine continuous_finsetSum _ fun s _ ↦ Continuous.smul ?_ continuous_const
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  exact (LinearMap.continuous_of_finiteDimensional
    (b.coord (Set.powersetCard.ofFinEmbEquiv.symm s j))).comp
    (continuous_apply (A := fun _ : Fin n ↦ E) i)

/-- An alternating map on a finite-dimensional space, as a continuous alternating map. -/
def toContinuousAlternatingMap (f : E [⋀^Fin n]→ₗ[ℝ] F) : E [⋀^Fin n]→L[ℝ] F :=
  { f with cont := f.continuous_of_finiteDimensional }

@[simp]
lemma coe_toContinuousAlternatingMap (f : E [⋀^Fin n]→ₗ[ℝ] F) :
    ⇑f.toContinuousAlternatingMap = ⇑f :=
  rfl

@[simp]
lemma toAlternatingMap_toContinuousAlternatingMap (f : E [⋀^Fin n]→ₗ[ℝ] F) :
    f.toContinuousAlternatingMap.toAlternatingMap = f :=
  rfl

end AlternatingMap

namespace ContinuousAlternatingMap

open PseudoInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoInnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ}

variable (E) in
/-- Mathlib's Hodge star on multivectors for the metric and the metric volume, from `⋀^l E` to
`⋀^k E`. -/
abbrev hodgeStarMultivector (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) : ⋀[ℝ]^l E ≃ₗ[ℝ] ⋀[ℝ]^k E :=
  exteriorPower.hodgeStar metricForm bijective_metricForm (volumeEquiv o) hkl

/-- Reversing the orientation negates the Hodge star on multivectors. -/
@[simp↓]
lemma hodgeStarMultivector_neg_orientation (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (x : ⋀[ℝ]^l E) :
    hodgeStarMultivector E (-o) hkl x = -hodgeStarMultivector E o hkl x := by
  apply (metricForm.bijective_exteriorPower k bijective_metricForm).injective
  rw [map_neg, hodgeStarMultivector, hodgeStarMultivector,
    exteriorPower_hodgeStar_eq_wedgePairing, exteriorPower_hodgeStar_eq_wedgePairing,
    wedgePairing_eq_apply_topVector_smul _ _ (Module.finBasis ℝ E),
    wedgePairing_eq_apply_topVector_smul _ _ (Module.finBasis ℝ E),
    volumeEquiv_neg_apply, LinearMap.smul_apply, LinearMap.smul_apply, _root_.neg_smul]

/-- The alternating map `w ↦ (-1)^(k l) β̃(★(w₁ ∧ ⋯ ∧ w_l))`, before continuity. -/
def hodgeStarAlternating (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (β : E [⋀^Fin k]→L[ℝ] F) : E [⋀^Fin l]→ₗ[ℝ] F :=
  ((-1 : ℝ) ^ (k * l) • (alternatingMapLinearEquiv β.toAlternatingMap ∘ₗ
    (hodgeStarMultivector E o hkl).toLinearMap)).compAlternatingMap (ιMulti ℝ l)

lemma hodgeStarAlternating_apply (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (β : E [⋀^Fin k]→L[ℝ] F) (w : Fin l → E) :
    hodgeStarAlternating o hkl β w = (-1 : ℝ) ^ (k * l) •
      alternatingMapLinearEquiv β.toAlternatingMap (hodgeStarMultivector E o hkl (ιMulti ℝ l w)) :=
  rfl

/-- The Hodge star of a form in a basis: `⋆β = ∑ₛ γₛ β(b_s)` over increasing index tuples `s`,
with scalar forms `γₛ` that do not depend on `β`. It makes `β ↦ ⋆β` continuous. -/
lemma hodgeStarAlternating_eq_sum (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (β : E [⋀^Fin k]→L[ℝ] F) (w : Fin l → E) :
    hodgeStarAlternating o hkl β w =
      ∑ s : Set.powersetCard (Fin (finrank ℝ E)) k,
        ((-1 : ℝ) ^ (k * l) * ((Module.finBasis ℝ E).exteriorPower k).coord s
          (hodgeStarMultivector E o hkl (ιMulti ℝ l w))) •
          β (Module.finBasis ℝ E ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
  set B := (Module.finBasis ℝ E).exteriorPower k
  rw [hodgeStarAlternating_apply]
  conv_lhs => rw [← B.sum_repr (hodgeStarMultivector E o hkl (ιMulti ℝ l w))]
  rw [_root_.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, smul_smul, B.coord_apply, basis_apply, ιMulti_family,
    alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- **The Hodge star of `F`-valued forms**, `k`-forms to `l`-forms for `l + k = m`, in every
signature: `(⋆β)(w) = (-1)^(k l) β̃(★(w₁ ∧ ⋯ ∧ w_l))` (`hodgeStar_apply`), the transpose of
Mathlib's Hodge star on multivectors for the metric and the metric volume of `o`. -/
def hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) :
    (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin l]→L[ℝ] F where
  toFun β := (hodgeStarAlternating o hkl β).toContinuousAlternatingMap
  map_add' β γ := by
    ext w
    simp [hodgeStarAlternating_apply, smul_add]
  map_smul' c β := by
    ext w
    simp only [AlternatingMap.coe_toContinuousAlternatingMap, hodgeStarAlternating_apply,
      toAlternatingMap_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_apply]
    rw [smul_comm]
  cont := by
    set b := Module.finBasis ℝ E
    let γ (s : Set.powersetCard (Fin (finrank ℝ E)) k) : E [⋀^Fin l]→L[ℝ] ℝ :=
      (((-1 : ℝ) ^ (k * l) • ((b.exteriorPower k).coord s ∘ₗ
          (hodgeStarMultivector E o hkl).toLinearMap)).compAlternatingMap
        (ιMulti ℝ l)).toContinuousAlternatingMap
    have hfun : (fun β : E [⋀^Fin k]→L[ℝ] F ↦
        (hodgeStarAlternating o hkl β).toContinuousAlternatingMap) = fun β ↦
        ∑ s, (γ s).smulRight (β (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) := by
      funext β
      ext w
      rw [AlternatingMap.coe_toContinuousAlternatingMap, hodgeStarAlternating_eq_sum, sum_apply]
      rfl
    rw [hfun]
    refine continuous_finsetSum _ fun s _ ↦ ?_
    have hsmul : Continuous fun z : F ↦ (γ s).smulRight z :=
      isEmbedding_toContinuousMultilinearMap.continuous_iff.2
        (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin l ↦ E) F
          (γ s).toContinuousMultilinearMap).continuous
    exact hsmul.comp (apply ℝ E F _).continuous

lemma hodgeStar_apply (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E)
    (β : E [⋀^Fin k]→L[ℝ] F) (w : Fin l → E) :
    hodgeStar o hkl β w = (-1 : ℝ) ^ (k * l) •
      alternatingMapLinearEquiv β.toAlternatingMap (hodgeStarMultivector E o hkl (ιMulti ℝ l w)) :=
  rfl

/-- Reversing the orientation negates the Hodge star in every signature. -/
@[simp]
lemma hodgeStar_neg_orientation (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) :
    hodgeStar (F := F) (-o) hkl = -hodgeStar o hkl := by
  ext β w
  rw [hodgeStar_apply, hodgeStarMultivector_neg_orientation, map_neg, smul_neg,
    _root_.neg_apply, neg_apply, hodgeStar_apply]

/-- The Hodge star of a form, read on `⋀^l E`, is the transpose of the Hodge star of
multivectors. -/
lemma alternatingMapLinearEquiv_hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (β : E [⋀^Fin k]→L[ℝ] F) :
    alternatingMapLinearEquiv (hodgeStar o hkl β).toAlternatingMap =
      (-1 : ℝ) ^ (k * l) • (alternatingMapLinearEquiv β.toAlternatingMap ∘ₗ
        (hodgeStarMultivector E o hkl).toLinearMap) := by
  refine exteriorPower.linearMap_ext ?_
  rw [alternatingMapLinearEquiv_comp_ιMulti]
  rfl

/-- **`⋆⋆ = (-1)^(k l + s)`** on `k`-forms, `s` the index of the metric. -/
lemma hodgeStar_hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (β : E [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o (l := k) (by omega) (hodgeStar o hkl β) =
      (-1 : ℝ) ^ (k * l + index E) • β := by
  have hlk : k + l = finrank ℝ E := by omega
  have hinv (x : ⋀[ℝ]^k E) : hodgeStarMultivector E o hkl (hodgeStarMultivector E o hlk x) =
      ((-1 : ℝ) ^ index E * (-1 : ℝ) ^ (k * l)) • x := by
    have h := exteriorPower.discr_smul_hodgeStar_hodgeStar metricForm bijective_metricForm
      (volumeEquiv o) hlk (LinearMap.BilinForm.isSymm_iff.1 toBilinForm_isSymm) hkl x
    rw [discr_volumeEquiv] at h
    rw [mul_smul, ← h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have h2 : (-1 : ℝ) ^ (l * k) * (-1) ^ (k * l) = 1 := by
    rw [Nat.mul_comm l k, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  ext w
  rw [hodgeStar_apply, alternatingMapLinearEquiv_hodgeStar, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hinv, map_smul,
    alternatingMapLinearEquiv_apply_ιMulti, smul_apply, smul_smul, smul_smul]
  congr 1
  rw [← mul_assoc, h2, one_mul, pow_add, mul_comm]

/-- The Hodge star as a continuous linear equivalence, with inverse the complementary star
times `(-1)^(k l + s)`. The coefficient space need not be complete. -/
def hodgeStarEquiv (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) :
    (E [⋀^Fin k]→L[ℝ] F) ≃L[ℝ] E [⋀^Fin l]→L[ℝ] F := by
  have hlk : k + l = finrank ℝ E := by omega
  have hc : (-1 : ℝ) ^ (k * l + index E) * (-1) ^ (k * l + index E) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  exact .equivOfInverse (hodgeStar o hkl) ((-1 : ℝ) ^ (k * l + index E) • hodgeStar o hlk)
    (fun β ↦ by rw [_root_.smul_apply, hodgeStar_hodgeStar, smul_smul, hc, one_smul])
    (fun γ ↦ by
      rw [_root_.smul_apply, map_smul, hodgeStar_hodgeStar, smul_smul, Nat.mul_comm l k, hc,
        one_smul])

/-- The forward map of the Hodge equivalence is the Hodge star. -/
@[simp]
lemma hodgeStarEquiv_apply (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (β : E [⋀^Fin k]→L[ℝ] F) :
    hodgeStarEquiv o hkl β = hodgeStar o hkl β :=
  rfl

/-- The inverse Hodge star in terms of the complementary star and the index. -/
@[simp]
lemma hodgeStarEquiv_symm_apply (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (γ : E [⋀^Fin l]→L[ℝ] F) :
    (hodgeStarEquiv o hkl).symm γ =
      (-1 : ℝ) ^ (k * l + index E) • hodgeStar o (l := k) (by omega) γ :=
  rfl

/-!
## B. The Hodge star is an isometry up to the sign `(-1)^s`
-/

section Pairing

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] (B : F →L[ℝ] G →L[ℝ] H)

open Set.powersetCard in
/-- The pairing of forms over increasing tuples of a basis `bᵢ` with metric dual basis `bⁱ`:
`⟪α, β⟫ₙ = ∑_{i₁ < ⋯ < iₙ} B(α(b_{i₁}, …, b_{iₙ}), β(b^{i₁}, …, b^{iₙ}))`. -/
lemma metricPairing_eq_sum_powersetCard {ι : Type*} [LinearOrder ι] [Fintype ι]
    (b : Basis ι ℝ E) (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    metricPairing B n α β = ∑ s : Set.powersetCard ι n, B (α (b ∘ ofFinEmbEquiv.symm s))
      (β (metricForm.dualBasis toBilinForm_nondegenerate b ∘ ofFinEmbEquiv.symm s)) := by
  have h : ∑ I : Fin n → ι,
      B (α (b ∘ I)) (β (metricForm.dualBasis toBilinForm_nondegenerate b ∘ I)) =
        (n.factorial : ℝ) • ∑ s : Set.powersetCard ι n, B (α (b ∘ ofFinEmbEquiv.symm s))
          (β (metricForm.dualBasis toBilinForm_nondegenerate b ∘ ofFinEmbEquiv.symm s)) := by
    rw [Nat.cast_smul_eq_nsmul]
    exact AlternatingMap.sum_apply_comp_apply_comp
      (metricForm.dualBasis toBilinForm_nondegenerate b) (ContinuousLinearMap.toLinearMap₁₂ B)
      α.toAlternatingMap β.toAlternatingMap b
  rw [metricPairing_eq_sum B b, h, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul]

/-- **The pairing of forms in any basis `xₛ` of `⋀ⁿ E`**: `⟪α, β⟫ₙ = ∑ₛ B(α̃ xₛ, β̃ xˢ)`, with `xˢ`
the dual basis for the bilinear form the metric induces on `⋀ⁿ E` and `α̃` the form `α` read on
`⋀ⁿ E`. -/
lemma metricPairing_eq_sum_dualBasis {S : Type*} [Fintype S] [DecidableEq S] (n : ℕ)
    (x : Basis S ℝ (⋀[ℝ]^n E)) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    metricPairing B n α β = ∑ s, B (alternatingMapLinearEquiv α.toAlternatingMap (x s))
      (alternatingMapLinearEquiv β.toAlternatingMap
        ((metricForm.exteriorPower n).dualBasis (nondegenerate_exteriorPower_metricForm n) x
          s)) := by
  set b := Module.finBasis ℝ E
  set c := metricForm.dualBasis toBilinForm_nondegenerate b
  have hcb (i : Fin (finrank ℝ E)) : metricForm (c i) = b.dualBasis i := b.ext fun j ↦ by
    rw [LinearMap.BilinForm.apply_dualBasis_left, Basis.dualBasis_apply_self]
  have hc : (metricForm.exteriorPower n).dualBasis (nondegenerate_exteriorPower_metricForm n)
      (b.exteriorPower n) = c.exteriorPower n := by
    refine DFunLike.coe_injective ((LinearMap.BilinForm.dualBasis_eq_iff _ _ _).2 fun s t ↦ ?_)
    rw [LinearMap.BilinForm.exteriorPower_apply_basis_exteriorPower _ n b c hcb,
      Basis.dualBasis_apply_self]
  refine Eq.trans ?_ (LinearMap.BilinForm.sum_apply_dualBasis_eq
    (nondegenerate_exteriorPower_metricForm n) ((ContinuousLinearMap.toLinearMap₁₂ B).compl₁₂
      (alternatingMapLinearEquiv α.toAlternatingMap)
      (alternatingMapLinearEquiv β.toAlternatingMap)) (b.exteriorPower n) x)
  rw [hc, metricPairing_eq_sum_powersetCard B b]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [LinearMap.compl₁₂_apply, basis_apply, basis_apply, ιMulti_family, ιMulti_family,
    alternatingMapLinearEquiv_apply_ιMulti, alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- **The Hodge star is an isometry up to the sign `(-1)^s`** of the metric, `s` its index:
`⟪⋆α, ⋆β⟫ = (-1)^s ⟪α, β⟫`, from Mathlib's `B.discr vol * B(★x, ★y) = B(x, y)` on multivectors. -/
lemma metricPairing_hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] F) (β : E [⋀^Fin k]→L[ℝ] G) :
    metricPairing B l (hodgeStar o hkl α) (hodgeStar o hkl β) =
      (-1 : ℝ) ^ index E • metricPairing B k α β := by
  set y := Module.finBasis ℝ (⋀[ℝ]^k E)
  set x := y.map (hodgeStarMultivector E o hkl).symm
  have hx (t : Fin (finrank ℝ (⋀[ℝ]^k E))) : hodgeStarMultivector E o hkl (x t) = y t := by
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
  have hiso (u v : ⋀[ℝ]^l E) : (-1 : ℝ) ^ index E * metricForm.exteriorPower k
      (hodgeStarMultivector E o hkl u) (hodgeStarMultivector E o hkl v) =
        metricForm.exteriorPower l u v := by
    rw [← discr_volumeEquiv o]
    exact exteriorPower.discr_mul_exteriorPower_hodgeStar_hodgeStar metricForm bijective_metricForm
      (volumeEquiv o) hkl u v
  have hdual : (metricForm.exteriorPower k).dualBasis (nondegenerate_exteriorPower_metricForm k) y =
      fun t ↦ (-1 : ℝ) ^ index E • hodgeStarMultivector E o hkl
        ((metricForm.exteriorPower l).dualBasis (nondegenerate_exteriorPower_metricForm l) x
          t) := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro i j
    rw [← hx j, map_smul, LinearMap.smul_apply, smul_eq_mul, hiso,
      LinearMap.BilinForm.apply_dualBasis_left]
  have hd : (-1 : ℝ) ^ index E * (-1) ^ index E = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hkl2 : (-1 : ℝ) ^ (k * l) * (-1) ^ (k * l) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [metricPairing_eq_sum_dualBasis B l x, metricPairing_eq_sum_dualBasis B k y, hdual,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [alternatingMapLinearEquiv_hodgeStar, alternatingMapLinearEquiv_hodgeStar]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hx, map_smul,
    _root_.smul_apply, smul_smul, hd, hkl2, one_smul]

end Pairing

/-!
## C. The Hodge star and insertion
-/

section Insertion

/-- **The wedge of a linear form with a form is the transpose of the interior product**:
`θ ∧ α = alternatizeUncurryFin (θ.smulRight α)`, read on `⋀^(n+1) E`, is `α` read on `⋀^n E`
after `ι_θ`. It holds over any nontrivially normed field and lives here, beside its consumer. -/
lemma alternatingMapLinearEquiv_alternatizeUncurryFin_smulRight {𝕜 E' F' : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] {n : ℕ} (θ : E' →L[𝕜] 𝕜) (α : E' [⋀^Fin n]→L[𝕜] F') :
    alternatingMapLinearEquiv (alternatizeUncurryFin (θ.smulRight α)).toAlternatingMap =
      alternatingMapLinearEquiv α.toAlternatingMap ∘ₗ contractLeft n (θ : E' →ₗ[𝕜] 𝕜) := by
  rw [toAlternatingMap_alternatizeUncurryFin,
    ← exteriorPower.alternatingMapLinearEquiv_alternatizeUncurryFin_smulRight]
  rfl

/-- **Insertion into a Hodge dual**: `ι_v ⋆α = (-1)^k ⋆(v♭ ∧ α)` for a `k`-form `α`, in every
signature, where `ι_v` is `curryLeft v` and `v♭ ∧ α = alternatizeUncurryFin (v♭.smulRight α)`
(the wedge of `ContinuousAlternatingMap.domCoprodCLM_ofSubsingleton_lsmul`). -/
lemma curryLeft_hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E))) {j k : ℕ}
    (hkl : j + 1 + k = finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] F) (v : E) :
    (hodgeStar o hkl α).curryLeft v =
      (-1 : ℝ) ^ k • hodgeStar o (l := j) (by omega)
        (alternatizeUncurryFin ((flatEquiv ℝ E v).smulRight α)) := by
  have hkl' : j + (k + 1) = finrank ℝ E := by omega
  have hflat : ((flatEquiv ℝ E v : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) = metricForm.flip v :=
    LinearMap.ext fun u ↦ real_pseudoInner_comm u v
  have hsign : (-1 : ℝ) ^ k * (-1) ^ ((k + 1) * j) * (-1) ^ j = (-1) ^ (k * (j + 1)) := by
    rw [← pow_add, ← pow_add, (by ring : k + (k + 1) * j + j = k * (j + 1) + 2 * j), pow_add,
      pow_mul (-1 : ℝ) 2 j, neg_one_sq, one_pow, mul_one]
  ext w
  have hstar : contractLeft k (metricForm.flip v) (hodgeStarMultivector E o hkl' (ιMulti ℝ j w)) =
      (-1 : ℝ) ^ j • hodgeStarMultivector E o hkl (ιMul ℝ j v (ιMulti ℝ j w)) :=
    contractLeft_hodgeStar metricForm bijective_metricForm (volumeEquiv o) hkl' v _
  rw [curryLeft_apply_apply, hodgeStar_apply, smul_apply, hodgeStar_apply,
    alternatingMapLinearEquiv_alternatizeUncurryFin_smulRight, LinearMap.comp_apply, hflat, hstar,
    ← ιMul_ιMulti, map_smul, smul_smul, smul_smul, hsign]

end Insertion

end ContinuousAlternatingMap
