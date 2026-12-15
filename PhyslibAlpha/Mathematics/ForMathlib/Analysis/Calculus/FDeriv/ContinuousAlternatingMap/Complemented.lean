/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import Mathlib.Topology.Algebra.Module.Complement
public import PhyslibAlpha.Mathematics.ForMathlib.Data.Nat.Factorial.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Continuous alternating maps are complemented in continuous multilinear maps

The inclusion `toContinuousMultilinearMapCLM` of `E [⋀^ι]→L[𝕜] G` into the continuous
multilinear maps is an isometry with closed range.

## i. Overview

Its range is topologically complemented, that
is, the inclusion has a continuous linear left inverse, in two situations.

* `(card ι)!` is nonzero in `𝕜`: the left inverse is `((card ι)!)⁻¹ • alternatization`; nothing is
  asked of `E` or `G`.
* `E` is finite-dimensional over a complete field, in every characteristic: a basis `b` of `E`
  expands an alternating map as `α v = ∑ s, det (b-minor of v at s) • α (b ∘ s)` over the
  increasing multi-indices `s` (`AlternatingMap.apply_eq_sum_det_smul`), and the same
  right-hand side, applied to a multilinear map, is the left inverse. Completeness of `𝕜` makes
  the coordinate functionals of `E` continuous (`LinearMap.continuous_of_finiteDimensional`).

## ii. Key results

In the namespace `ContinuousAlternatingMap`:

* `closedComplemented_range_toContinuousMultilinearMapCLM_of_neZero`: the complement when
  `(card ι)!` is nonzero in `𝕜`.
* `closedComplemented_range_toContinuousMultilinearMapCLM_of_finiteDimensional`: the complement on
  a finite-dimensional `E` over a complete field.

## iii. Table of contents

- A. Continuous alternating maps are complemented in continuous multilinear maps

## iv. References

* `Mathlib.Analysis.Normed.Module.Alternating.Basic`
* `Mathlib.Analysis.Normed.Module.FiniteDimension`
* `Mathlib.Analysis.Normed.Module.Multilinear.Curry`
-/

/-!
## A. Continuous alternating maps are complemented in continuous multilinear maps
-/

@[expose] public section

open scoped Nat

namespace ContinuousMultilinearMap

variable {𝕜 ι ι' G G' : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [Fintype ι']
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup G'] [NormedSpace 𝕜 G']

@[simp]
lemma domDomCongrₗᵢ_apply (σ : ι ≃ ι') (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ G) G') :
    domDomCongrₗᵢ 𝕜 G G' σ f = f.domDomCongr σ :=
  rfl

end ContinuousMultilinearMap

namespace ContinuousAlternatingMap

variable {𝕜 ι E G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The alternatization sum of a continuous alternating map is `(card ι)!` times its value: the
pointwise form of `AlternatingMap.coe_alternatization`. -/
lemma sum_sign_smul_apply_perm [Fintype ι] [DecidableEq ι] (α : E [⋀^ι]→L[𝕜] G) (v : ι → E) :
    ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • α (fun i ↦ v (σ i)) = (Fintype.card ι)! • α v := by
  simpa [MultilinearMap.alternatization_apply] using
    congrArg (fun a ↦ a v) (AlternatingMap.coe_alternatization α.toAlternatingMap)

/-- When `(card ι)!` is nonzero in `𝕜`, the continuous alternating maps are complemented in the
continuous multilinear maps, by the normalised alternatization. -/
lemma closedComplemented_range_toContinuousMultilinearMapCLM_of_neZero [Fintype ι]
    [NeZero ((Fintype.card ι)! : 𝕜)] :
    (toContinuousMultilinearMapCLM 𝕜 : (E [⋀^ι]→L[𝕜] G) →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G).range.ClosedComplemented := by
  classical
  refine (toContinuousMultilinearMapCLM 𝕜).closedComplemented_range_of_leftInverse
    (((Fintype.card ι)! : 𝕜)⁻¹ • liftCLM (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
      (ContinuousMultilinearMap.domDomCongrₗᵢ 𝕜 E G σ).toLinearIsometry.toContinuousLinearMap)
      fun μ v i j hv hij ↦ ?_) fun α ↦ ?_
  · simpa only [_root_.sum_apply, _root_.smul_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, ContinuousMultilinearMap.domDomCongrₗᵢ_apply,
      ContinuousMultilinearMap.domDomCongr_apply,
      ContinuousMultilinearMap.alternatization_apply_apply, Function.comp_def] using
      (ContinuousMultilinearMap.alternatization μ).map_eq_zero_of_eq v hv hij
  · ext v
    simp only [smul_apply, liftCLM_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, ContinuousMultilinearMap.domDomCongrₗᵢ_apply,
      ContinuousMultilinearMap.domDomCongr_apply, toContinuousMultilinearMapCLM_apply,
      coe_toContinuousMultilinearMap]
    rw [sum_sign_smul_apply_perm, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
      inv_mul_cancel₀ (NeZero.ne _), one_smul]

/-- When `E` is finite-dimensional over a complete field, the continuous alternating maps on `E`
are complemented in the continuous multilinear maps, in every characteristic: the left inverse is
the expansion `AlternatingMap.apply_eq_sum_det_smul`, applied to a multilinear map. -/
lemma closedComplemented_range_toContinuousMultilinearMapCLM_of_finiteDimensional [Finite ι]
    [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] :
    (toContinuousMultilinearMapCLM 𝕜 : (E [⋀^ι]→L[𝕜] G) →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G).range.ClosedComplemented := by
  classical
  cases nonempty_fintype ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let b := Module.finBasis 𝕜 E
  let s (S : Set.powersetCard (Fin (Module.finrank 𝕜 E)) (Fintype.card ι)) :
      ι → Fin (Module.finrank 𝕜 E) := fun i ↦ Set.powersetCard.ofFinEmbEquiv.symm S (e i)
  let ω (S : Set.powersetCard (Fin (Module.finrank 𝕜 E)) (Fintype.card ι)) : E [⋀^ι]→L[𝕜] 𝕜 :=
    ContinuousMultilinearMap.alternatization
      ((ContinuousMultilinearMap.mkPiAlgebra 𝕜 ι 𝕜).compContinuousLinearMap
        fun i ↦ LinearMap.toContinuousLinearMap (b.coord (s S i)))
  refine (toContinuousMultilinearMapCLM 𝕜).closedComplemented_range_of_leftInverse
    (∑ S, (ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 E 𝕜 G ι).flip (ω S) ∘L
      (ContinuousLinearMap.toSpanSingletonCLE : G ≃L[𝕜] (𝕜 →L[𝕜] G)).toContinuousLinearMap ∘L
      ContinuousMultilinearMap.apply 𝕜 (fun _ : ι ↦ E) G (b ∘ s S)) fun α ↦ ?_
  ext v
  have key := AlternatingMap.apply_eq_sum_det_smul b (α.toAlternatingMap.domDomCongr e)
    (v ∘ e.symm)
  simp only [AlternatingMap.domDomCongr_apply, coe_toAlternatingMap, Function.comp_assoc,
    e.symm_comp_self, Function.comp_id] at key
  simp only [toContinuousMultilinearMapCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.apply_apply, coe_toContinuousMultilinearMap,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compContinuousAlternatingMapCLM_apply_apply, sum_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousLinearMap.toSpanSingletonCLE_apply_apply]
  rw [key]
  refine Finset.sum_congr rfl fun S _ ↦ congrArg₂ (· • ·) ?_ rfl
  rw [Matrix.det_apply, ← e.permCongr.sum_comp]
  simp only [ω, ContinuousMultilinearMap.alternatization_apply_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, LinearMap.coe_toContinuousLinearMap',
    Equiv.Perm.sign_permCongr]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
  rw [← e.prod_comp]
  simp only [Function.comp_apply, Module.Basis.coord_apply, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, Matrix.of_apply, s]

end ContinuousAlternatingMap
