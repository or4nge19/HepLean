/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Density.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.HalfSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.MetricSpace.Thickening

/-!
# Tubes around subspaces of codimension two are thin

In a real normed space, the closed `δ`-tube around a submodule `S` of codimension `≥ 2`, cut to a
ball, has measure `O(δ²)` for every translation-invariant measure finite on compacts.

## i. Overview

Level sets
of nonzero linear maps are Haar-null, and the integral of a density, a function of frames obeying
the `|det|` law, does not depend on the basis whose Haar measure it is integrated against.

**Implementation notes**

For the tube, split `E ≃ S × T` along a complement: the tube lies in the image of a fixed compact
set under the map that is the identity on `S` and `max 0 δ` on `T`, of determinant
`(max 0 δ) ^ finrank T`. Finite dimension is not assumed, since the codimension hypothesis forces
it. Codimension two is needed: a slab around a hyperplane has measure of order `δ`.

## ii. Key results

* `MeasureTheory.Measure.addHaar_cthickening_inter_closedBall_le`: tubes around codimension-two
  subspaces are thin.
* `Module.Basis.measurePreserving_addHaar`: a continuous linear equivalence carrying one basis to
  another carries the Haar measure of the first to that of the second.
* `MeasureTheory.Measure.addHaar_preimage_linearMap_singleton`: every level set of a nonzero linear
  map is Haar-null.
* `MeasureTheory.Measure.addHaar_preimage_setOf_eq_inter_eq_zero`: a parametrized hyperplane
  `w ↦ p + L w` meets two distinct hyperplanes in a Haar-null set of parameters.
* `Module.Basis.setIntegral_addHaar_eq_of_abs_det`: a density integrates to the same value against
  the Haar measure of any basis.

## iii. Table of contents

- A. Tubes around subspaces of codimension two are thin

## iv. References

* `Mathlib.MeasureTheory.Measure.Haar.Unique`
* `Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar`
-/

/-!
## A. Tubes around subspaces of codimension two are thin
-/

@[expose] public section

open Set Metric Module Function MeasureTheory

/-- Tubes around codimension-two subspaces are thin: the closed `δ`-tube around `S`, cut to a
ball, has measure `O(δ ^ 2)` for every `δ`. -/
lemma MeasureTheory.Measure.addHaar_cthickening_inter_closedBall_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] (S : Submodule ℝ E)
    (hS : finrank ℝ S + 2 ≤ finrank ℝ E) (R : ℝ) :
    ∃ C : ℝ, ∀ δ : ℝ,
      μ (cthickening δ (S : Set E) ∩ closedBall 0 R) ≤ ENNReal.ofReal (C * δ ^ 2) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨T, hT⟩ := exists_isCompl S
  let e₀ := Submodule.prodEquivOfIsCompl S T hT
  let g := (e₀.symm.toContinuousLinearEquiv : E →L[ℝ] S × T)
  let D : ℝ → E →ₗ[ℝ] E := fun t ↦
    (e₀ : S × T →ₗ[ℝ] E) ∘ₗ LinearMap.id.prodMap (t • LinearMap.id) ∘ₗ (e₀.symm : E →ₗ[ℝ] S × T)
  let Y := e₀ '' (closedBall 0 (‖g‖ * R) ×ˢ closedBall 0 ‖ContinuousLinearMap.snd ℝ S T ∘L g‖)
  have himage : ∀ t, μ (D t '' Y) = ENNReal.ofReal |t ^ finrank ℝ T| * μ Y := fun t ↦ by
    rw [isAddLeftInvariant_eq_smul μ Measure.addHaar]
    simp only [D, smul_apply, addHaar_image_linearMap, LinearMap.det_conj,
      LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, one_mul, mul_one,
      mul_smul_comm]
  have hkey : ∀ δ, cthickening δ (S : Set E) ∩ closedBall 0 R ⊆ D (max 0 δ) '' Y := by
    rintro δ x ⟨hx, hxR⟩
    obtain ⟨hδ, htδ⟩ : max 0 δ • (max 0 δ)⁻¹ • (e₀.symm x).2 = (e₀.symm x).2 ∧
        ‖(max 0 δ)⁻¹ • (e₀.symm x).2‖ ≤ ‖ContinuousLinearMap.snd ℝ S T ∘L g‖ := by
      rcases (le_max_left 0 δ).eq_or_lt with h0 | hpos
      · simp [← h0, (norm_le_zero_iff.1 (((dist_zero_right _).symm.trans_le
          ((ContinuousLinearMap.snd ℝ S T ∘L g).lipschitzWith.dist_le_mul_of_mem_cthickening
            (fun y hy ↦ (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero S T hT).2 hy)
            hx)).trans_eq (by rw [← h0, mul_zero])) : (e₀.symm x).2 = 0)]
        exact norm_nonneg (ContinuousLinearMap.snd ℝ S T ∘L g)
      · refine ⟨smul_inv_smul₀ hpos.ne' _, ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos, mul_comm]
        exact (dist_zero_right _).symm.trans_le
          ((ContinuousLinearMap.snd ℝ S T ∘L g).lipschitzWith.dist_le_mul_of_mem_cthickening
            (fun y hy ↦ (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero S T hT).2 hy) hx)
    refine ⟨e₀ ((e₀.symm x).1, (max 0 δ)⁻¹ • (e₀.symm x).2),
      ⟨((e₀.symm x).1, (max 0 δ)⁻¹ • (e₀.symm x).2), ⟨mem_closedBall_zero_iff.2
        ((norm_fst_le (g x)).trans ((g.le_opNorm x).trans (mul_le_mul_of_nonneg_left
          (mem_closedBall_zero_iff.1 hxR) (norm_nonneg _)))), mem_closedBall_zero_iff.2 htδ⟩,
        rfl⟩, ?_⟩
    simp only [D, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
      LinearMap.smul_apply, hδ, Prod.mk.eta, LinearEquiv.apply_symm_apply]
  refine ⟨max (μ Y).toReal (μ (closedBall 0 R)).toReal, fun δ ↦ ?_⟩
  rcases le_or_gt δ 1 with hδ | hδ
  · calc μ (cthickening δ (S : Set E) ∩ closedBall 0 R)
        ≤ ENNReal.ofReal |max 0 δ ^ finrank ℝ T| * μ Y := (measure_mono (hkey δ)).trans_eq
          (himage _)
      _ ≤ ENNReal.ofReal (δ ^ 2) * ENNReal.ofReal (μ Y).toReal := by
          rw [ENNReal.ofReal_toReal (a := μ Y) (((isCompact_closedBall _ _).prod
            (isCompact_closedBall _ _)).image (LinearMap.continuous_of_finiteDimensional
              (e₀ : S × T →ₗ[ℝ] E))).measure_lt_top.ne,
            abs_of_nonneg (pow_nonneg (le_max_left 0 δ) _)]
          gcongr
          calc max 0 δ ^ finrank ℝ T ≤ max 0 δ ^ 2 :=
                pow_le_pow_of_le_one (le_max_left 0 δ) (max_le zero_le_one hδ)
                  (Nat.le_of_add_le_add_left
                    (hS.trans_eq (Submodule.finrank_add_eq_of_isCompl hT).symm))
            _ ≤ |δ| ^ 2 := pow_le_pow_left₀ (le_max_left 0 δ)
                (max_le (abs_nonneg δ) (le_abs_self δ)) 2
            _ = δ ^ 2 := sq_abs δ
      _ ≤ ENNReal.ofReal (max (μ Y).toReal (μ (closedBall 0 R)).toReal * δ ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg δ), mul_comm]
          gcongr
          exact le_max_left _ _
  · calc μ (cthickening δ (S : Set E) ∩ closedBall 0 R) ≤ μ (closedBall 0 R) :=
          measure_mono inter_subset_right
      _ = ENNReal.ofReal (μ (closedBall 0 R)).toReal :=
          (ENNReal.ofReal_toReal (isCompact_closedBall 0 R).measure_lt_top.ne).symm
      _ ≤ ENNReal.ofReal (max (μ Y).toReal (μ (closedBall 0 R)).toReal * δ ^ 2) :=
          ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_mul_of_one_le_right
            (le_max_of_le_left ENNReal.toReal_nonneg) (one_le_pow₀ hδ.le)))

/-- A continuous linear equivalence carrying the basis `b` to the basis `b'` carries `b.addHaar`
to `b'.addHaar`. -/
lemma Module.Basis.measurePreserving_addHaar {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (b : Basis ι ℝ E) (b' : Basis ι ℝ F)
    (f : E ≃L[ℝ] F) (hf : ∀ i, f (b i) = b' i) :
    MeasureTheory.MeasurePreserving f b.addHaar b'.addHaar :=
  have : FiniteDimensional ℝ F := Module.Finite.of_basis b'
  ⟨f.continuous.measurable, by
    rw [b.map_addHaar f]
    exact congrArg Basis.addHaar (Basis.eq_of_apply_eq fun i ↦ (b.map_apply _ i).trans (hf i))⟩

/-- Level sets of a nonzero linear map are Haar-null: each is empty or a translate of the
kernel, a proper subspace (`MeasureTheory.Measure.addHaar_submodule`). A hyperplane
`{y | ℓ y = c}`, `ℓ ≠ 0`, is one. -/
lemma MeasureTheory.Measure.addHaar_preimage_linearMap_singleton {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {L : E →ₗ[ℝ] F} (hL : L ≠ 0) (c : F) : μ (L ⁻¹' {c}) = 0 := by
  rcases (L ⁻¹' {c}).eq_empty_or_nonempty with h | ⟨q, hq⟩
  · rw [h, measure_empty]
  have h : L ⁻¹' {c} = (· + -q) ⁻¹' (LinearMap.ker L : Set E) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, SetLike.mem_coe, LinearMap.mem_ker, map_add,
      map_neg] at hq ⊢
    rw [hq, add_neg_eq_zero]
  rw [h, measure_preimage_add_right]
  exact addHaar_submodule μ _ (by rwa [Ne, LinearMap.ker_eq_top])

/-- A parametrized hyperplane meets two distinct hyperplanes in a null set: the preimage of
their intersection under `w ↦ p + L w` is Haar-null in `E₁`. -/
lemma MeasureTheory.Measure.addHaar_preimage_setOf_eq_inter_eq_zero {E E₁ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {k : ℕ}
    (hk : finrank ℝ E = k + 1) (hk₁ : finrank ℝ E₁ = k) (μ₁ : Measure E₁)
    [μ₁.IsAddHaarMeasure] {ℓ₀ : E →L[ℝ] ℝ} {n : E} (hn : ℓ₀ n = 1) {L : E₁ →L[ℝ] E}
    (hL : Injective L) (hℓL : ∀ w, ℓ₀ (L w) = 0) (p : E) {ℓ ℓ' : E →L[ℝ] ℝ} {c c' : ℝ}
    (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0) (hne : {y | ℓ y = c} ≠ {y | ℓ' y = c'}) :
    μ₁ ((fun w ↦ p + L w) ⁻¹' ({y | ℓ y = c} ∩ {y | ℓ' y = c'})) = 0 := by
  by_cases h1 : ℓ.comp L = 0
  · by_cases h2 : ℓ'.comp L = 0
    · refine measure_mono_null (fun w hw ↦ ?_) measure_empty
      have hli := ContinuousLinearMap.linearIndependent_of_setOf_eq_ne hw.1 hw.2 hℓ hℓ' hne
      have e1 := ContinuousLinearMap.apply_eq_mul_of_comp_eq_zero hk hk₁ hn hL hℓL
        (fun w ↦ by simpa using DFunLike.congr_fun h1 w)
      have e2 := ContinuousLinearMap.apply_eq_mul_of_comp_eq_zero hk hk₁ hn hL hℓL
        (fun w ↦ by simpa using DFunLike.congr_fun h2 w)
      have h0 := LinearIndependent.pair_iff.1 hli (ℓ' n) (-ℓ n) (LinearMap.ext fun y ↦ by
        simp [e1 y, e2 y]
        ring)
      exact hℓ (ContinuousLinearMap.ext fun y ↦ by simp [e1 y, neg_eq_zero.1 h0.2])
    · refine measure_mono_null (fun w hw ↦ ?_) (Measure.addHaar_preimage_linearMap_singleton μ₁
        (L := (ℓ'.comp L : E₁ →ₗ[ℝ] ℝ)) (fun h ↦ h2 (ContinuousLinearMap.coe_injective h))
          (c' - ℓ' p))
      simp only [mem_preimage, mem_singleton_iff, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply]
      have := hw.2
      simp only [mem_ofPred_eq, map_add] at this
      linarith
  · refine measure_mono_null (fun w hw ↦ ?_) (Measure.addHaar_preimage_linearMap_singleton μ₁
      (L := (ℓ.comp L : E₁ →ₗ[ℝ] ℝ)) (fun h ↦ h1 (ContinuousLinearMap.coe_injective h))
        (c - ℓ p))
    simp only [mem_preimage, mem_singleton_iff, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply]
    have := hw.1
    simp only [mem_ofPred_eq, map_add] at this
    linarith

/-- The integral of a density does not depend on the basis: a field of densities integrates to
the same value against the Haar measure of any basis, on any set. -/
lemma Module.Basis.setIntegral_addHaar_eq_of_abs_det {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    {ρ : E → Module.AbsDensity ℝ E W (Fin n)}
    (e e' : Basis (Fin n) ℝ E) (s : Set E) :
    ∫ x in s, ρ x e' ∂e'.addHaar = ∫ x in s, ρ x e ∂e.addHaar := by
  set L : E ≃L[ℝ] E := (e.equiv e' (Equiv.refl _)).toContinuousLinearEquiv
  have he' : ⇑e' = ⇑(L : E →L[ℝ] E) ∘ ⇑e := funext fun i ↦ by simp [L]
  have hdet : (L : E →L[ℝ] E).det ≠ 0 := by
    rw [ContinuousLinearMap.det]
    exact L.toLinearEquiv.isUnit_det'.ne_zero
  have hmap : e'.addHaar = ENNReal.ofReal |((L : E →L[ℝ] E).det)⁻¹| • e.addHaar := by
    rw [← Measure.map_linearMap_addHaar_eq_smul_addHaar e.addHaar hdet]
    refine Eq.trans ?_ (Basis.map_addHaar e L).symm
    congr 1
    exact Basis.eq_of_apply_eq fun i ↦ by simp [L]
  rw [hmap, Measure.restrict_smul, integral_smul_measure, he']
  simp_rw [fun x ↦ (ρ x).map_comp_continuousLinearMap]
  rw [integral_smul, smul_smul, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
    inv_mul_cancel₀ (abs_ne_zero.2 hdet), one_smul]
