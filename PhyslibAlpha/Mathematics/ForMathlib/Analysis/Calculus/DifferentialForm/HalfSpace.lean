/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating.Determinant

/-!
# Stokes on a closed half-space

On an oriented real space of dimension `k + 1`, let `τ` be a compactly supported `k`-form that is
`C¹` on the closed half-space `{ℓ ≤ c}`.

## i. Overview

The oriented integral of `dτ` over the open half-space is
the integral of `τ` over the hyperplane `{ℓ = c}`, parametrized by `w ↦ p + L w` from any
`k`-dimensional space and oriented outward-first by a normal `n` with `ℓ n = 1`
(`setIntegral_extDeriv_halfSpace_eq`). This is the model case of Bourbaki, *Variétés* 11.2.3, with
the boundary orientation of 11.2.1. The integrals are against the Haar measures of the bases
`Module.finBasisOfFinrankEq`.

**Implementation notes**

The oriented density does not depend on the basis
(`Module.Basis.setIntegral_addHaar_eq_of_abs_det`). In the frame `(n, L ∘ b₁)`, `dτ` is the
alternating sum of directional derivatives: the normal one integrates to the boundary values
(`MeasureTheory.integral_Iic_prod_fderiv_eq_of_contDiffOn`), the tangential ones to `0`
(`MeasureTheory.integral_Iic_prod_fderiv_inr_eq_zero`).

Bourbaki asks the form to be `C¹` on the whole space; here `τ` is `C¹` only on the closed
half-space, as a form `C¹` up to the boundary of a polyhedron is.

## ii. Key results

* `setIntegral_extDeriv_halfSpace_eq`

## iii. Table of contents

- A. Stokes on a closed half-space

## iv. References

* `Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace`
-/

/-!
## A. Stokes on a closed half-space
-/

@[expose] public section

open Set Filter Module MeasureTheory Function
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  [Fact (finrank ℝ E₁ = k)]

/-- **Stokes on a closed half-space** (the model case of Bourbaki, *Variétés* 11.2.3): for a
compactly supported `k`-form `τ` on `E`, `C¹` on `{ℓ ≤ c}`, the oriented integral of `dτ` over
the half-space is the integral of `τ` over the hyperplane `{ℓ = c}`, parametrized by
`w ↦ p + L w` and oriented outward-first by `n` (`ℓ n = 1`). -/
lemma setIntegral_extDeriv_halfSpace_eq (o : Orientation ℝ E (Fin (k + 1)))
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} {n : E} (hn : ℓ n = 1) {L : E₁ →L[ℝ] E} (hL : Injective L)
    (hℓL : ∀ w, ℓ (L w) = 0) {p : E} (hp : ℓ p = c) {τ : E → E [⋀^Fin k]→L[ℝ] W}
    (hτ : ContDiffOn ℝ 1 τ {x | ℓ x ≤ c}) (hτc : HasCompactSupport τ) :
    ∫ x in {x | ℓ x < c}, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        extDeriv τ x (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar =
      ∫ w, o.frameSign (Fin.cons n (⇑L ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) •
        τ (p + L w) (⇑L ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)
        ∂(finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar := by
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  set b₁ := finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)
  set v : Fin (k + 1) → E := Fin.cons n (⇑L ∘ b₁) with hv
  set A₀ : (ℝ × E₁) →L[ℝ] E :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) n).coprod L
  have hA₀ : ∀ q : ℝ × E₁, A₀ q = q.1 • n + L q.2 := fun q ↦ by simp [A₀]
  have hℓA : ∀ q, ℓ (A₀ q) = q.1 := fun q ↦ by simp [hA₀, hn, hℓL]
  have hAi : Injective A₀ := by
    rintro ⟨t, z⟩ ⟨t', z'⟩ h
    obtain rfl : t = t' := by simpa [hℓA] using congrArg ℓ h
    simpa [hA₀, hL.eq_iff] using h
  have hdim : finrank ℝ (ℝ × E₁) = finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self, (Fact.out : finrank ℝ E₁ = k),
      (Fact.out : finrank ℝ E = k + 1), add_comm]
  set A : (ℝ × E₁) ≃L[ℝ] E :=
    (LinearMap.linearEquivOfInjective (A₀ : (ℝ × E₁) →ₗ[ℝ] E) hAi hdim).toContinuousLinearEquiv
  have hA : ∀ q, A q = q.1 • n + L q.2 := hA₀
  set eF : Fin 1 ⊕ Fin k ≃ Fin (k + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
  obtain ⟨b', hb'⟩ : ∃ b' : Basis (Fin (k + 1)) ℝ (ℝ × E₁),
      b' = ((OrthonormalBasis.singleton (Fin 1) ℝ).toBasis.prod b₁).reindex eF := ⟨_, rfl⟩
  have heF0 : eF.symm 0 = Sum.inl 0 := eF.symm_apply_eq.2 rfl
  have heFs : ∀ j : Fin k, eF.symm j.succ = Sum.inr j := fun j ↦
    eF.symm_apply_eq.2 (Fin.ext (by simp [eF]))
  have hb'0 : b' 0 = (1, 0) := by
    simp [hb', Basis.reindex_apply, heF0, Basis.prod_apply]
  have hb's : ∀ j : Fin k, b' j.succ = (0, b₁ j) := fun j ↦ by
    simp [hb', Basis.reindex_apply, heFs, Basis.prod_apply]
  have hAb' : ∀ i, A (b' i) = v i := fun i ↦ Fin.cases (by simp [hA, hb'0, v])
    (fun j ↦ by simp [hA, hb's, v]) i
  set bv : Basis (Fin (k + 1)) ℝ E := b'.map A.toLinearEquiv
  have hbv : ⇑bv = v := funext fun i ↦ by simp [bv, hAb']
  set eA : (ℝ × E₁) ≃ᵐ E := A.toHomeomorph.toMeasurableEquiv
  have hμ' : b'.addHaar = volume.prod b₁.addHaar := by
    rw [hb', Basis.addHaar_reindex, Basis.prod_addHaar]
    exact congrArg (fun μ : Measure ℝ ↦ μ.prod b₁.addHaar)
      (OrthonormalBasis.addHaar_eq_volume (OrthonormalBasis.singleton (Fin 1) ℝ))
  have hμv : bv.addHaar = Measure.map eA (volume.prod b₁.addHaar) := by
    rw [← hμ']
    exact (Basis.map_addHaar b' A).symm
  have hρ : ∀ x c, Module.Density.ofOrientation o (extDeriv τ x).toAlternatingMap c =
      o.frameSign c • extDeriv τ x c := fun x c ↦ Module.Density.ofOrientation_apply o _ c
  simp only [← hρ]
  rw [← Module.Basis.setIntegral_addHaar_eq_of_abs_det
    (ρ := fun x ↦ Module.Density.ofOrientation o (extDeriv τ x).toAlternatingMap) _ bv,
    hμv, hbv, setIntegral_map_equiv]
  simp only [hρ]
  have hℓA' : ∀ q, ℓ (A q) = q.1 := hℓA
  have hpre : eA ⁻¹' {x | ℓ x < c} = Iio c ×ˢ univ := by
    ext q
    simp [eA, hℓA']
  rw [hpre]
  have hdiff : ∀ q ∈ Iio c ×ˢ (univ : Set E₁), DifferentiableAt ℝ τ (A q) := fun q hq ↦
    (hτ.contDiffAt (mem_of_superset ((isOpen_lt ℓ.continuous continuous_const).mem_nhds
      (by simpa [hℓA'] using hq.1)) fun x (hx : ℓ x < c) ↦ hx.le)).differentiableAt one_ne_zero
  set G : Fin (k + 1) → ℝ × E₁ → W := fun i q ↦ τ (A q) (i.removeNth v)
  have hG : ∀ i, ContDiffOn ℝ 1 (G i) (Iic c ×ˢ univ) := fun i ↦
    (ContinuousAlternatingMap.apply ℝ E W (i.removeNth v)).contDiff.comp_contDiffOn
      (hτ.comp A.contDiff.contDiffOn fun q hq ↦ by simpa [hℓA'] using hq.1)
  have hGc : ∀ i, HasCompactSupport (G i) := fun i ↦
    (hτc.comp_homeomorph A.toHomeomorph).comp_left
      (g := ContinuousAlternatingMap.apply ℝ E W (i.removeNth v)) (map_zero _)
  have hGA : ∀ i, G i = (fun y ↦ τ y (i.removeNth v)) ∘ A := fun i ↦ rfl
  have hfd : ∀ i, ∀ q ∈ Iio c ×ˢ (univ : Set E₁),
      fderiv ℝ (fun y ↦ τ y (i.removeNth v)) (A q) (v i) = fderiv ℝ (G i) q (b' i) :=
    fun i q hq ↦ by
      rw [hGA, fderiv_comp (g := fun y ↦ τ y (i.removeNth v)) q ((ContinuousAlternatingMap.apply
        ℝ E W (i.removeNth v)).differentiableAt.comp _ (hdiff q hq)) A.differentiableAt, A.fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hAb']
  have hint : ∀ i, IntegrableOn (fun q ↦ fderiv ℝ (G i) q (b' i)) (Iio c ×ˢ univ)
      (volume.prod b₁.addHaar) := fun i ↦
    (MeasureTheory.integrableOn_Iic_prod_fderiv_apply b₁.addHaar (hG i) (hGc i) (b' i)).mono_set
      (prod_mono Iio_subset_Iic_self subset_rfl)
  have hae : (Iio c ×ˢ univ : Set (ℝ × E₁)) =ᵐ[volume.prod b₁.addHaar] Iic c ×ˢ univ :=
    Measure.set_prod_ae_eq (Iio_ae_eq_Iic (μ := volume)) Filter.EventuallyEqSet.rfl
  have heA : ∀ q, eA q = A q := fun q ↦ rfl
  rw [setIntegral_congr_fun (g := fun q ↦ o.frameSign v • ∑ i : Fin (k + 1),
      (-1 : ℤ) ^ i.val • fderiv ℝ (G i) q (b' i)) (measurableSet_Iio.prod MeasurableSet.univ)
    fun q hq ↦ by
      rw [heA, extDeriv_apply (hdiff q hq)]
      exact congrArg (o.frameSign v • ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hfd i q hq])]
  simp_rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [integral_smul, integral_finsetSum
    (f := fun (i : Fin (k + 1)) q ↦ (-1 : ℝ) ^ (i : ℕ) • fderiv ℝ (G i) q (b' i))
    _ fun i _ ↦ (hint i).smul _, Fin.sum_univ_succ]
  simp_rw [integral_smul]
  rw [Measure.restrict_congr_set hae, hb'0,
    MeasureTheory.integral_Iic_prod_fderiv_eq_of_contDiffOn _ (hG 0) (hGc 0)]
  simp_rw [hb's, MeasureTheory.integral_Iic_prod_fderiv_inr_eq_zero _ (hG _) (hGc _), smul_zero,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_smul]
  have h2 : (A.symm p).1 = c := by rw [← hℓA', A.apply_symm_apply, hp]
  have hw₀ : p = c • n + L (A.symm p).2 := by
    rw [← h2, ← hA, A.apply_symm_apply]
  congr 1
  rw [hw₀]
  simp_rw [add_assoc, ← map_add]
  rw [integral_add_left_eq_self (fun w ↦ τ (c • n + L w) (⇑L ∘ ⇑b₁)) (A.symm p).2]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [G, hA, hv, Fin.removeNth_zero]
