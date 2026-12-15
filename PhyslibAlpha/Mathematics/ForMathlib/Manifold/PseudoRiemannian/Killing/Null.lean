/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.NullPolarization
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Exponential
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing.Tensor

/-!
# Conformal Killing tensors from null geodesics

On an indefinite manifold, the symmetric derivative is divisible by the metric
exactly when its diagonal vanishes on the null cone.

## i. Overview

For metric connections
with continuous coefficients, conservation on null geodesics detects this
condition at each interior point. At a corner the same calculation applies
to each null line admitting a nonzero chord into the interior.

## ii. Key results

* `existsUnique_isConformalKillingTensorWith_iff_null`
* `symmTensorDeriv_eq_zero_of_conserved_on_null`
* `existsUnique_isConformalKillingTensorWith_iff_conserved_on_null`

## iii. Table of contents

- A. Conformal Killing tensors from null geodesics

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.NullPolarization`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Exponential`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing.Tensor`
-/

/-!
## A. Conformal Killing tensors from null geodesics
-/

public noncomputable section

open Bundle Filter NormedSpace PseudoInnerProductSpace Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {n : ℕ} {L : Π x : M, (Fin (n + 1) → TangentSpace I x) →ₘₗ[ℝ] ℝ}

/-- The conformal Killing equation on an indefinite manifold is exactly
the vanishing of the symmetric derivative on the null cone. -/
lemma existsUnique_isConformalKillingTensorWith_iff_null
    (hp : ∀ x : M, ∃ v : TangentSpace I x, 0 < pseudoInner ℝ v v)
    (hn : ∀ x : M, ∃ v : TangentSpace I x, pseudoInner ℝ v v < 0)
    (hd : ∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n + 1]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates L) x)
    (hs : ∀ x (σ : Equiv.Perm (Fin (n + 1))), (L x).domDomCongr σ = L x) :
    (∃! A, cov.IsConformalKillingTensorWith L A) ↔
      ∀ x (v : TangentSpace I x), pseudoInner ℝ v v = 0 →
        cov.symmTensorDeriv L x (fun _ ↦ v) = 0 := by
  constructor
  · rintro ⟨A, hA, -⟩ x v hv
    rw [hA.2.2.2, MultilinearMap.symmMulBilin_diag, metricForm_apply, hv, zero_mul]
  intro h
  have ha (x : M) := (MultilinearMap.exists_symmMulBilin_iff_eq_zero_on_null
    (T := cov.symmTensorDeriv L x) (B := metricForm)
    (MultilinearMap.domDomCongr_symmetrize _) (hp x) (hn x)).mpr (h x)
  choose A hA using ha
  refine ⟨A, ⟨hd, hs, fun x ↦ (hA x).1, fun x ↦ (hA x).2⟩, fun U hU ↦ ?_⟩
  funext x
  obtain ⟨v, hv⟩ := hp x
  exact MultilinearMap.symmMulBilin_inj (B := metricForm) ⟨v, hv.ne'⟩
    (hU.2.2.1 x) (hA x).1 ((hU.2.2.2 x).symm.trans (hA x).2)

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- A single inward null chord detects the symmetric derivative in its
direction by conservation on null geodesics. -/
lemma symmTensorDeriv_eq_zero_of_conserved_on_null {x : M} {v : TangentSpace I x}
    (hc : cov.IsPseudoMetricCompatible)
    (hΓ : ContinuousOn (cov.connectionCoeff x) (extChartAt I x).target)
    (hd : MDifferentiableAt I 𝓘(ℝ, E [×n + 1]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates L) x)
    (hv : pseudoInner ℝ v v = 0)
    (hi : let w : E := v
      ∃ c : ℝ, c ≠ 0 ∧ extChartAt I x x + c • w ∈ interior (range I))
    (h : ∀ (γ : ℝ → M) (s : Set ℝ), cov.IsGeodesicOn γ s → IsPreconnected s →
      (∀ t ∈ s, pseudoInner ℝ (velocityWithin I γ s t).2 (velocityWithin I γ s t).2 = 0) →
      ∀ a ∈ s, ∀ b ∈ s, L (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
        L (γ b) (fun _ ↦ (velocityWithin I γ s b).2)) :
    cov.symmTensorDeriv L x (fun _ ↦ v) = 0 := by
  let w : E := v
  obtain ⟨c, hne, hi⟩ := hi
  obtain ⟨T, hT, γ, he, hg⟩ :=
    cov.exists_isGeodesicOn_Icc_of_mem_interior hΓ (c • w) hi
  let s := Icc 0 T
  have h₀ : (0 : ℝ) ∈ s := left_mem_Icc.mpr hT.le
  let q (u : TangentBundle I M) := pseudoInner ℝ u.2 u.2
  have hz : q (velocityWithin I γ s 0) = 0 := by
    rw [he]
    exact (real_pseudoInner_smul_left c v (c • v)).trans
      (by rw [pseudoInner_smul_right, hv, mul_zero, mul_zero])
  have hn (t : ℝ) (ht : t ∈ s) : q (velocityWithin I γ s t) = 0 :=
    (hc.pseudoInner_snd_eq_of_isMIntegralCurveOn
      (isGeodesicOn_iff_isMIntegralCurveOn.mp hg) ht).trans hz
  have hx : γ 0 = x := congrArg Bundle.TotalSpace.proj he
  have hd' : MDifferentiableAt I 𝓘(ℝ, E [×n + 1]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) (γ 0)).tensorCoordinates L) (γ 0) := hx.symm ▸ hd
  have hu := uniqueDiffOn_Icc hT 0 h₀
  let P := velocityPolynomial (cov.symmTensorDeriv L)
  have h₁ := hasDerivWithinAt_const (0 : ℝ) s (L (γ 0) (fun _ ↦ (velocityWithin I γ s 0).2))
  have h₂ : P (velocityWithin I γ s 0) = 0 :=
    ((hg.hasDerivWithinAt_tensor h₀ hd').derivWithin hu).symm.trans
      ((h₁.congr_of_mem (fun t ht ↦ h γ s hg isPreconnected_Icc hn t ht 0 h₀) h₀).derivWithin hu)
  rw [he] at h₂
  have h₃ : cov.symmTensorDeriv L x (fun _ ↦ c • v) = 0 := h₂
  rw [MultilinearMap.map_smul_univ _ (fun _ ↦ c) (fun _ ↦ v)] at h₃
  exact (smul_eq_zero.mp h₃).resolve_left (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hne)

/-- **Null geodesic characterization of conformal Killing tensors.**
The metric may have any indefinite signature. Metric compatibility propagates
nullity and continuous connection coefficients furnish the test geodesics. -/
lemma existsUnique_isConformalKillingTensorWith_iff_conserved_on_null
    [BoundarylessManifold I M] (hc : cov.IsPseudoMetricCompatible)
    (hΓ : ∀ x, ContinuousOn (cov.connectionCoeff x) (extChartAt I x).target)
    (hp : ∀ x : M, ∃ v : TangentSpace I x, 0 < pseudoInner ℝ v v)
    (hn : ∀ x : M, ∃ v : TangentSpace I x, pseudoInner ℝ v v < 0)
    (hd : ∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n + 1]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates L) x)
    (hs : ∀ x (σ : Equiv.Perm (Fin (n + 1))), (L x).domDomCongr σ = L x) :
    (∃! A, cov.IsConformalKillingTensorWith L A) ↔
      ∀ (γ : ℝ → M) (s : Set ℝ), cov.IsGeodesicOn γ s → IsPreconnected s →
        (∀ t ∈ s, pseudoInner ℝ (velocityWithin I γ s t).2 (velocityWithin I γ s t).2 = 0) →
        ∀ a ∈ s, ∀ b ∈ s, L (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
          L (γ b) (fun _ ↦ (velocityWithin I γ s b).2) := by
  constructor
  · rintro ⟨A, hA, -⟩ γ s hg hpre hv a ha b hb
    exact hA.eq_of_isGeodesicOn hg hpre hv ha hb
  intro h
  refine (existsUnique_isConformalKillingTensorWith_iff_null hp hn hd hs).mpr ?_
  intro x v hv
  refine symmTensorDeriv_eq_zero_of_conserved_on_null hc (hΓ x) (hd x) hv ?_ h
  have hi : extChartAt I x x ∈ interior (range I) := BoundarylessManifold.isInteriorPoint
  let w : E := v
  have ht : Tendsto (fun c : ℝ ↦ extChartAt I x x + c • w) (𝓝[≠] 0)
      (𝓝 (extChartAt I x x)) := by
    have hc' : Continuous (fun c : ℝ ↦ extChartAt I x x + c • w) := by fun_prop
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa only [zero_smul, add_zero] using hc'.tendsto 0
  exact (eventually_mem_nhdsWithin.and (ht.eventually (isOpen_interior.eventually_mem hi))).exists

end CovariantDerivative
