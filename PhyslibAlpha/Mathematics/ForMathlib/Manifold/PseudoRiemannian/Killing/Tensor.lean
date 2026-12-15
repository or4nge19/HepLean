/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricTrace
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoFinrankOne
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.GeodesicPeano
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Tensor
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing.Collineation
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Difference
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDual
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Killing tensors and polynomial first integrals

* `CovariantDerivative.symmTensorDeriv` averages the covariant derivative over
  all slots, including the direction of differentiation.
* `CovariantDerivative.IsKillingTensor` is the kernel equation on differentiable
  symmetric covariant tensors, with no restriction on the rank.
* `CovariantDerivative.IsConformalKillingTensorWith` requires divisibility by the
  metric in the symmetric algebra.

## i. Overview

The quotient has rank one less than the field.

## ii. Key results

* `isKillingTensor_one_iff_isKilling_sharpL` identifies rank one with the Killing
  equation for the dual vector field.
* `isKillingTensor_iff_diagonal` and `isConformalKillingTensorWith_iff_diagonal`
  recover the full equations by polarization.
* `IsConformalKillingTensorWith.unique` proves uniqueness of the associated tensor
  when the quadratic form is nonzero.
* `IsKillingTensor.eq_of_isGeodesicOn` and
  `IsConformalKillingTensorWith.eq_of_isGeodesicOn` prove conservation along
  geodesics and null geodesics respectively. The parameter set may include either
  endpoint. No local extension of the velocity to a vector field is needed.
* `isKillingTensor_iff_firstIntegral_geodesicSpray` gives the converse even at
  corners, using one-sided Peano existence and polynomial uniqueness.

## iii. Table of contents

- A. Killing tensors and polynomial first integrals

## iv. References

* `Mathlib.Analysis.Calculus.MeanValue`
-/

/-!
## A. Killing tensors and polynomial first integrals
-/

public noncomputable section

open Bundle Filter NormedSpace PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {n : ℕ} {K : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ}

/-- The Killing operator, with the normalization for which the associated
homogeneous polynomial is the directional derivative on parallel arguments. -/
@[expose] def symmTensorDeriv (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (K : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ) (x : M) :
    (Fin (n + 1) → TangentSpace I x) →ₘₗ[ℝ] ℝ :=
  (LinearMap.uncurryLeft (M := fun _ ↦ TangentSpace I x) (cov.tensor K x)).symmetrize

omit [FiniteDimensional ℝ E] in
/-- Symmetrization leaves a repeated argument unchanged. -/
@[simp] lemma symmTensorDeriv_diag (x : M) (v : TangentSpace I x) :
    cov.symmTensorDeriv K x (fun _ ↦ v) = cov.tensor K x v (fun _ ↦ v) := by
  rw [symmTensorDeriv, MultilinearMap.symmetrize_diag]
  rfl

/-- The Killing tensor equation for an affine connection, including rank zero. -/
@[expose] def IsKillingTensor (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (K : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ) : Prop :=
  (∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
    ((trivializationAt E (TangentSpace I) x).tensorCoordinates K) x) ∧
  (∀ x (σ : Equiv.Perm (Fin n)), (K x).domDomCongr σ = K x) ∧
  ∀ x, cov.symmTensorDeriv K x = 0

/-- Polarization detects the vanishing of the entire Killing operator, including
the terms with distinct directions. -/
lemma isKillingTensor_iff_diagonal :
    cov.IsKillingTensor K ↔
      (∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
        ((trivializationAt E (TangentSpace I) x).tensorCoordinates K) x) ∧
      (∀ x (σ : Equiv.Perm (Fin n)), (K x).domDomCongr σ = K x) ∧
      ∀ x v, cov.tensor K x v (fun _ ↦ v) = 0 := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ⟨?_, ?_⟩
  · intro h v
    rw [← symmTensorDeriv_diag, h, zero_apply]
  · intro h
    exact MultilinearMap.ext_of_diagonal
      (MultilinearMap.domDomCongr_symmetrize _) (fun _ ↦ rfl)
      (fun v ↦ (symmTensorDeriv_diag x v).trans (h v))

/-- The zero field is a Killing tensor in every rank. -/
@[simp] lemma isKillingTensor_zero (cov : CovariantDerivative I E
    (TangentSpace I : M → Type _)) (n : ℕ) :
    cov.IsKillingTensor (0 : Π x, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ) := by
  have hd (x : M) : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates
        (0 : Π x, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ)) x :=
    (Trivialization.mdifferentiableAt_tensorCoordinates_iff_apply _
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)).mpr
      (fun _ _ ↦ mdifferentiableAt_const (c := (0 : ℝ)))
  refine isKillingTensor_iff_diagonal.mpr ⟨hd, fun _ _ ↦ rfl, fun x v ↦ ?_⟩
  rw [cov.tensor_zero]
  rfl

/-- Addition preserves the Killing equation for a fixed connection and rank. -/
lemma IsKillingTensor.add {U : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ}
    (hK : cov.IsKillingTensor K) (hU : cov.IsKillingTensor U) : cov.IsKillingTensor (K + U) := by
  refine isKillingTensor_iff_diagonal.mpr
    ⟨fun x ↦ (hK.1 x).add (hU.1 x), fun x σ ↦ ?_, fun x v ↦ ?_⟩
  · ext v
    exact congrArg₂ (· + ·) (DFunLike.congr_fun (hK.2.1 x σ) v)
      (DFunLike.congr_fun (hU.2.1 x σ) v)
  rw [cov.tensor_add (hK.1 x) (hU.1 x), LinearMap.add_apply, add_apply,
    (isKillingTensor_iff_diagonal.mp hK).2.2, (isKillingTensor_iff_diagonal.mp hU).2.2, zero_add]

/-- Constant scalar multiples are Killing tensors. -/
lemma IsKillingTensor.smul (hK : cov.IsKillingTensor K) (c : ℝ) :
    cov.IsKillingTensor (c • K) := by
  refine isKillingTensor_iff_diagonal.mpr
    ⟨fun x ↦ mdifferentiableAt_const.smul (hK.1 x), fun x σ ↦ ?_, fun x v ↦ ?_⟩
  · ext v
    exact congrArg (c • ·) (DFunLike.congr_fun (hK.2.1 x σ) v)
  have he : c • K = (fun _ : M ↦ c) • K := rfl
  rw [he, cov.tensor_smul mdifferentiableAt_const (hK.1 x)]
  simp [mvfderiv_const, (isKillingTensor_iff_diagonal.mp hK).2.2]

variable {γ : ℝ → M} {s : Set ℝ} {a b t : ℝ}

/-- **Transport identity on a geodesic.** The derivative of the polynomial in
the velocity is evaluation of the Killing operator on the velocity. Symmetry of
the original field is unnecessary. -/
lemma IsGeodesicOn.hasDerivWithinAt_tensor (hγ : cov.IsGeodesicOn γ s) (ht : t ∈ s)
    (hK : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) (γ t)).tensorCoordinates K) (γ t)) :
    HasDerivWithinAt (fun u ↦ K (γ u) (fun _ ↦ (velocityWithin I γ s u).2))
      (cov.symmTensorDeriv K (γ t) (fun _ ↦ (velocityWithin I γ s t).2)) s t := by
  by_cases hacc : AccPt t (𝓟 s)
  · obtain ⟨hv, ha⟩ := isGeodesicOn_iff_accelerationWithin_eq_zero.mp hγ
    let V : Π u, TangentSpace I (γ u) := fun u ↦ (velocityWithin I γ s u).2
    have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hacc.uniqueDiffWithinAt
    obtain ⟨hd, h⟩ := cov.mvfderivWithin_tensor_apply (v := fun _ ↦ V) hu
      (hγ.mdifferentiableWithinAt ht) hK (fun _ ↦ hv t ht)
      ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
    have hz (i : Fin n) : K (γ t) (Function.update (fun _ ↦ V t) i
        (cov.accelerationWithin γ s t)) = 0 :=
      (K (γ t)).map_coord_zero i (by rw [Function.update_self, ha t ht])
    have he : derivWithin (fun u ↦ K (γ u) (fun _ ↦ V u)) s t =
        cov.tensor K (γ t) (V t) (fun _ ↦ V t) +
          ∑ i, K (γ t) (Function.update (fun _ ↦ V t) i (cov.accelerationWithin γ s t)) := by
      rw [mvfderivWithin_eq_fderivWithin] at h
      exact h
    rw [Finset.sum_eq_zero (fun i _ ↦ hz i), add_zero] at he
    have h' := (mdifferentiableWithinAt_iff_differentiableWithinAt.mp hd).hasDerivWithinAt
    rw [he, ← symmTensorDeriv_diag] at h'
    exact h'
  · exact HasFDerivWithinAt.of_not_accPt hacc

/-- Constancy needs only the diagonal equation on the lifted curve itself. -/
lemma IsGeodesicOn.tensor_eq_of_symmTensorDeriv_eq_zero (hγ : cov.IsGeodesicOn γ s)
    (hs : IsPreconnected s)
    (hK : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) (γ t)).tensorCoordinates K) (γ t))
    (hz : ∀ t ∈ s, cov.symmTensorDeriv K (γ t) (fun _ ↦ (velocityWithin I γ s t).2) = 0)
    (ha : a ∈ s) (hb : b ∈ s) :
    K (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
      K (γ b) (fun _ ↦ (velocityWithin I γ s b).2) := by
  refine hs.convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun u ↦ K (γ u) (fun _ ↦ (velocityWithin I γ s u).2))
    (fun t ht ↦ (hγ.hasDerivWithinAt_tensor ht (hK t ht)).differentiableWithinAt) ?_ ha hb
  intro t ht
  by_cases hacc : AccPt t (𝓟 s)
  · have h := hγ.hasDerivWithinAt_tensor ht (hK t ht)
    rw [hz t ht] at h
    rw [← norm_eq_zero, ← norm_derivWithin_eq_norm_fderivWithin,
      h.derivWithin hacc.uniqueDiffWithinAt, norm_zero]
  · exact fderivWithin_zero_of_not_accPt hacc

/-- **Polynomial first integral** of a Killing tensor of any rank on an affinely
parametrized geodesic. This includes stationary velocities and closed intervals. -/
lemma IsKillingTensor.eq_of_isGeodesicOn (hK : cov.IsKillingTensor K)
    (hγ : cov.IsGeodesicOn γ s) (hs : IsPreconnected s) (ha : a ∈ s) (hb : b ∈ s) :
    K (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
      K (γ b) (fun _ ↦ (velocityWithin I γ s b).2) :=
  hγ.tensor_eq_of_symmTensorDeriv_eq_zero hs (fun t _ ↦ hK.1 (γ t))
    (fun t _ ↦ DFunLike.congr_fun (hK.2.2 (γ t)) _) ha hb

section Converse

open Set

/-- At every point, including a corner, the derivative is determined by
conservation on one-sided geodesics. Differentiability is needed only at that
point. Relative continuity of the coefficients supplies the geodesics. -/
lemma symmTensorDeriv_eq_zero_of_conserved_of_continuousOn {x : M}
    (hΓ : ContinuousOn (cov.connectionCoeff x) (extChartAt I x).target)
    (hd : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates K) x)
    (h : ∀ (γ : ℝ → M) (s : Set ℝ), cov.IsGeodesicOn γ s → IsPreconnected s →
      ∀ a ∈ s, ∀ b ∈ s, K (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
        K (γ b) (fun _ ↦ (velocityWithin I γ s b).2)) :
    cov.symmTensorDeriv K x = 0 := by
  obtain ⟨w, hn⟩ := cov.exists_eventually_isGeodesicOn_Icc hΓ
  refine MultilinearMap.ext_of_diagonal (MultilinearMap.domDomCongr_symmetrize _)
    (fun _ ↦ rfl) (MultilinearMap.diag_eq_of_mem_nhds (V := E)
      (w := w) (T := cov.symmTensorDeriv K x) (U := 0) ?_)
  filter_upwards [hn] with v hv'
  obtain ⟨T, hT, γ, hv, hg⟩ := hv'
  let s := Icc 0 T
  have h₀ : (0 : ℝ) ∈ s := left_mem_Icc.mpr hT.le
  have he : γ 0 = x := congrArg Bundle.TotalSpace.proj hv
  have hd' : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) (γ 0)).tensorCoordinates K) (γ 0) := he.symm ▸ hd
  have hp := hg.hasDerivWithinAt_tensor h₀ hd'
  have hu := uniqueDiffOn_Icc hT 0 h₀
  let P := fun q : TangentBundle I M ↦ cov.symmTensorDeriv K q.1 (fun _ ↦ q.2)
  have h₁ := hasDerivWithinAt_const (0 : ℝ) s (K (γ 0) (fun _ ↦ (velocityWithin I γ s 0).2))
  have hc : P (velocityWithin I γ s 0) = 0 := (hp.derivWithin hu).symm.trans
    ((h₁.congr_of_mem (fun t ht ↦ h γ s hg isPreconnected_Icc t ht 0 h₀) h₀).derivWithin hu)
  rw [hv] at hc
  exact hc

/-- **Converse to geodesic conservation** with continuous coefficients. -/
lemma isKillingTensor_iff_conserved_of_continuousOn
    (hΓ : ∀ x, ContinuousOn (cov.connectionCoeff x) (extChartAt I x).target)
    (hd : ∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates K) x)
    (hs : ∀ x (σ : Equiv.Perm (Fin n)), (K x).domDomCongr σ = K x) :
    cov.IsKillingTensor K ↔
      ∀ (γ : ℝ → M) (s : Set ℝ), cov.IsGeodesicOn γ s → IsPreconnected s →
        ∀ a ∈ s, ∀ b ∈ s, K (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
          K (γ b) (fun _ ↦ (velocityWithin I γ s b).2) :=
  ⟨fun h _ _ hg hc _ ha _ hb ↦ h.eq_of_isGeodesicOn hg hc ha hb,
    fun h ↦ ⟨hd, hs, fun x ↦ symmTensorDeriv_eq_zero_of_conserved_of_continuousOn
      (hΓ x) (hd x) h⟩⟩

/-- The homogeneous polynomial associated with a tensor on the tangent bundle. -/
@[expose] def velocityPolynomial
    (K : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ) (q : TangentBundle I M) : ℝ :=
  K q.1 (fun _ ↦ q.2)

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- Evaluation at a base point and vector. -/
@[simp] lemma velocityPolynomial_mk (x : M) (v : TangentSpace I x) :
    velocityPolynomial K ⟨x, v⟩ = K x (fun _ ↦ v) := rfl

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- A symmetric field is determined by its velocity polynomial. -/
lemma eq_of_velocityPolynomial_eq {U : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ}
    (hK : ∀ x (σ : Equiv.Perm (Fin n)), (K x).domDomCongr σ = K x)
    (hU : ∀ x (σ : Equiv.Perm (Fin n)), (U x).domDomCongr σ = U x)
    (h : velocityPolynomial K = velocityPolynomial U) : K = U :=
  funext fun x ↦ MultilinearMap.ext_of_diagonal (hK x) (hU x)
    (fun v ↦ congrFun h ⟨x, v⟩)

/-- A Killing tensor gives a first integral on the entire tangent bundle.
For singleton parameter sets the conclusion holds even though the velocity
of the projection need not be the supplied lift. -/
lemma IsKillingTensor.firstIntegral_geodesicSpray (hK : cov.IsKillingTensor K)
    {c : ℝ → TangentBundle I M} (hc : IsMIntegralCurveOn c cov.geodesicSpray s)
    (hs : IsPreconnected s) : Set.Subsingleton ((velocityPolynomial K ∘ c) '' s) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  by_cases hab : a = b
  · rw [hab]
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_convex hs.convex
    (Set.Nonempty.mono (interior_mono (hs.ordConnected.uIcc_subset ha hb))
      (by rw [uIcc, interior_Icc]; exact nonempty_Ioo.mpr (min_lt_max.mpr hab)))
  simp only [Function.comp_apply]
  rw [← hc.velocityWithin_proj_eq ha (hu _ ha), ← hc.velocityWithin_proj_eq hb (hu _ hb)]
  exact hK.eq_of_isGeodesicOn (hc.isGeodesicOn_proj hu) hs ha hb

/-- **Killing equation iff first integral of the geodesic spray**, in all
ranks on manifolds with corners. No uniqueness assumption is made. -/
lemma isKillingTensor_iff_firstIntegral_geodesicSpray
    (hΓ : ∀ p : M, ContinuousOn (cov.connectionCoeff p) (extChartAt I p).target)
    (hd : ∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates K) x)
    (hs : ∀ x (σ : Equiv.Perm (Fin n)), (K x).domDomCongr σ = K x) :
    cov.IsKillingTensor K ↔
      ∀ (c : ℝ → TangentBundle I M) (s : Set ℝ), IsMIntegralCurveOn c cov.geodesicSpray s →
        IsPreconnected s → Set.Subsingleton ((fun t ↦ K (c t).1 (fun _ ↦ (c t).2)) '' s) := by
  refine ⟨fun h _ _ hc hp ↦ h.firstIntegral_geodesicSpray hc hp, fun h ↦ ?_⟩
  apply (isKillingTensor_iff_conserved_of_continuousOn hΓ hd hs).mpr
  intro γ s hg hp a ha b hb
  exact h (velocityWithin I γ s) s hg hp (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)

variable [T2Space M] [IsManifold I 3 M] [ContMDiffCovariantDerivative cov 1]

/-- Conservation determines the Killing operator also at the boundary. -/
lemma symmTensorDeriv_eq_zero_of_conserved {x : M}
    (hd : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates K) x)
    (h : ∀ (γ : ℝ → M) (s : Set ℝ), cov.IsGeodesicOn γ s → IsPreconnected s →
      ∀ a ∈ s, ∀ b ∈ s, K (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
        K (γ b) (fun _ ↦ (velocityWithin I γ s b).2)) :
    cov.symmTensorDeriv K x = 0 := by
  exact symmTensorDeriv_eq_zero_of_conserved_of_continuousOn
    (cov.continuousOn_connectionCoeff_target x) hd h

/-- Conservation criterion for C¹ connections, including corners. -/
lemma isKillingTensor_iff_conserved
    (hd : ∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates K) x)
    (hs : ∀ x (σ : Equiv.Perm (Fin n)), (K x).domDomCongr σ = K x) :
    cov.IsKillingTensor K ↔
      ∀ (γ : ℝ → M) (s : Set ℝ), cov.IsGeodesicOn γ s → IsPreconnected s →
        ∀ a ∈ s, ∀ b ∈ s, K (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
          K (γ b) (fun _ ↦ (velocityWithin I γ s b).2) :=
  isKillingTensor_iff_conserved_of_continuousOn cov.continuousOn_connectionCoeff_target hd hs

end Converse

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {L : Π x : M, (Fin (n + 1) → TangentSpace I x) →ₘₗ[ℝ] ℝ}
  {A B : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ}

/-- The conformal Killing equation with associated symmetric tensor `A`.
The metric enters only as a pointwise quadratic factor. -/
@[expose] def IsConformalKillingTensorWith
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (L : Π x : M, (Fin (n + 1) → TangentSpace I x) →ₘₗ[ℝ] ℝ)
    (A : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ) : Prop :=
  (∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n + 1]→L[ℝ] ℝ)
    ((trivializationAt E (TangentSpace I) x).tensorCoordinates L) x) ∧
  (∀ x (σ : Equiv.Perm (Fin (n + 1))), (L x).domDomCongr σ = L x) ∧
  (∀ x (σ : Equiv.Perm (Fin n)), (A x).domDomCongr σ = A x) ∧
  ∀ x, cov.symmTensorDeriv L x = (A x).symmMulBilin metricForm

/-- The conformal equation is equivalent to the diagonal polynomial identity. -/
lemma isConformalKillingTensorWith_iff_diagonal :
    cov.IsConformalKillingTensorWith L A ↔
      (∀ x, MDifferentiableAt I 𝓘(ℝ, E [×n + 1]→L[ℝ] ℝ)
        ((trivializationAt E (TangentSpace I) x).tensorCoordinates L) x) ∧
      (∀ x (σ : Equiv.Perm (Fin (n + 1))), (L x).domDomCongr σ = L x) ∧
      (∀ x (σ : Equiv.Perm (Fin n)), (A x).domDomCongr σ = A x) ∧
      ∀ x v, cov.tensor L x v (fun _ ↦ v) = pseudoInner ℝ v v * A x (fun _ ↦ v) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ ?_
  exact MultilinearMap.symmetrize_eq_iff
    (T := LinearMap.uncurryLeft (M := fun _ ↦ TangentSpace I x) (cov.tensor L x))
    (U := (A x).mulBilin metricForm)

/-- A zero quotient gives precisely the Killing equation. -/
@[simp] lemma isConformalKillingTensorWith_zero :
    cov.IsConformalKillingTensorWith L (0 : Π x, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ) ↔
      cov.IsKillingTensor L := by
  rw [isConformalKillingTensorWith_iff_diagonal, isKillingTensor_iff_diagonal]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x v ↦ ?_, fun h ↦ ?_⟩
  · simpa using h.2 x v
  · exact ⟨fun _ _ ↦ rfl, fun x v ↦ by simp [h]⟩

/-- The conformal tensor equation is additive in the tensor and its factor. -/
lemma IsConformalKillingTensorWith.add
    {U : Π x : M, (Fin (n + 1) → TangentSpace I x) →ₘₗ[ℝ] ℝ}
    (hL : cov.IsConformalKillingTensorWith L A) (hU : cov.IsConformalKillingTensorWith U B) :
    cov.IsConformalKillingTensorWith (L + U) (A + B) := by
  refine isConformalKillingTensorWith_iff_diagonal.mpr
    ⟨fun x ↦ (hL.1 x).add (hU.1 x), fun x σ ↦ ?_, fun x σ ↦ ?_, fun x v ↦ ?_⟩
  · ext v
    exact congrArg₂ (· + ·) (DFunLike.congr_fun (hL.2.1 x σ) v)
      (DFunLike.congr_fun (hU.2.1 x σ) v)
  · ext v
    exact congrArg₂ (· + ·) (DFunLike.congr_fun (hL.2.2.1 x σ) v)
      (DFunLike.congr_fun (hU.2.2.1 x σ) v)
  rw [cov.tensor_add (hL.1 x) (hU.1 x), LinearMap.add_apply, add_apply,
    (isConformalKillingTensorWith_iff_diagonal.mp hL).2.2.2,
    (isConformalKillingTensorWith_iff_diagonal.mp hU).2.2.2, Pi.add_apply, add_apply, mul_add]

/-- Constant scalar multiples rescale the factor in every rank. -/
lemma IsConformalKillingTensorWith.smul (hL : cov.IsConformalKillingTensorWith L A) (c : ℝ) :
    cov.IsConformalKillingTensorWith (c • L) (c • A) := by
  refine isConformalKillingTensorWith_iff_diagonal.mpr
    ⟨fun x ↦ mdifferentiableAt_const.smul (hL.1 x), fun x σ ↦ ?_, fun x σ ↦ ?_, fun x v ↦ ?_⟩
  · ext v
    exact congrArg (c • ·) (DFunLike.congr_fun (hL.2.1 x σ) v)
  · ext v
    exact congrArg (c • ·) (DFunLike.congr_fun (hL.2.2.1 x σ) v)
  have he : c • L = (fun _ : M ↦ c) • L := rfl
  rw [he, cov.tensor_smul mdifferentiableAt_const (hL.1 x)]
  simp [mvfderiv_const, (isConformalKillingTensorWith_iff_diagonal.mp hL).2.2.2,
    mul_left_comm]

section RankOne

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {D : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {α : Π y : M, TangentSpace I y →L[ℝ] ℝ}
  {σ : Π x : M, (Fin 0 → TangentSpace I x) →ₘₗ[ℝ] ℝ}

/-- The diagonal of the metric Lie derivative detects exactly the contraction
of the connection difference with the given one-form. -/
lemma lieDerivativeMetric_sharpL_diag (cov : CovariantDerivative I E
    (TangentSpace I : M → Type _)) (hc : D.IsPseudoLeviCivitaConnection) {x : M}
    (hd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (α y)) x) (v : TangentSpace I x) :
    PseudoRiemannian.lieDerivativeMetric I (fun y ↦ sharpL (TangentSpace I y) (α y)) x v v =
      2 * (cov.homBundle (trivial I M ℝ) α x v v + α x (cov.difference D x v v)) := by
  rw [PseudoRiemannian.lieDerivativeMetric_eq_cov hc.isPseudoMetricCompatible hc.torsion
    hd.sharpL_bundle, ← real_pseudoInner_comm v, hc.isPseudoMetricCompatible.inner_cov_sharpL hd,
    homBundle_apply_eq_extend D _ hd, homBundle_apply_eq_extend cov _ hd,
    difference_apply_eq_extend, sub_apply, map_sub]
  ring

/-- Rank-one conformal Killing tensors are exactly the conformal Killing
fields under the musical isomorphism. The scalar factor is evaluation on
the empty tuple. Only its contraction with the given one-form constrains
the difference of the connections. -/
lemma isConformalKillingTensorWith_one_iff_isConformalKillingWith_sharpL_of_difference
    (hc : D.IsPseudoLeviCivitaConnection)
    (hD : ∀ x v, α x (cov.difference D x v v) = 0) :
    cov.IsConformalKillingTensorWith (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id ℝ) _ _
      (0 : Fin 1) (α y).toLinearMap) σ ↔
      PseudoRiemannian.IsConformalKillingWith I (fun y ↦ sharpL (TangentSpace I y) (α y))
        (fun x ↦ σ x 0) := by
  let X := fun y ↦ sharpL (TangentSpace I y) (α y)
  have he : (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (X y)) = α :=
    funext fun _ ↦ pseudoInnerSL_sharpL _
  rw [isConformalKillingTensorWith_iff_diagonal,
    PseudoRiemannian.isConformalKillingWith_iff_diagonal]
  have hσ (x : M) (v : TangentSpace I x) : σ x (fun _ ↦ v) = σ x 0 :=
    congrArg (σ x) (Subsingleton.elim _ _)
  constructor
  · rintro ⟨hd, -, -, hz⟩
    have hd' (x : M) := (mdifferentiableAt_tensorCoordinates_one_iff (I := I) (α := α)
      (p := x)).mp (hd x)
    refine ⟨fun x ↦ (hd' x).sharpL_bundle, fun x v ↦ ?_⟩
    have h := hz x v
    rw [cov.tensor_one_eq_homBundle, hσ] at h
    have h' : cov.homBundle (trivial I M ℝ) α x v v = pseudoInner ℝ v v * σ x 0 := h
    rw [lieDerivativeMetric_sharpL_diag cov hc (hd' x), hD, add_zero, h']
    ring
  · rintro ⟨hd, hk⟩
    have hα (x : M) : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (α y)) x := by
      rw [← he]
      exact (hd x).pseudoInnerSL_bundle
    refine ⟨fun x ↦ mdifferentiableAt_tensorCoordinates_one_iff.mpr (hα x),
      fun x τ ↦ ?_, fun x τ ↦ ?_, fun x v ↦ ?_⟩
    · have hτ : τ = 1 := Equiv.ext fun i ↦ Fin.ext (by omega)
      rw [hτ]
      rfl
    · have hτ : τ = 1 := Equiv.ext fun i ↦ Subsingleton.elim _ _
      rw [hτ]
      rfl
    rw [cov.tensor_one_eq_homBundle, hσ]
    have h := hk x v
    rw [lieDerivativeMetric_sharpL_diag cov hc (hα x), hD, add_zero, mul_assoc] at h
    exact (mul_left_cancel₀ two_ne_zero h).trans (mul_comm _ _)

/-- Rank-one conformal identification for the Levi-Civita connection. -/
lemma isConformalKillingTensorWith_one_iff_isConformalKillingWith_sharpL
    (hc : cov.IsPseudoLeviCivitaConnection) :
    cov.IsConformalKillingTensorWith (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id ℝ) _ _
      (0 : Fin 1) (α y).toLinearMap) σ ↔
      PseudoRiemannian.IsConformalKillingWith I (fun y ↦ sharpL (TangentSpace I y) (α y))
        (fun x ↦ σ x 0) :=
  isConformalKillingTensorWith_one_iff_isConformalKillingWith_sharpL_of_difference
    hc (by simp)

/-- The one-form Killing equation ignores every change of connection whose
diagonal values lie in its kernel. -/
lemma isKillingTensor_one_iff_isKilling_sharpL_of_difference
    (hc : D.IsPseudoLeviCivitaConnection) (hD : ∀ x v, α x (cov.difference D x v v) = 0) :
    cov.IsKillingTensor (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id ℝ) _ _
      (0 : Fin 1) (α y).toLinearMap) ↔
      PseudoRiemannian.IsKilling I (fun y ↦ sharpL (TangentSpace I y) (α y)) := by
  rw [← isConformalKillingTensorWith_zero, ← PseudoRiemannian.isConformalKillingWith_zero]
  exact isConformalKillingTensorWith_one_iff_isConformalKillingWith_sharpL_of_difference
    (σ := 0) hc hD

/-- A one-form is a Killing tensor for the Levi-Civita connection precisely when its
metric dual is a Killing field. Regularity of the section is part of both predicates. -/
lemma isKillingTensor_one_iff_isKilling_sharpL (hc : cov.IsPseudoLeviCivitaConnection)
    {α : Π y : M, TangentSpace I y →L[ℝ] ℝ} :
    cov.IsKillingTensor (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id ℝ) _ _
      (0 : Fin 1) (α y).toLinearMap) ↔
      PseudoRiemannian.IsKilling I (fun y ↦ sharpL (TangentSpace I y) (α y)) :=
  isKillingTensor_one_iff_isKilling_sharpL_of_difference hc (by simp)

end RankOne

/-- Uniqueness of the associated tensor. In dimension zero a scalar factor of
the zero metric would be arbitrary. -/
lemma IsConformalKillingTensorWith.unique [Nontrivial E]
    (hA : cov.IsConformalKillingTensorWith L A)
    (hB : cov.IsConformalKillingTensorWith L B) : A = B := by
  funext x
  have : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  exact MultilinearMap.symmMulBilin_inj
    (B := metricForm) (exists_inner_self_ne_zero (E := TangentSpace I x))
    (hA.2.2.1 x) (hB.2.2.1 x) ((hA.2.2.2 x).symm.trans (hB.2.2.2 x))

/-- For ranks at least two the associated tensor is unique even on a point. -/
lemma IsConformalKillingTensorWith.unique_of_pos (hn : 0 < n)
    (hA : cov.IsConformalKillingTensorWith L A)
    (hB : cov.IsConformalKillingTensorWith L B) : A = B := by
  cases subsingleton_or_nontrivial E with
  | inr h => exact hA.unique hB
  | inl h =>
    funext x
    have : Subsingleton (TangentSpace I x) := inferInstanceAs (Subsingleton E)
    ext v
    exact ((A x).map_coord_zero ⟨0, hn⟩ (Subsingleton.elim _ _)).trans
      ((B x).map_coord_zero ⟨0, hn⟩ (Subsingleton.elim _ _)).symm

/-- The factor is unique unless both the tangent dimension and the
associated rank are zero. -/
lemma IsConformalKillingTensorWith.unique_of_nontrivial_or_pos
    (h : Nontrivial E ∨ 0 < n) (hA : cov.IsConformalKillingTensorWith L A)
    (hB : cov.IsConformalKillingTensorWith L B) : A = B := by
  rcases h with h | h
  · exact hA.unique hB
  · exact hA.unique_of_pos h hB

/-- Constancy along a given geodesic only uses the vanishing of the
product of the metric square and the factor polynomial. -/
lemma IsConformalKillingTensorWith.eq_of_mul_eq_zero
    (hL : cov.IsConformalKillingTensorWith L A)
    (hγ : cov.IsGeodesicOn γ s) (hs : IsPreconnected s)
    (hn : ∀ t ∈ s, pseudoInner ℝ (velocityWithin I γ s t).2 (velocityWithin I γ s t).2 *
      A (γ t) (fun _ ↦ (velocityWithin I γ s t).2) = 0)
    (ha : a ∈ s) (hb : b ∈ s) :
    L (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
      L (γ b) (fun _ ↦ (velocityWithin I γ s b).2) := by
  refine hγ.tensor_eq_of_symmTensorDeriv_eq_zero hs (fun t _ ↦ hL.1 (γ t)) ?_ ha hb
  intro t ht
  let v : TangentSpace I (γ t) := (velocityWithin I γ s t).2
  exact (symmTensorDeriv_diag (cov := cov) (K := L) (γ t) v).trans
    (((isConformalKillingTensorWith_iff_diagonal.mp hL).2.2.2 (γ t) v).trans (hn t ht))

/-- Along a preconnected geodesic the vanishing product criterion is
also necessary. At an isolated time the velocity is zero by convention. -/
lemma IsConformalKillingTensorWith.conserved_iff_mul_eq_zero
    (hL : cov.IsConformalKillingTensorWith L A)
    (hγ : cov.IsGeodesicOn γ s) (hs : IsPreconnected s) :
    (∀ a ∈ s, ∀ b ∈ s, L (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
      L (γ b) (fun _ ↦ (velocityWithin I γ s b).2)) ↔
      ∀ t ∈ s, pseudoInner ℝ (velocityWithin I γ s t).2 (velocityWithin I γ s t).2 *
        A (γ t) (fun _ ↦ (velocityWithin I γ s t).2) = 0 := by
  refine ⟨fun h t ht ↦ ?_, fun h _ ha _ hb ↦ hL.eq_of_mul_eq_zero hγ hs h ha hb⟩
  by_cases ha : AccPt t (𝓟 s)
  · let v : TangentSpace I (γ t) := (velocityWithin I γ s t).2
    have hc := hasDerivWithinAt_const t s (L (γ t) (fun _ ↦ v))
    have hd := hγ.hasDerivWithinAt_tensor ht (hL.1 (γ t))
    have he := (hd.derivWithin ha.uniqueDiffWithinAt).symm.trans
      ((hc.congr_of_mem (fun u hu ↦ h u hu t ht) ht).derivWithin ha.uniqueDiffWithinAt)
    exact ((isConformalKillingTensorWith_iff_diagonal.mp hL).2.2.2 (γ t) v).symm.trans
      ((symmTensorDeriv_diag (cov := cov) (K := L) (γ t) v).symm.trans he)
  · rw [velocityWithin_of_not_accPt ha]
    simp

/-- **Null geodesic first integral** of a conformal Killing tensor of positive rank.
The null equation is used exactly at the evaluation of the symmetric product. -/
lemma IsConformalKillingTensorWith.eq_of_isGeodesicOn
    (hL : cov.IsConformalKillingTensorWith L A)
    (hγ : cov.IsGeodesicOn γ s) (hs : IsPreconnected s)
    (hn : ∀ t ∈ s, pseudoInner ℝ (velocityWithin I γ s t).2 (velocityWithin I γ s t).2 = 0)
    (ha : a ∈ s) (hb : b ∈ s) :
    L (γ a) (fun _ ↦ (velocityWithin I γ s a).2) =
      L (γ b) (fun _ ↦ (velocityWithin I γ s b).2) := by
  exact hL.eq_of_mul_eq_zero hγ hs (fun t ht ↦ by rw [hn t ht, zero_mul]) ha hb

end CovariantDerivative
