/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LocalIsometry
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Exponential
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.FiberDerivative

/-!
# Geodesics under local isometries

The tangent map of a local isometry takes horizontal lifts to horizontal lifts by naturality
of the Levi-Civita connection.

## i. Overview

In particular it relates the sprays, so it carries their integral
curves to integral curves. This works on arbitrary parameter sets, including endpoints at the
boundary of a manifold with corners.

## ii. Key results

* `PseudoRiemannian.IsLocalIsometryAt.mfderiv_tangentMap_horizontalLift` gives naturality
  of horizontal lifts at a point.
* `CovariantDerivative.IsGeodesicOn.comp_isLocalIsometry` transports geodesics.
* `PseudoRiemannian.IsLocalIsometry.geodesicDomain_subset` gives the inclusion of time domains.
* `PseudoRiemannian.IsLocalIsometry.map_exp` intertwines the exponential maps everywhere the
  source exponential is defined.

## iii. Table of contents

- A. Geodesics under local isometries

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Proposition 3.59 and the discussion preceding Proposition 3.62, pp. 90–91.
-/

/-!
## A. Geodesics under local isometries
-/

public section

open Bundle Filter Set CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff Topology

section Vertical

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- The differential of a tangent map takes the vertical lift of `w` to that of `df w`.
This uses only differentiability of the tangent map at the given tangent vector. -/
lemma MDifferentiableAt.tangentMap_verticalAt {f : M → N} {v : TangentBundle I M}
    (h : MDifferentiableAt I.tangent J.tangent (tangentMap I J f) v)
    (w : TangentSpace I v.proj) :
    mfderiv I.tangent J.tangent (tangentMap I J f) v (verticalAt (IB := I) v w) =
      verticalAt (IB := J) (tangentMap I J f v) (mfderiv I J f v.proj w) := by
  obtain ⟨x, u⟩ := v
  let L : E →L[𝕜] F := mfderiv I J f x
  have hi := (Bundle.hasMFDerivAt_fiberInclusion (IB := I) (F := E) (E := TangentSpace I)
    x u).congr_of_eventuallyEq_abuse (f₁ := fun z : E ↦ (⟨x, z⟩ : TangentBundle I M))
      (.of_forall fun z ↦ congrArg (TotalSpace.mk' E (E := TangentSpace I) x)
        (TangentBundle.symm_trivializationAt_self (I := I) x z).symm)
  have hj := (Bundle.hasMFDerivAt_fiberInclusion (IB := J) (F := F) (E := TangentSpace J)
    (f x) (L u)).congr_of_eventuallyEq_abuse (f₁ := fun z : F ↦ (⟨f x, z⟩ : TangentBundle J N))
      (.of_forall fun z ↦ congrArg (TotalSpace.mk' F (E := TangentSpace J) (f x))
        (TangentBundle.symm_trivializationAt_self (I := J) (f x) z).symm)
  have h₁ := h.hasMFDerivAt.comp (f := fun z : E ↦ (⟨x, z⟩ : TangentBundle I M)) u hi
  have h₂ := hj.comp (f := ⇑L) u (hasMFDerivAt_iff_hasFDerivAt.2 L.hasFDerivAt)
  simp only [verticalAt, TangentBundle.continuousLinearMapAt_trivializationAt_self]
  exact DFunLike.congr_fun (h₁.mfderiv.symm.trans h₂.mfderiv) w

end Vertical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J 1 F (TangentSpace J : N → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {covN : CovariantDerivative J F (TangentSpace J : N → Type _)}
  {f : M → N} {s : Set ℝ}

/-- The tangent map of a `C²` local isometry preserves horizontal lifts. -/
lemma PseudoRiemannian.IsLocalIsometryAt.mfderiv_tangentMap_horizontalLift
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcovN : covN.IsPseudoLeviCivitaConnection)
    {x : M} (hf : IsLocalIsometryAt I J 2 f x) (w u : TangentSpace I x) :
    mfderiv I.tangent J.tangent (tangentMap I J f) ⟨x, w⟩ (cov.horizontalLift ⟨x, w⟩ u) =
      covN.horizontalLift (tangentMap I J f ⟨x, w⟩) (mfderiv I J f x u) := by
  let Z := FiberBundle.extend F (mfderiv I J f x w)
  let Y := VectorField.mpullback I J f Z
  have hZ : MDiffAt (T% Z) (f x) := FiberBundle.mdifferentiableAt_extend J F _
  have hY : MDiffAt (T% Y) x :=
    hZ.mpullback_vectorField hf.contMDiffAt hf.isInvertible_mfderiv le_rfl
  have hrel : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Y y) = Z (f y) :=
    hf.eventually_isInvertible_mfderiv.mono fun y hy ↦ by
      simp only [Y, VectorField.mpullback_apply, hy.self_apply_inverse]
  have hw : Y x = w := hf.isIsometricAt.injective
    (hrel.self_of_nhds.trans (FiberBundle.extend_apply_self F _))
  have hT : MDifferentiableAt I.tangent J.tangent (tangentMap I J f) ⟨x, Y x⟩ :=
    (hf.contMDiffAt.contMDiffAt_tangentMap (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have he : tangentMap I J f ∘ (fun y ↦ TotalSpace.mk' E y (Y y)) =ᶠ[𝓝 x]
      (fun z ↦ TotalSpace.mk' F z (Z z)) ∘ f :=
    hrel.mono fun y hy ↦ congrArg (TotalSpace.mk' F (f y)) hy
  have hd := he.mfderiv_eq (I := I) (I' := J.tangent)
  rw [mfderiv_comp x hT hY, mfderiv_comp x hZ (hf.mdifferentiableAt two_ne_zero)] at hd
  have hdu : mfderiv I.tangent J.tangent (tangentMap I J f) ⟨x, Y x⟩
      (mfderiv I I.tangent (T% Y) x u) =
      mfderiv J J.tangent (T% Z) (f x) (mfderiv I J f x u) :=
    DFunLike.congr_fun hd u
  rw [← hw, cov.horizontalLift_eq hY, map_sub, hT.tangentMap_verticalAt, hdu,
    hf.mfderiv_cov_apply hcov hcovN le_rfl hZ hrel]
  have heq : tangentMap I J f ⟨x, Y x⟩ = ⟨f x, Z (f x)⟩ := he.eq_of_nhds
  rw [heq, covN.horizontalLift_eq hZ]

/-- The tangent map carries integral curves of the geodesic spray to integral curves of the
target spray. The local isometry condition is needed only along the projected curve. -/
lemma IsMIntegralCurveOn.tangentMap_of_isLocalIsometry
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcovN : covN.IsPseudoLeviCivitaConnection)
    {c : ℝ → TangentBundle I M} (hc : IsMIntegralCurveOn c cov.geodesicSpray s)
    (hf : ∀ t ∈ s, IsLocalIsometryAt I J 2 f (c t).proj) :
    IsMIntegralCurveOn (tangentMap I J f ∘ c) covN.geodesicSpray s := by
  intro t ht
  have hd : MDifferentiableAt I.tangent J.tangent (tangentMap I J f) (c t) :=
    ((hf t ht).contMDiffAt.contMDiffAt_tangentMap (m := 1)
      (by norm_num)).mdifferentiableAt one_ne_zero
  have hcomp : mfderiv I.tangent J.tangent (tangentMap I J f) (c t) ∘L
      ((1 : ℝ →L[ℝ] ℝ).smulRight (cov.geodesicSpray (c t))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (covN.geodesicSpray (tangentMap I J f (c t))) := by
    ext1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul]
    exact (hf t ht).mfderiv_tangentMap_horizontalLift hcov hcovN (c t).2 (c t).2
  exact (hd.hasMFDerivAt.comp_hasMFDerivWithinAt t (hc t ht)).congr_mfderiv hcomp

/-- A local isometry maps geodesics to geodesics on any parameter set. -/
lemma CovariantDerivative.IsGeodesicOn.comp_isLocalIsometry
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcovN : covN.IsPseudoLeviCivitaConnection)
    {γ : ℝ → M} (hγ : cov.IsGeodesicOn γ s) (hf : ∀ t ∈ s, IsLocalIsometryAt I J 2 f (γ t)) :
    covN.IsGeodesicOn (f ∘ γ) s := by
  have h := IsMIntegralCurveOn.tangentMap_of_isLocalIsometry hcov hcovN
    (c := velocityWithin I γ s) hγ hf
  refine h.congr fun t ht ↦ ?_
  by_cases ha : AccPt t (𝓟 s)
  · exact TotalSpace.ext rfl (heq_of_eq (velocityWithin_comp_left
      ((hf t ht).mdifferentiableAt two_ne_zero) (hγ.mdifferentiableWithinAt ht)
      ha.uniqueDiffWithinAt))
  · rw [Function.comp_apply, velocityWithin_of_not_accPt ha, velocityWithin_of_not_accPt ha]
    simp only [tangentMap, Function.comp_apply, map_zero]

namespace PseudoRiemannian.IsLocalIsometry

/-- A local isometry can extend the lifetime of a geodesic. Every source time belongs to
the target domain, without any uniqueness or completeness condition. -/
lemma geodesicDomain_subset (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hf : IsLocalIsometry I J 2 f)
    (v : TangentBundle I M) :
    cov.geodesicDomain v ⊆ covN.geodesicDomain (tangentMap I J f v) := by
  rintro t ⟨c, s, hs, h₀, ht, hcv, hc⟩
  exact ⟨_, s, hs, h₀, ht, congrArg (tangentMap I J f) hcv,
    hc.tangentMap_of_isLocalIsometry hcov hcovN fun _ _ ↦ hf _⟩

/-- A left inverse which is itself a local isometry gives equality of time
domains. Both inclusions use existence alone. -/
lemma geodesicDomain_eq_of_leftInverse {g : N → M}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hf : IsLocalIsometry I J 2 f) (hg : IsLocalIsometry J I 2 g)
    (hgf : Function.LeftInverse g f) (v : TangentBundle I M) :
    cov.geodesicDomain v = covN.geodesicDomain (tangentMap I J f v) := by
  refine Set.Subset.antisymm (hf.geodesicDomain_subset hcov hcovN _) ?_
  have h := hg.geodesicDomain_subset hcovN hcov (tangentMap I J f v)
  rw [← tangentMap_comp_at v ((hg _).mdifferentiableAt two_ne_zero)
    ((hf _).mdifferentiableAt two_ne_zero), hgf.id, tangentMap_id] at h
  exact h

/-- Equality of exponential domains under pullback by a split local isometry. -/
lemma expDomain_eq_preimage_of_leftInverse {g : N → M}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hf : IsLocalIsometry I J 2 f) (hg : IsLocalIsometry J I 2 g)
    (hgf : Function.LeftInverse g f) :
    cov.expDomain = tangentMap I J f ⁻¹' covN.expDomain := by
  ext v
  exact Set.ext_iff.mp (hf.geodesicDomain_eq_of_leftInverse hcov hcovN hg hgf v) 1

variable [T2Space N]

/-- At each time in the source domain, push the witness chosen at that time forward.
Uniqueness is used only for the target spray. No compatibility between different
source witnesses is needed. -/
lemma map_maximalIntegralCurve_geodesicSpray
    (hN : ContMDiff J.tangent J.tangent.tangent 1 (T% covN.geodesicSpray))
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hf : IsLocalIsometry I J 2 f) {v : TangentBundle I M} {t : ℝ}
    (ht : t ∈ cov.geodesicDomain v) :
    tangentMap I J f (maximalIntegralCurve cov.geodesicSpray v t) =
      maximalIntegralCurve covN.geodesicSpray (tangentMap I J f v) t := by
  have : T2Space (TangentBundle J N) := FiberBundle.t2Space_totalSpace
  have h : t ∈ maximalIntegralCurveDomain cov.geodesicSpray v := ht
  rw [maximalIntegralCurve, dite_eq_left h]
  obtain ⟨s, hs, h₀, ht', hv, hc⟩ := h.choose_spec
  exact ((eqOn_maximalIntegralCurve hN hs h₀ (congrArg (tangentMap I J f) hv)
    (hc.tangentMap_of_isLocalIsometry hcov hcovN fun _ _ ↦ hf _)).2 ht').symm

/-- With a local-isometric left inverse, both maximal curves take their
initial values at exactly the same excluded times. Naturality holds on all
of the real line with the library's default-value convention. -/
lemma map_maximalIntegralCurve_geodesicSpray_of_leftInverse {g : N → M}
    (hN : ContMDiff J.tangent J.tangent.tangent 1 (T% covN.geodesicSpray))
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hf : IsLocalIsometry I J 2 f) (hg : IsLocalIsometry J I 2 g)
    (hgf : Function.LeftInverse g f) (v : TangentBundle I M) (t : ℝ) :
    tangentMap I J f (maximalIntegralCurve cov.geodesicSpray v t) =
      maximalIntegralCurve covN.geodesicSpray (tangentMap I J f v) t := by
  by_cases ht : t ∈ cov.geodesicDomain v
  · exact hf.map_maximalIntegralCurve_geodesicSpray hN hcov hcovN ht
  have h₁ : t ∉ maximalIntegralCurveDomain cov.geodesicSpray v := ht
  rw [hf.geodesicDomain_eq_of_leftInverse hcov hcovN hg hgf v] at ht
  have h₂ : t ∉ maximalIntegralCurveDomain covN.geodesicSpray (tangentMap I J f v) := ht
  rw [maximalIntegralCurve, dite_eq_right h₁, maximalIntegralCurve, dite_eq_right h₂]

/-- Naturality of the exponential map including excluded vectors when the
inverse local isometry ensures equality of domains. -/
lemma map_exp_of_leftInverse {g : N → M}
    (hN : ContMDiff J.tangent J.tangent.tangent 1 (T% covN.geodesicSpray))
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hf : IsLocalIsometry I J 2 f) (hg : IsLocalIsometry J I 2 g)
    (hgf : Function.LeftInverse g f) (v : TangentBundle I M) :
    f (cov.exp v) = covN.exp (tangentMap I J f v) :=
  congrArg TotalSpace.proj
    (hf.map_maximalIntegralCurve_geodesicSpray_of_leftInverse hN hcov hcovN hg hgf v 1)

variable [IsManifold J 3 N] [covN.ContMDiffCovariantDerivative 1]

/-- A local isometry intertwines maximal geodesics throughout the source time domain. -/
lemma map_maximalGeodesic (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hf : IsLocalIsometry I J 2 f)
    {v : TangentBundle I M} {t : ℝ} (ht : t ∈ cov.geodesicDomain v) :
    f (cov.maximalGeodesic v t) = covN.maximalGeodesic (tangentMap I J f v) t := by
  exact congrArg TotalSpace.proj
    (hf.map_maximalIntegralCurve_geodesicSpray covN.contMDiff_geodesicSpray_one hcov hcovN ht)

/-- The exponential map commutes with a local isometry on the whole source domain. -/
lemma map_exp (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hf : IsLocalIsometry I J 2 f)
    {v : TangentBundle I M} (hv : v ∈ cov.expDomain) :
    f (cov.exp v) = covN.exp (tangentMap I J f v) :=
  hf.map_maximalGeodesic hcov hcovN hv

end PseudoRiemannian.IsLocalIsometry
