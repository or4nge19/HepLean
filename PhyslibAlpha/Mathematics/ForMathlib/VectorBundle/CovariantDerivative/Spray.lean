/-
Copyright (c) 2025 Patrick Massot. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, Patrick Massot, Michael Rothgang, Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LiftSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Acceleration
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.MDifferentiable
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tangent

/-!
# The geodesic spray of a connection on the tangent bundle

The geodesic spray of a connection `∇` on `TM` is the vector field on `TM` whose value at `v` is
the horizontal lift of `v` at `v`.

## i. Overview

It is a second-order vector field: its tangent projection at
`v` is `v`. It is homogeneous: the tangent map of fibre scaling by `a` carries `a` times the spray
at `v` to the spray at `a v`, which is how affine changes of parameter act on geodesics. Along a
curve `γ`, within any parameter set `s`, the derivative of the velocity within `s` is the spray
plus the vertical lift of the acceleration within `s`. So the velocity within `s` has the spray
as derivative exactly where the acceleration within `s` vanishes; this is how the geodesics
`CovariantDerivative.IsGeodesicOn` are the curves of zero acceleration (O'Neill, Proposition
3.28). In the chart at `v` the spray is `(v, -∇_v s)`, for the section `s` through `v` constant
in the tangent frame at `π v`.

* `CovariantDerivative.geodesicSpray`: the geodesic spray.

**Implementation notes**

#36036's `geodVF` is `geodesicSpray`: both are the horizontal lift of `v` at `v`, read there
through the connection map and here in the chart at `v`.

The spray, its homogeneity and the derivative of the velocity within `s` hold over any
nontrivially normed field, for any connection on the tangent bundle of a `C¹` manifold with
corners, with no rank, completeness or regularity hypothesis: the acceleration within `s` and the
horizontal lift are read in the same trivialization, the tangent frame at `γ t`. This beats
#36036's `geodVF` (real, finite-dimensional, `C²` manifolds) and TauCeti's `geodesicSpray`
(Christoffel symbols of the Riemannian Levi-Civita connection in a basis) by being the spray of
every connection on the tangent bundle.

## ii. Key results

* `CovariantDerivative.mfderiv_proj_geodesicSpray`: the spray is a second-order vector field.
* `CovariantDerivative.geodesicSpray_smul`: the spray is homogeneous under fibre scaling.
* `CovariantDerivative.mfderivWithin_velocityWithin_eq_geodesicSpray_add_verticalAt`: the
  derivative of the velocity within a parameter set is the spray plus the vertical lift of the
  acceleration within the set.
* `CovariantDerivative.hasMFDerivWithinAt_velocityWithin_iff`: the velocity within `s` has the
  spray as derivative within `s` exactly where it is differentiable within `s` and the
  acceleration within `s` vanishes.
* `CovariantDerivative.contMDiff_geodesicSpray`: the spray of a `C^n` connection is `C^n`.
* `CovariantDerivative.geodesicSpray_zero`: the spray vanishes on the zero section.

## iii. Table of contents

- A. The geodesic spray of a connection on the tangent bundle

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 3.28.
-/

/-!
## A. The geodesic spray of a connection on the tangent bundle
-/

public section

open Bundle Filter Set NormedSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The *geodesic spray* of a connection on `TM`: the horizontal lift of `v` at `v`. -/
@[expose] noncomputable def geodesicSpray (v : TangentBundle I M) : TangentSpace I.tangent v :=
  cov.horizontalLift v v.2

/-- The spray at `v` is the horizontal lift of `v` at `v`. -/
lemma geodesicSpray_def (v : TangentBundle I M) :
    cov.geodesicSpray v = cov.horizontalLift v v.2 :=
  rfl

/-- The spray is a second-order vector field: its tangent projection is the vector at which it is
evaluated. -/
@[simp] lemma mfderiv_proj_geodesicSpray (v : TangentBundle I M) :
    mfderiv I.tangent I (π E (TangentSpace I : M → Type _)) v (cov.geodesicSpray v) = v.2 :=
  cov.mfderiv_proj_horizontalLift v v.2

/-- In the chart at `v`, the base component of the spray is `v`. -/
@[simp] lemma fst_geodesicSpray (v : TangentBundle I M) : (cov.geodesicSpray v).1 = v.2 :=
  rfl

/-- The spray vanishes on the zero section. -/
@[simp] lemma geodesicSpray_zero (p : M) : cov.geodesicSpray ⟨p, 0⟩ = 0 :=
  map_zero (cov.horizontalLift ⟨p, 0⟩)

/-- The spray in the chart at `v`: its fibre component is `-∇_v s`, where `s` is the section
through `v` constant in the tangent frame at `π v`. -/
lemma snd_geodesicSpray (v : TangentBundle I M) :
    (cov.geodesicSpray v).2 =
      -cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL 𝕜 y v.2) v.proj v.2 := by
  simp only [geodesicSpray, horizontalLift, TangentBundle.trivializationAt_self_snd,
    TangentBundle.continuousLinearMapAt_trivializationAt_self]
  rfl

/-- In the chart at `v`, the fibre component of the vertical lift of `a` at `v` is `a`. -/
lemma _root_.TangentBundle.snd_verticalAt (v : TangentBundle I M) (a : TangentSpace I v.proj) :
    (verticalAt (IB := I) v a).2 = a :=
  congrArg (fun L : E →L[𝕜] E ↦ L a)
    (TangentBundle.continuousLinearMapAt_trivializationAt_self v.proj)

/-- **Homogeneity of the spray**: scaling the fibres by `a` carries `a` times the spray at `v` to
the spray at `a v`. -/
lemma geodesicSpray_smul (a : 𝕜) (v : TangentBundle I M) :
    cov.geodesicSpray ⟨v.proj, a • v.2⟩ =
      a • mfderiv I.tangent I.tangent
        (fun w : TangentBundle I M ↦ (⟨w.proj, a • w.2⟩ : TangentBundle I M)) v
          (cov.geodesicSpray v) := by
  rw [(Bundle.hasMFDerivAt_smul_fibre (IB := I) a v).mfderiv]
  refine Prod.ext rfl ?_
  have hσ := Bundle.Trivialization.mdifferentiableAt_symmL_trivializationAt (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (𝕜 := 𝕜) v.proj v.2
  have hsec : (fun y ↦ (trivializationAt E (TangentSpace I : M → Type _) v.proj).symmL 𝕜 y
      (a • v.2)) = a • fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL 𝕜 y v.2 :=
    funext fun y ↦ map_smul _ _ _
  have h1 : (cov.geodesicSpray ⟨v.proj, a • v.2⟩).2 =
      -cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL 𝕜 y (a • v.2)) v.proj
        (a • v.2) :=
    cov.snd_geodesicSpray _
  have h2 : -cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL 𝕜 y (a • v.2))
      v.proj (a • v.2) = a • a • (cov.geodesicSpray v).2 := by
    rw [cov.snd_geodesicSpray, hsec, cov.isCovariantDerivativeOnUniv.smul_const a hσ,
      smul_apply, map_smul]
    exact ((congrArg (a • ·) (smul_neg a _)).trans (smul_neg a _)).symm
  exact h1.trans h2

/-- The acceleration within `s`, read in the tangent frame at `γ t`: the derivative within `s` of
the frame coordinates of the velocity within `s`, plus `∇` of the section through the velocity
constant in the frame. -/
lemma accelerationWithin_eq_symmL_add {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (hγ : ContinuousWithinAt γ s t) :
    cov.accelerationWithin γ s t =
      (trivializationAt E (TangentSpace I) (γ t)).symmL 𝕜 (γ t)
          (mvfderivWithin 𝓘(𝕜) (fun u ↦ (trivializationAt E (TangentSpace I) (γ t)
            (velocityWithin I γ s u)).2) s t ((fromTangentSpace t).symm 1)) +
        cov (fun y ↦ (trivializationAt E (TangentSpace I) (γ t)).symmL 𝕜 y
          (velocityWithin I γ s t).2) (γ t) (velocityWithin I γ s t).2 := by
  have hT : γ t ∈ (trivializationAt E (TangentSpace I : M → Type _) (γ t)).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hcoord : mvfderivWithin 𝓘(𝕜) (fun u ↦ Trivialization.continuousLinearMapAt 𝕜
      (trivializationAt E (TangentSpace I) (γ t)) (γ u) (velocityWithin I γ s u).2) s t =
      mvfderivWithin 𝓘(𝕜) (fun u ↦ (trivializationAt E (TangentSpace I) (γ t)
        (velocityWithin I γ s u)).2) s t := by
    refine Filter.EventuallyEq.mvfderivWithin_eq ?_
      ((trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt_apply_of_mem (R := 𝕜)
        hT _)
    filter_upwards [hγ.preimage_mem_nhdsWithin
      ((trivializationAt E (TangentSpace I) (γ t)).open_baseSet.mem_nhds hT)] with u hu
    exact (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt_apply_of_mem
      (R := 𝕜) hu _
  simp only [accelerationWithin, covDerivWithin, pullbackWithin, add_apply,
    ContinuousLinearMap.comp_apply, TangentBundle.continuousLinearMapAt_trivializationAt_self,
    hcoord]
  rfl

/-- **The derivative of the velocity within `s`** is the spray plus the vertical lift of the
acceleration within `s`, at a parameter where `s` has unique derivatives and the velocity within
`s` is differentiable within `s`. -/
lemma mfderivWithin_velocityWithin_eq_geodesicSpray_add_verticalAt {γ : 𝕜 → M} {s : Set 𝕜}
    {t : 𝕜} (hs : UniqueDiffWithinAt 𝕜 s t)
    (hγ : MDifferentiableWithinAt 𝓘(𝕜) I.tangent (velocityWithin I γ s) s t) :
    mfderivWithin 𝓘(𝕜) I.tangent (velocityWithin I γ s) s t ((fromTangentSpace t).symm 1) =
      cov.geodesicSpray (velocityWithin I γ s t) +
        verticalAt (IB := I) (velocityWithin I γ s t) (cov.accelerationWithin γ s t) := by
  have hγc : ContinuousWithinAt γ s t :=
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).continuousAt
      |>.comp_continuousWithinAt hγ.continuousWithinAt
  have hS : (cov.geodesicSpray (velocityWithin I γ s t)).2 =
      -cov (fun y ↦ (trivializationAt E (TangentSpace I) (γ t)).symmL 𝕜 y
        (velocityWithin I γ s t).2) (γ t) (velocityWithin I γ s t).2 :=
    cov.snd_geodesicSpray _
  have hV : (verticalAt (IB := I) (velocityWithin I γ s t) (cov.accelerationWithin γ s t)).2 =
      cov.accelerationWithin γ s t :=
    TangentBundle.snd_verticalAt _ _
  have hD : (trivializationAt E (TangentSpace I) (γ t)).symmL 𝕜 (γ t)
      (mvfderivWithin 𝓘(𝕜) (fun u ↦ (trivializationAt E (TangentSpace I) (γ t)
        (velocityWithin I γ s u)).2) s t ((fromTangentSpace t).symm 1)) =
      mvfderivWithin 𝓘(𝕜) (fun u ↦ (trivializationAt E (TangentSpace I) (γ t)
        (velocityWithin I γ s u)).2) s t ((fromTangentSpace t).symm 1) := by
    rw [TangentBundle.symmL_trivializationAt_self]
    rfl
  have hcancel (X A B : TangentSpace I (γ t)) (h : A = B + X) : -X + A = B := by
    rw [h]
    abel
  have key := (congrArg₂ (· + ·) hS hV).trans
    ((hcancel _ _ _ (cov.accelerationWithin_eq_symmL_add hγc)).trans hD)
  exact (Bundle.mfderivWithin_totalSpace hs.uniqueMDiffWithinAt hγ _).trans
    (Prod.ext (add_zero _).symm key.symm)

/-- The velocity within `s` has the spray as derivative within `s` at a parameter where `s` has
unique derivatives, exactly when it is differentiable within `s` there and the acceleration
within `s` vanishes. -/
lemma hasMFDerivWithinAt_velocityWithin_iff {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (hs : UniqueDiffWithinAt 𝕜 s t) :
    HasMFDerivWithinAt 𝓘(𝕜) I.tangent (velocityWithin I γ s) s t
        ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (cov.geodesicSpray (velocityWithin I γ s t))) ↔
      MDifferentiableWithinAt 𝓘(𝕜) I.tangent (velocityWithin I γ s) s t ∧
        cov.accelerationWithin γ s t = 0 := by
  constructor
  · intro h
    refine ⟨h.mdifferentiableWithinAt, ?_⟩
    have h1 := cov.mfderivWithin_velocityWithin_eq_geodesicSpray_add_verticalAt hs
      h.mdifferentiableWithinAt
    rw [h.mfderivWithin hs.uniqueMDiffWithinAt] at h1
    have h2 : cov.geodesicSpray (velocityWithin I γ s t) +
        verticalAt (IB := I) (velocityWithin I γ s t) (cov.accelerationWithin γ s t) =
          cov.geodesicSpray (velocityWithin I γ s t) :=
      h1.symm.trans (one_smul 𝕜 (cov.geodesicSpray (velocityWithin I γ s t)))
    exact (verticalAt_injective (IB := I) _).eq_iff' (map_zero _) |>.mp (add_eq_left.mp h2)
  · rintro ⟨hd, ha⟩
    refine hd.hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    have h := cov.mfderivWithin_velocityWithin_eq_geodesicSpray_add_verticalAt hs hd
    have hv : verticalAt (IB := I) (velocityWithin I γ s t) (cov.accelerationWithin γ s t) = 0 :=
      (congrArg (verticalAt (IB := I) (velocityWithin I γ s t)) ha).trans (map_zero _)
    rw [hv, add_zero] at h
    exact h.trans (one_smul 𝕜 _).symm

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- Near `t₀`, an integral curve of the spray is the velocity of its projection. -/
lemma velocity_proj_eventuallyEq {c : ℝ → TangentBundle I M} {t₀ : ℝ}
    (hc : IsMIntegralCurveAt c cov.geodesicSpray t₀) :
    velocity I (fun t ↦ (c t).proj) =ᶠ[𝓝 t₀] c := by
  filter_upwards [hc.mdifferentiableAt, hc.mfderiv] with t ht hct
  have h := mfderiv_comp (I := 𝓘(ℝ)) (I' := I.tangent) (I'' := I) t
    (Bundle.hasMFDerivAt_proj (IB := I) (c t)).mdifferentiableAt ht
  have h2 : mfderiv 𝓘(ℝ) I (fun u ↦ (c u).proj) t ((fromTangentSpace t).symm 1) = (c t).2 :=
    (congrArg (fun A ↦ A ((fromTangentSpace t).symm 1)) h).trans
      ((congrArg (mfderiv I.tangent I (π E (TangentSpace I : M → Type _)) (c t)) hct).trans
        (cov.mfderiv_proj_geodesicSpray (c t)))
  exact congrArg (TotalSpace.mk' E (c t).proj) h2

/-- The derivative of the velocity of a curve, where it is differentiable, is the spray plus the
vertical lift of the acceleration. -/
lemma mfderiv_velocity_eq_geodesicSpray_add_verticalAt (γ : ℝ → M) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t) :
    mfderiv 𝓘(ℝ) I.tangent (velocity I γ) t ((fromTangentSpace t).symm 1) =
      cov.geodesicSpray (velocity I γ t) + verticalAt (IB := I) (velocity I γ t)
        (cov.acceleration γ t) := by
  have h := cov.mfderivWithin_velocityWithin_eq_geodesicSpray_add_verticalAt (γ := γ) (s := univ)
    uniqueDiffWithinAt_univ (by rwa [velocityWithin_univ, mdifferentiableWithinAt_univ])
  rwa [velocityWithin_univ, mfderivWithin_univ, accelerationWithin_univ] at h

/-- The derivative of the velocity of a curve, where it is differentiable, is the spray exactly
when the acceleration vanishes. -/
lemma mfderiv_velocity_eq_geodesicSpray_iff (γ : ℝ → M) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t) :
    mfderiv 𝓘(ℝ) I.tangent (velocity I γ) t ((fromTangentSpace t).symm 1) =
        cov.geodesicSpray (velocity I γ t) ↔
      cov.acceleration γ t = 0 := by
  rw [cov.mfderiv_velocity_eq_geodesicSpray_add_verticalAt γ hγ, add_eq_left]
  exact (verticalAt_injective (IB := I) (velocity I γ t)).eq_iff' (map_zero _)

variable [FiniteDimensional ℝ E] [IsManifold I 2 M] [T2Space M]

/-- For a `C^n` connection on a `C^{n+2}` manifold, `n + 1 ≤ ∞`, the spray is `C^n`. -/
lemma contMDiff_geodesicSpray {n : ℕ∞ω} [IsManifold I (n + 2) M]
    [ContMDiffCovariantDerivative cov n] (hn : n + 1 ≤ ∞) :
    ContMDiff I.tangent I.tangent.tangent n (T% cov.geodesicSpray) := by
  have hle : n + 1 ≤ n + 2 := by gcongr; norm_num
  have : IsManifold I (n + 1) M := IsManifold.of_le hle
  have : IsManifold I ((n + 1) + 1) M := by
    simpa only [add_assoc, one_add_one_eq_two] using
      (inferInstance : IsManifold I (n + 2) M)
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact cov.contMDiff_horizontalLift hn contMDiff_id

/-- The spray of a `C¹` connection on a `C³` manifold is `C¹`. -/
lemma contMDiff_geodesicSpray_one [IsManifold I 3 M] [ContMDiffCovariantDerivative cov 1] :
    ContMDiff I.tangent I.tangent.tangent 1 (T% cov.geodesicSpray) := by
  have : IsManifold I (1 + 2) M := by norm_num; infer_instance
  exact cov.contMDiff_geodesicSpray (by norm_num)

end Real

end CovariantDerivative
