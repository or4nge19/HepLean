/-
Copyright (c) 2025 Patrick Massot. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, Patrick Massot, Michael Rothgang, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Pullback
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Opens

/-!
# Velocity of manifold curves

The velocity of a curve is a tangent vector at its current point.

## i. Overview

The velocity of a curve `γ : 𝕜 → M`, over any nontrivially normed field, is its tangent map
applied to the unit tangent vector of the parameter. It obeys the chain rule on both sides: a
change of parameter multiplies it by the scalar derivative, and a map `φ` carries the velocity of
`γ` to that of `φ ∘ γ`. Its regularity loses one derivative, also as a section of the pullback
tangent bundle. Along an integral curve of a vector field the velocity germ is the field.

The velocity within a parameter set `s` uses the derivative within `s`, so closed and half-open
intervals, and curves into manifolds with corners, have one-sided velocities at their ends. On a
neighbourhood of `t` it is the velocity. Along an integral curve on `s` it is the field, at every
point where `s` is a set of unique differentiability.

A piecewise `C^n` curve on `[a, b]` is continuous there and `C^n` on the closed pieces cut out by a
finite set of breaks.

* `velocity I γ t`: the tangent lift of `γ` at `t`, with the derivative as fibre component. Over
  `ℝ` it is the `velocity` of Mathlib PR #36036.
* `velocityWithin I γ s t` uses the derivative within the parameter set `s`. For a half-line
  this gives the one-sided velocity at an endpoint or on either side of a corner.
* `IsPiecewiseContMDiffOn I n γ a b`: `γ` is piecewise `C^n` on `[a, b]` (O'Neill's piecewise
  smooth curve segments, at regularity `n`).

## ii. Key results

* `velocity_model_space`: in a model vector space the velocity is the ordinary derivative.
* `velocity_comp`, `velocity_comp_left`: the chain rule for a change of parameter and for a map.
* `ContMDiffAt.velocity`, `ContMDiff.velocity`, `ContMDiffAt.velocity_pullback`,
  `ContMDiffWithinAt.velocityWithin`: the velocity of a `C^(m+1)` curve is `C^m`, also within a
  parameter set of unique differentiability.
* `TopologicalSpace.Opens.tangentSpaceCastModel_velocity`: in an open subset of a real normed
  space the velocity is the ordinary derivative, read in the chart frame.
* `IsMIntegralCurveAt.velocity_eventuallyEq`: the velocity germ of an integral curve is the field
  along the curve.
* `velocityWithin_univ`, `velocityWithin_of_mem_nhds`: the velocity within `univ`, or within a
  neighbourhood, is the velocity.
* `velocityWithin_comp_left`, `velocityWithin_comp`: the chain rule within a parameter set, for a
  map and for a change of parameter.
* `hasMFDerivWithinAt_of_not_accPt`, `velocityWithin_of_not_accPt`: at a parameter isolated in
  `s` every linear map is a derivative within `s`, and the velocity within `s` is zero.
* `IsMIntegralCurveOn.velocityWithin_eq`: the velocity within `s` of an integral curve on `s` is
  the field.
* `velocityWithin_congr_of_mem`, `velocityWithin_comp`: the velocity within `s` only sees the curve
  on `s`, and a change of parameter multiplies it by the derivative within `s`.
* `IsPiecewiseContMDiffOn.union`, `IsPiecewiseContMDiffOn.comp_mul_add`,
  `IsPiecewiseContMDiffOn.comp_neg`: piecewise `C^n` curves glue along a common end and are stable
  under affine changes of parameter.
* `IsPiecewiseContMDiffOn.exists_contMDiffOn_Icc`,
  `IsPiecewiseContMDiffOn.eventually_contMDiffOn_Icc_right`: a piecewise `C^n` curve is `C^n` near
  all but finitely many parameters, and near its ends.

## iii. Table of contents

- A. Velocity of manifold curves

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 1.17 (velocity) and the piecewise smooth curve segments of Chapter 5.
-/

/-!
## A. Velocity of manifold curves
-/

public section

open Bundle NormedSpace Filter
open scoped Manifold ContDiff Topology

section Velocity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent lift of a curve, with its manifold derivative as fibre component. -/
@[expose] noncomputable def velocity (I : ModelWithCorners 𝕜 E H)
    (γ : 𝕜 → M) (t : 𝕜) : TangentBundle I M :=
  ⟨γ t, mfderiv 𝓘(𝕜) I γ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)⟩

@[simp] lemma proj_velocity (γ : 𝕜 → M) (t : 𝕜) : (velocity I γ t).proj = γ t := rfl

/-- In a model vector space, velocity is the ordinary one-variable derivative. -/
lemma velocity_model_space (γ : 𝕜 → E) (t : 𝕜) :
    velocity 𝓘(𝕜, E) γ t = ⟨γ t, (fromTangentSpace (𝕜 := 𝕜) (γ t)).symm (deriv γ t)⟩ := by
  unfold velocity
  rw [mfderiv_eq_fderiv]
  rfl

/-- Parameter changes multiply velocity by their scalar derivative, including at zero speed. -/
lemma velocity_comp {γ : 𝕜 → M} {φ : 𝕜 → 𝕜} {t : 𝕜}
    (hγ : MDifferentiableAt 𝓘(𝕜) I γ (φ t)) (hφ : DifferentiableAt 𝕜 φ t) :
    (velocity I (γ ∘ φ) t).2 = deriv φ t • (velocity I γ (φ t)).2 := by
  have hs : mfderiv 𝓘(𝕜) 𝓘(𝕜) φ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) =
      deriv φ t • (fromTangentSpace (𝕜 := 𝕜) (φ t)).symm 1 := by
    rw [mfderiv_eq_fderiv]
    change fderiv 𝕜 φ t 1 = deriv φ t * 1
    rw [mul_one]
    rfl
  change mfderiv 𝓘(𝕜) I (γ ∘ φ) t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) =
    deriv φ t • mfderiv 𝓘(𝕜) I γ (φ t) ((fromTangentSpace (𝕜 := 𝕜) (φ t)).symm 1)
  rw [mfderiv_comp t hγ (mdifferentiableAt_iff_differentiableAt.mpr hφ),
    ContinuousLinearMap.comp_apply, hs, map_smul]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] in
/-- The chain rule for velocities: the velocity of `φ ∘ γ` is the image of that of `γ` under
`dφ`. -/
lemma velocity_comp_left {φ : M → M'} {γ : 𝕜 → M} {t : 𝕜}
    (hφ : MDifferentiableAt I I' φ (γ t)) (hγ : MDifferentiableAt 𝓘(𝕜) I γ t) :
    (velocity I' (φ ∘ γ) t).2 = mfderiv I I' φ (γ t) (velocity I γ t).2 := by
  change mfderiv 𝓘(𝕜) I' (φ ∘ γ) t _ = mfderiv I I' φ (γ t) (mfderiv 𝓘(𝕜) I γ t _)
  rw [mfderiv_comp t hφ hγ]
  rfl

/-- Every tangent vector at an interior point is the velocity of a curve as
regular as the atlas there. A straight line in the model suffices. -/
lemma ModelWithCorners.IsInteriorPoint.exists_curve_velocity
    {n : ℕ∞ω} [IsManifold I n M] {p : M}
    (hp : I.IsInteriorPoint p) (hn : 1 ≤ n) (v : TangentSpace I p) :
    ∃ c : 𝕜 → M, ContMDiffAt 𝓘(𝕜) I n c 0 ∧ velocity I c 0 = ⟨p, v⟩ := by
  have : IsManifold I 1 M := IsManifold.of_le hn
  let φ := extChartAt I p
  let e := trivializationAt E (TangentSpace I) p
  let u := e.continuousLinearMapAt 𝕜 p v
  let f (r : 𝕜) := φ p + r • u
  have hf : ContDiff 𝕜 n f := by unfold f; fun_prop
  have hf₀ : f 0 = φ p := by simp [f]
  let c := φ.symm ∘ f
  have ht : φ.target ∈ 𝓝 (f 0) := by
    rw [hf₀]
    exact mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hp)
  have hc : ContMDiffAt 𝓘(𝕜) I n c 0 :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := n) p).contMDiffAt ht).comp 0
      (contMDiffAt_iff_contDiffAt.mpr hf.contDiffAt)
  have hx : c 0 = p := by
    unfold c
    rw [Function.comp_apply, hf₀, φ.left_inv]
    exact mem_extChartAt_source p
  have heq : φ ∘ c =ᶠ[𝓝 0] f := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds ht] with r hr
    exact φ.right_inv hr
  have hd : deriv (φ ∘ c) 0 = u := by
    rw [heq.deriv_eq]
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : 𝕜)).smul_const u).const_add (φ p)).deriv
  have hm : c 0 ∈ (chartAt H p).source := hx.symm ▸ mem_chart_source H p
  have hv : e.continuousLinearMapAt 𝕜 (c 0) (velocity I c 0).2 = u := by
    unfold e
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hm]
    have h := velocity_comp_left (mdifferentiableAt_extChartAt (I := I) hm)
      (hc.mdifferentiableAt (zero_lt_one.trans_le hn).ne')
    rw [velocity_model_space] at h
    exact h.symm.trans hd
  have hk : (velocity I c 0).2 = e.symmL 𝕜 (c 0) u :=
    (Trivialization.symmL_continuousLinearMapAt e (by simpa [e] using hm) _).symm.trans
      (congrArg (e.symmL 𝕜 (c 0)) hv)
  have hv' : velocity I c 0 = ⟨c 0, e.symmL 𝕜 (c 0) u⟩ := TotalSpace.mk_inj.mpr hk
  refine ⟨c, hc, hv'.trans ?_⟩
  rw [hx, Trivialization.symmL_continuousLinearMapAt e (by simp [e])]

variable (I) in
/-- The tangent lift of a curve within a parameter set `s`, with the derivative within `s` as fibre
component. -/
@[expose] noncomputable def velocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentBundle I M :=
  ⟨γ t, mfderivWithin 𝓘(𝕜) I γ s t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)⟩

@[simp] lemma proj_velocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    (velocityWithin I γ s t).proj = γ t := rfl

/-- The velocity within `univ` is the velocity. -/
@[simp] lemma velocityWithin_univ (γ : 𝕜 → M) : velocityWithin I γ Set.univ = velocity I γ := by
  funext t
  simp only [velocityWithin, velocity, mfderivWithin_univ]

/-- Within a neighbourhood of `t`, the velocity within the set is the velocity. -/
lemma velocityWithin_of_mem_nhds {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} (hs : s ∈ 𝓝 t) :
    velocityWithin I γ s t = velocity I γ t := by
  simp only [velocityWithin, velocity, mfderivWithin_of_mem_nhds hs]

/-- At a point where `s` is a set of unique differentiability, the velocity within `s` of a curve
differentiable there is its velocity. -/
lemma MDifferentiableAt.velocityWithin_eq {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (hγ : MDifferentiableAt 𝓘(𝕜) I γ t) (hs : UniqueDiffWithinAt 𝕜 s t) :
    velocityWithin I γ s t = velocity I γ t := by
  simp only [velocityWithin, velocity,
    mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs) hγ]

/-- Shrinking the parameter set to a set of unique differentiability does not change the velocity
within it. -/
lemma velocityWithin_subset {γ : 𝕜 → M} {s s' : Set 𝕜} {t : 𝕜} (hss' : s ⊆ s')
    (hs : UniqueDiffWithinAt 𝕜 s t) (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ s' t) :
    velocityWithin I γ s t = velocityWithin I γ s' t := by
  simp only [velocityWithin,
    mfderivWithin_subset hss' (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs) hγ]

/-- At a parameter isolated in `s`, every linear map is a derivative within `s` of a curve. -/
lemma hasMFDerivWithinAt_of_not_accPt {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} (h : ¬AccPt t (𝓟 s))
    (f' : TangentSpace 𝓘(𝕜) t →L[𝕜] TangentSpace I (γ t)) : HasMFDerivWithinAt 𝓘(𝕜) I γ s t f' :=
  ⟨continuousWithinAt_of_not_accPt h, by
    simp only [mfld_simps]
    exact .of_not_accPt h⟩

/-- At a parameter isolated in `s`, a curve is differentiable within `s`. -/
lemma mdifferentiableWithinAt_of_not_accPt {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (h : ¬AccPt t (𝓟 s)) : MDifferentiableWithinAt 𝓘(𝕜) I γ s t :=
  (hasMFDerivWithinAt_of_not_accPt h 0).mdifferentiableWithinAt

/-- At a parameter isolated in `s`, the derivative within `s` of a curve is zero. -/
lemma mfderivWithin_zero_of_not_accPt {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} (h : ¬AccPt t (𝓟 s)) :
    mfderivWithin 𝓘(𝕜) I γ s t = 0 :=
  (hasMFDerivWithinAt_of_not_accPt h 0).mfderivWithin_eq_zero

/-- At a parameter isolated in `s`, the velocity within `s` is the zero vector. -/
lemma velocityWithin_of_not_accPt {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} (h : ¬AccPt t (𝓟 s)) :
    velocityWithin I γ s t = ⟨γ t, 0⟩ := by
  simp only [velocityWithin, mfderivWithin_zero_of_not_accPt h, zero_apply]

/-- A nonzero velocity within a set requires accumulating parameters. -/
lemma accPt_of_velocityWithin_ne_zero {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (h : (velocityWithin I γ s t).2 ≠ 0) : AccPt t (𝓟 s) := by
  by_contra hn
  rw [velocityWithin_of_not_accPt hn] at h
  exact h rfl

/-- A nonzero velocity within a closed interval forces the interval to be nondegenerate. -/
lemma lt_of_velocityWithin_Icc_eq [PartialOrder 𝕜] {γ : 𝕜 → M} {a b t : 𝕜}
    {v : TangentBundle I M} (h : velocityWithin I γ (Set.Icc a b) t = v) (hv : v.2 ≠ 0) :
    a < b := by
  subst v
  by_contra hn
  have hf : (Set.Icc a b).Finite := (Set.finite_singleton a).subset fun x hx ↦ by
    exact Set.mem_singleton_iff.mpr (le_antisymm
      (hx.2.trans ((hx.1.trans hx.2).eq_or_lt.resolve_right hn).ge) hx.1)
  exact (Set.Infinite.of_accPt (accPt_of_velocityWithin_ne_zero hv)) hf

/-- In a model vector space, the velocity within `s` is the derivative within `s`. -/
lemma velocityWithin_model_space (γ : 𝕜 → E) (s : Set 𝕜) (t : 𝕜) :
    velocityWithin 𝓘(𝕜, E) γ s t =
      ⟨γ t, (fromTangentSpace (𝕜 := 𝕜) (γ t)).symm (derivWithin γ s t)⟩ := by
  unfold velocityWithin
  rw [mfderivWithin_eq_fderivWithin]
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] in
/-- The chain rule within a parameter set of unique differentiability: the velocity within `s` of
`φ ∘ γ` is the image of that of `γ` under `dφ`. -/
lemma velocityWithin_comp_left {φ : M → M'} {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (hφ : MDifferentiableAt I I' φ (γ t)) (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ s t)
    (hs : UniqueDiffWithinAt 𝕜 s t) :
    (velocityWithin I' (φ ∘ γ) s t).2 = mfderiv I I' φ (γ t) (velocityWithin I γ s t).2 := by
  simp only [velocityWithin, mfderiv_comp_mfderivWithin t hφ hγ
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs), ContinuousLinearMap.comp_apply]

/-- The velocity within `s` depends only on the germ of the curve within `s` and its value at the
point. -/
lemma Filter.EventuallyEq.velocityWithin_eq {γ₁ γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (hL : γ₁ =ᶠ[𝓝[s] t] γ) (ht : γ₁ t = γ t) :
    velocityWithin I γ₁ s t = velocityWithin I γ s t := by
  refine TotalSpace.ext ht ?_
  simp only [velocityWithin]
  rw [hL.mfderivWithin_eq ht]
  rfl

lemma Filter.EventuallyEq.velocityWithin_eq_of_mem {γ₁ γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (hL : γ₁ =ᶠ[𝓝[s] t] γ) (ht : t ∈ s) : velocityWithin I γ₁ s t = velocityWithin I γ s t :=
  hL.velocityWithin_eq (mem_of_mem_nhdsWithin ht hL :)

/-- The velocity within `s` depends only on the curve on `s` and its value at the point. -/
lemma velocityWithin_congr {γ₁ γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} (hL : ∀ u ∈ s, γ₁ u = γ u)
    (ht : γ₁ t = γ t) : velocityWithin I γ₁ s t = velocityWithin I γ s t :=
  (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hL).velocityWithin_eq ht

/-- The velocity within `s` at a point of `s` depends only on the curve on `s`. -/
lemma velocityWithin_congr_of_mem {γ₁ γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (hL : ∀ u ∈ s, γ₁ u = γ u) (ht : t ∈ s) : velocityWithin I γ₁ s t = velocityWithin I γ s t :=
  velocityWithin_congr hL (hL t ht)

/-- Intersecting the parameter set with a neighbourhood of `t` does not change the velocity within
it. -/
lemma velocityWithin_inter {γ : 𝕜 → M} {s u : Set 𝕜} {t : 𝕜} (hu : u ∈ 𝓝 t) :
    velocityWithin I γ (s ∩ u) t = velocityWithin I γ s t := by
  simp only [velocityWithin, mfderivWithin_inter hu]

/-- Parameter sets that agree near `t` give the same velocity at `t`. -/
lemma velocityWithin_congr_set {γ : 𝕜 → M} {s u : Set 𝕜} {t : 𝕜} (h : s =ᶠ[𝓝 t] u) :
    velocityWithin I γ s t = velocityWithin I γ u t := by
  simp only [velocityWithin, mfderivWithin_congr_set h]

/-- A constant curve has zero velocity within every parameter set. -/
@[simp] lemma velocityWithin_const (x : M) (s : Set 𝕜) (t : 𝕜) :
    velocityWithin I (fun _ : 𝕜 ↦ x) s t = ⟨x, 0⟩ := by
  simp only [velocityWithin, mfderivWithin_const, zero_apply]

/-- At a parameter where the curve is not differentiable within `s`, its velocity within `s` is
zero. -/
lemma velocityWithin_of_not_mdifferentiableWithinAt {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (h : ¬MDifferentiableWithinAt 𝓘(𝕜) I γ s t) : velocityWithin I γ s t = ⟨γ t, 0⟩ := by
  simp only [velocityWithin, mfderivWithin_zero_of_not_mdifferentiableWithinAt h, zero_apply]

/-- Nonzero velocity within a set forces differentiability within it. -/
lemma mdifferentiableWithinAt_of_velocityWithin_eq {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    {v : TangentBundle I M} (h : velocityWithin I γ s t = v) (hv : v.2 ≠ 0) :
    MDifferentiableWithinAt 𝓘(𝕜) I γ s t := by
  subst v
  by_contra hn
  rw [velocityWithin_of_not_mdifferentiableWithinAt hn] at hv
  exact hv rfl

/-- **Reparametrization within parameter sets**: for `φ` mapping `s` into `u`, the velocity within
`s` of `γ ∘ φ` is the derivative within `s` of `φ` times the velocity within `u` of `γ`, at every
parameter where `s` is a set of unique differentiability. -/
lemma velocityWithin_comp {γ : 𝕜 → M} {φ : 𝕜 → 𝕜} {s u : Set 𝕜} {t : 𝕜}
    (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ u (φ t)) (hφ : DifferentiableWithinAt 𝕜 φ s t)
    (hsu : Set.MapsTo φ s u) (hs : UniqueDiffWithinAt 𝕜 s t) :
    (velocityWithin I (γ ∘ φ) s t).2 = derivWithin φ s t • (velocityWithin I γ u (φ t)).2 := by
  have hφ' : mfderivWithin 𝓘(𝕜) 𝓘(𝕜) φ s t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) =
      derivWithin φ s t • (fromTangentSpace (𝕜 := 𝕜) (φ t)).symm 1 := by
    rw [mfderivWithin_eq_fderivWithin]
    exact (mul_one (derivWithin φ s t)).symm
  simp only [velocityWithin, mfderivWithin_comp t hγ
    (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hφ) hsu.subset_preimage
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs), ContinuousLinearMap.comp_apply, hφ',
    map_smul]
  rfl

variable [IsManifold I 1 M]

/-- Velocity loses one derivative, locally and at every regularity degree. -/
lemma ContMDiffAt.velocity {γ : 𝕜 → M} {t : 𝕜} {m n : ℕ∞ω}
    (hγ : ContMDiffAt 𝓘(𝕜) I n γ t) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜) I.tangent m (_root_.velocity I γ) t := by
  have hunit : ContMDiffAt 𝓘(𝕜) (𝓘(𝕜).tangent) m
      (fun u ↦ (⟨u, (fromTangentSpace (𝕜 := 𝕜) u).symm 1⟩ : TangentBundle 𝓘(𝕜) 𝕜)) t := by
    rw [contMDiffAt_section_iff]
    simp only [trivializationAt_model_space_apply]
    change ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) m (fun _ : 𝕜 ↦ (1 : 𝕜)) t
    exact contMDiffAt_const
  exact (hγ.mfderiv_const hmn).clm_apply_of_inCoordinates hunit
    (hγ.of_le (le_self_add.trans hmn))

/-- The tangent lift of a `C^(n+1)` curve is `C^n`. -/
lemma ContMDiff.velocity {γ : 𝕜 → M} {m n : ℕ∞ω}
    (hγ : ContMDiff 𝓘(𝕜) I n γ) (hmn : m + 1 ≤ n) :
    ContMDiff 𝓘(𝕜) I.tangent m (_root_.velocity I γ) := fun t ↦ (hγ t).velocity hmn

/-- As a section of the pullback tangent bundle, the velocity has the regularity of the tangent
lift. -/
lemma ContMDiffAt.velocity_pullback {γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯} {t : 𝕜} {m n : ℕ∞ω}
    (hγ : ContMDiffAt 𝓘(𝕜) I n γ t) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, E)) m
      (fun u ↦ (⟨u, (_root_.velocity I γ u).2⟩ :
        TotalSpace E ((γ : 𝕜 → M) *ᵖ (TangentSpace I : M → Type _)))) t :=
  (contMDiffAt_section_pullback_iff (hγ.of_le (le_self_add.trans hmn))).mpr (hγ.velocity hmn)

/-- The velocity within `s` loses one derivative within `s`, at every regularity degree, on a
parameter set of unique differentiability: the tangent lift within `s` of a `C^(m+1)` curve is
`C^m` within `s`. -/
lemma ContMDiffWithinAt.velocityWithin {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {m n : ℕ∞ω}
    (hγ : ContMDiffWithinAt 𝓘(𝕜) I n γ s t) (hmn : m + 1 ≤ n) (ht : t ∈ s)
    (hs : UniqueDiffOn 𝕜 s) :
    ContMDiffWithinAt 𝓘(𝕜) I.tangent m (_root_.velocityWithin I γ s) s t := by
  have hunit : ContMDiffWithinAt 𝓘(𝕜) (𝓘(𝕜).tangent) m
      (fun u ↦ (⟨u, (fromTangentSpace (𝕜 := 𝕜) u).symm 1⟩ : TangentBundle 𝓘(𝕜) 𝕜)) s t := by
    rw [contMDiffWithinAt_section_iff]
    simp only [trivializationAt_model_space_apply]
    exact contMDiffWithinAt_const (c := (1 : 𝕜))
  exact (hγ.mfderivWithin_const hmn ht hs.uniqueMDiffOn).clm_apply_of_inCoordinates hunit
    (hγ.of_le (le_self_add.trans hmn))

end Velocity

namespace TopologicalSpace.Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Opens V}

/-- The velocity of a curve in an open subset of a vector space is its ordinary derivative, read
in the chart frame. -/
lemma tangentSpaceCastModel_velocity {τ : ℝ → U} {t : ℝ}
    (hτ : DifferentiableAt ℝ (fun s ↦ (τ s : V)) t) :
    tangentSpaceCastModel 𝓘(ℝ, V) (τ t) (velocity 𝓘(ℝ, V) τ t).2 =
      deriv (fun s ↦ (τ s : V)) t := by
  have hm : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, V) τ t :=
    (mdifferentiableAt_subtypeVal_comp_iff U τ t).mp
      (mdifferentiableAt_iff_differentiableAt.mpr hτ)
  have h := velocity_comp_left (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (φ := (Subtype.val : U → V))
    ((contMDiff_subtype_val (n := 1) (τ t)).mdifferentiableAt one_ne_zero) hm
  rw [U.mfderiv_val, velocity_model_space] at h
  exact h.symm

end TopologicalSpace.Opens

section IntegralCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {v : ∀ x : M, TangentSpace I x} {t₀ : ℝ}

/-- A local integral curve is differentiable throughout a neighbourhood of its parameter. -/
lemma IsMIntegralCurveAt.mdifferentiableAt (h : IsMIntegralCurveAt γ v t₀) :
    ∀ᶠ t in 𝓝 t₀, MDifferentiableAt 𝓘(ℝ) I γ t := by
  filter_upwards [h] with t ht
  exact ht.mdifferentiableAt

/-- The derivative of an integral curve evaluates to its defining vector field. -/
protected lemma IsMIntegralCurveAt.mfderiv (h : IsMIntegralCurveAt γ v t₀) :
    ∀ᶠ t in 𝓝 t₀, mfderiv 𝓘(ℝ) I γ t (1 : ℝ) = v (γ t) := by
  filter_upwards [h] with t ht
  have hd := congrArg (fun A : ℝ →L[ℝ] TangentSpace I (γ t) ↦ A 1) ht.mfderiv
  exact hd.trans (by simp)

/-- The velocity germ of an integral curve is the field evaluated along that curve. -/
protected lemma IsMIntegralCurveAt.velocity_eventuallyEq (h : IsMIntegralCurveAt γ v t₀) :
    velocity I γ =ᶠ[𝓝 t₀] (T% v) ∘ γ := by
  filter_upwards [h.mfderiv] with t ht
  change TotalSpace.mk' E (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) =
    TotalSpace.mk' E (γ t) (v (γ t))
  exact congrArg (TotalSpace.mk' E (γ t)) ht

/-- The integral-curve condition retains its neighbourhood quantifier. -/
lemma IsMIntegralCurveAt.eventually_isMIntegralCurveAt (h : IsMIntegralCurveAt γ v t₀) :
    ∀ᶠ t in 𝓝 t₀, IsMIntegralCurveAt γ v t := eventually_eventually_nhds.2 h

/-- Over `ℝ` the velocity is `⟨γ t, dγ_t 1⟩`, the definition of `velocity` in Mathlib PR #36036. -/
lemma velocity_eq_mk_mfderiv_one (γ : ℝ → M) (t : ℝ) :
    velocity I γ t = ⟨γ t, mfderiv 𝓘(ℝ) I γ t (1 : ℝ)⟩ :=
  rfl

/-- The velocity within `s` of an integral curve on `s` is the field, at every point where `s` is a
set of unique differentiability. -/
lemma IsMIntegralCurveOn.velocityWithin_eq {s : Set ℝ} (h : IsMIntegralCurveOn γ v s)
    {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t) :
    velocityWithin I γ s t = ⟨γ t, v (γ t)⟩ := by
  have hd := (h t ht).mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs)
  simp only [velocityWithin, hd]
  exact congrArg (TotalSpace.mk' E (γ t)) (one_smul ℝ (v (γ t)))

end IntegralCurve

section Piecewise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- `γ` is *piecewise `C^n`* on `[a, b]`: continuous there, and `C^n` on every closed subinterval
whose interior avoids a finite set of breaks (O'Neill's piecewise smooth curve segments, at
regularity `n`). -/
@[expose] def IsPiecewiseContMDiffOn (n : ℕ∞ω) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ContinuousOn γ (Set.Icc a b) ∧ ∃ S : Finset ℝ, ∀ c d, a ≤ c → d ≤ b →
    (∀ t ∈ S, t ∉ Set.Ioo c d) → ContMDiffOn 𝓘(ℝ) I n γ (Set.Icc c d)

/-- A curve `C^n` on `[a, b]` is piecewise `C^n` there, with no breaks. -/
lemma ContMDiffOn.isPiecewiseContMDiffOn {n : ℕ∞ω} {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I n γ (Set.Icc a b)) : IsPiecewiseContMDiffOn I n γ a b :=
  ⟨hγ.continuousOn, ∅, fun _ _ hc hd _ ↦ hγ.mono (Set.Icc_subset_Icc hc hd)⟩

/-- A piecewise `C^n` curve is piecewise `C^m` for `m ≤ n`. -/
lemma IsPiecewiseContMDiffOn.of_le {m n : ℕ∞ω} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I n γ a b) (hmn : m ≤ n) : IsPiecewiseContMDiffOn I m γ a b :=
  ⟨hγ.1, hγ.2.imp fun _ hS c d hc hd hcd ↦ (hS c d hc hd hcd).of_le hmn⟩

/-- A piecewise `C^n` curve on `[a, b]` is piecewise `C^n` on every subinterval. -/
lemma IsPiecewiseContMDiffOn.mono {n : ℕ∞ω} {γ : ℝ → M} {a b a' b' : ℝ}
    (hγ : IsPiecewiseContMDiffOn I n γ a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsPiecewiseContMDiffOn I n γ a' b' :=
  ⟨hγ.1.mono (Set.Icc_subset_Icc ha hb), hγ.2.imp fun _ hS c d hc hd hcd ↦
    hS c d (ha.trans hc) (hd.trans hb) hcd⟩

namespace IsPiecewiseContMDiffOn

open Set

variable {γ γ' : ℝ → M} {a b c : ℝ} {n : ℕ∞ω}

lemma _root_.isPiecewiseContMDiffOn_iff : IsPiecewiseContMDiffOn I n γ a b ↔
    ContinuousOn γ (Icc a b) ∧ ∃ S : Finset ℝ, ∀ c d, a ≤ c → d ≤ b →
      (∀ t ∈ S, t ∉ Ioo c d) → ContMDiffOn 𝓘(ℝ) I n γ (Icc c d) :=
  Iff.rfl

/-- A piecewise `C^n` curve is continuous. -/
lemma continuousOn (h : IsPiecewiseContMDiffOn I n γ a b) : ContinuousOn γ (Icc a b) :=
  h.1

/-- A constant curve is piecewise `C^n`. -/
lemma _root_.isPiecewiseContMDiffOn_const (x : M) :
    IsPiecewiseContMDiffOn I n (fun _ ↦ x) a b :=
  contMDiffOn_const.isPiecewiseContMDiffOn

/-- A `C^n` map carries piecewise `C^n` curves to piecewise `C^n` curves. -/
lemma _root_.ContMDiff.comp_isPiecewiseContMDiffOn {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {f : M → M'} (hf : ContMDiff I I' n f)
    (hγ : IsPiecewiseContMDiffOn I n γ a b) : IsPiecewiseContMDiffOn I' n (f ∘ γ) a b :=
  ⟨hf.continuous.comp_continuousOn hγ.1,
    hγ.2.imp fun _ hS c d hc hd hcd ↦ hf.comp_contMDiffOn (hS c d hc hd hcd)⟩

/-- On an empty interval every curve is piecewise `C^n`. -/
lemma of_lt (h : b < a) : IsPiecewiseContMDiffOn I n γ a b :=
  ⟨by rw [Icc_eq_empty_of_lt h]; exact continuousOn_empty γ, ∅, fun c d hc hd _ ↦ by
    rw [Icc_eq_empty_of_lt (by linarith)]; exact contMDiffOn_empty⟩

lemma congr (h : IsPiecewiseContMDiffOn I n γ a b) (hγ : EqOn γ γ' (Icc a b)) :
    IsPiecewiseContMDiffOn I n γ' a b :=
  ⟨h.1.congr hγ.symm, h.2.imp fun _ hS c d hc hd hcd ↦
    (hS c d hc hd hcd).congr fun _ ht ↦ (hγ (Icc_subset_Icc hc hd ht)).symm⟩

/-- Gluing on `[a, b] ∪ [b, c]`, with one more break at `b`. -/
lemma union (hab : IsPiecewiseContMDiffOn I n γ a b) (hbc : IsPiecewiseContMDiffOn I n γ b c) :
    IsPiecewiseContMDiffOn I n γ a c := by
  rcases lt_or_ge b a with hba | h₁
  · exact hbc.mono hba.le le_rfl
  rcases lt_or_ge c b with hcb | h₂
  · exact hab.mono le_rfl hcb.le
  obtain ⟨hc₁, S₁, hS₁⟩ := hab
  obtain ⟨hc₂, S₂, hS₂⟩ := hbc
  refine ⟨?_, insert b (S₁ ∪ S₂), fun c' d' hc' hd' hS ↦ ?_⟩
  · rw [← Icc_union_Icc_eq_Icc h₁ h₂]
    exact hc₁.union_of_isClosed hc₂ isClosed_Icc isClosed_Icc
  · rcases not_and_or.1 (hS b (Finset.mem_insert_self _ _)) with hb | hb
    · exact hS₂ c' d' (not_lt.1 hb) hd' fun t ht ↦
        hS t (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))
    · exact hS₁ c' d' hc' (not_lt.1 hb) fun t ht ↦
        hS t (Finset.mem_insert_of_mem (Finset.mem_union_left _ ht))

/-- Away from finitely many breaks, a piecewise `C^n` curve is `C^n` on a closed neighbourhood of
every interior parameter. -/
lemma exists_contMDiffOn_Icc (h : IsPiecewiseContMDiffOn I n γ a b) :
    ∃ S : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ S →
      ∃ c d, a ≤ c ∧ c < t ∧ t < d ∧ d ≤ b ∧ ContMDiffOn 𝓘(ℝ) I n γ (Icc c d) := by
  obtain ⟨-, S, hS⟩ := h
  refine ⟨S, fun t ht htS ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_Ioo.inter S.finite_toSet.isClosed.isOpen_compl) t ⟨ht, htS⟩
  rw [Real.ball_eq_Ioo] at hball
  have hsub : Icc (t - ε / 2) (t + ε / 2) ⊆ Ioo a b ∩ (↑S : Set ℝ)ᶜ :=
    fun x hx ↦ hball ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨t - ε / 2, t + ε / 2, (hsub ⟨le_rfl, by linarith⟩).1.1.le, by linarith, by linarith,
    (hsub ⟨by linarith, le_rfl⟩).1.2.le, hS _ _ (hsub ⟨le_rfl, by linarith⟩).1.1.le
    (hsub ⟨by linarith, le_rfl⟩).1.2.le fun u hu hu' ↦ (hsub (Ioo_subset_Icc_self hu')).2 hu⟩

/-- Near its right end, a piecewise `C^n` curve on a nondegenerate interval is `C^n`. -/
lemma eventually_contMDiffOn_Icc_right (h : IsPiecewiseContMDiffOn I n γ a b) (hab : a < b) :
    ∀ᶠ c in 𝓝[<] b, a ≤ c ∧ ContMDiffOn 𝓘(ℝ) I n γ (Icc c b) := by
  obtain ⟨-, S, hS⟩ := h
  have hS' : ∀ᶠ c in 𝓝[<] b, ∀ u ∈ S, u ∉ Ioo c b := by
    refine (eventually_all_finset S).2 fun u _ ↦ ?_
    rcases lt_or_ge u b with hu | hu
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)] with c hc huc
      exact (lt_irrefl _ (huc.1.trans hc))
    · exact Eventually.of_forall fun c huc ↦ (not_lt.2 hu) huc.2
  filter_upwards [hS', mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab)] with c hc hac
  exact ⟨hac.le, hS c b hac.le le_rfl hc⟩

/-- Near its left end, a piecewise `C^n` curve on a nondegenerate interval is `C^n`. -/
lemma eventually_contMDiffOn_Icc_left (h : IsPiecewiseContMDiffOn I n γ a b) (hab : a < b) :
    ∀ᶠ d in 𝓝[>] a, d ≤ b ∧ ContMDiffOn 𝓘(ℝ) I n γ (Icc a d) := by
  obtain ⟨-, S, hS⟩ := h
  have hS' : ∀ᶠ d in 𝓝[>] a, ∀ u ∈ S, u ∉ Ioo a d := by
    refine (eventually_all_finset S).2 fun u _ ↦ ?_
    rcases lt_or_ge a u with hu | hu
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with d hd hud
      exact (lt_irrefl _ (hd.trans hud.2))
    · exact Eventually.of_forall fun d hud ↦ (not_lt.2 hu) hud.1
  filter_upwards [hS', mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab)] with d hd hdb
  exact ⟨hdb.le, hS a d le_rfl hdb.le hd⟩

/-- An increasing affine change of parameter keeps a curve piecewise `C^n`. -/
lemma comp_mul_add {a' b' : ℝ} (h : IsPiecewiseContMDiffOn I n γ (a * a' + b) (a * b' + b))
    (ha : 0 < a) : IsPiecewiseContMDiffOn I n (fun t ↦ γ (a * t + b)) a' b' := by
  obtain ⟨hcont, S, hS⟩ := h
  have hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun t : ℝ ↦ a * t + b :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  refine ⟨hcont.comp (by fun_prop) fun x hx ↦ ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
    S.image fun u ↦ (u - b) / a, fun c d hc hd hcd ↦ ?_⟩
  refine (hS (a * c + b) (a * d + b) (by nlinarith) (by nlinarith) fun u hu hu' ↦ ?_).comp
    hφ.contMDiffOn fun x hx ↦ ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  refine hcd _ (Finset.mem_image_of_mem _ hu) ⟨?_, ?_⟩
  · rw [lt_div_iff₀ ha]
    linarith [hu'.1]
  · rw [div_lt_iff₀ ha]
    linarith [hu'.2]

/-- Reversing the parameter keeps a curve piecewise `C^n`. -/
lemma comp_neg (h : IsPiecewiseContMDiffOn I n γ (-b) (-a)) :
    IsPiecewiseContMDiffOn I n (fun t ↦ γ (-t)) a b := by
  obtain ⟨hcont, S, hS⟩ := h
  have hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun t : ℝ ↦ -t := contDiff_neg.contMDiff
  refine ⟨hcont.comp (by fun_prop) fun x hx ↦ ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩,
    S.image Neg.neg, fun c d hc hd hcd ↦ ?_⟩
  refine (hS (-d) (-c) (neg_le_neg hd) (neg_le_neg hc) fun u hu hu' ↦ ?_).comp
    hφ.contMDiffOn fun x hx ↦ ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  exact hcd _ (Finset.mem_image_of_mem _ hu) ⟨lt_neg_of_lt_neg hu'.2, neg_lt_of_neg_lt hu'.1⟩

end IsPiecewiseContMDiffOn

end Piecewise
