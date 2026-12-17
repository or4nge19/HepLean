/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.VectorSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Opens

/-!
# Levi-Civita connection and curvature on an open subset of a vector space

An open subset `U : Opens V` of a finite-dimensional vector space is a manifold through Mathlib's
`TopologicalSpace.Opens.instChartedSpace`; all of its charts restrict the identity, so the chart
frame of the tangent bundle of `U` reads a vector `v` at `x` as `tangentSpaceCastModel 𝓘(ℝ, V) x v`
(`Opens.continuousLinearMapAt_trivializationAt`). A metric on `U` is read in these charts through
a field of forms `g : V → (V →L[ℝ] V →L[ℝ] ℝ)`: the defining hypothesis is `⟪u, v⟫ = g x u v` at
every `x : U` on readouts, and `g` is arbitrary off `U`. Then `metricInChart 𝓘(ℝ, V) x₀ = g` on
`U` for every chart (`Opens.metricInChart_eq_of_inner_eq`). This covers metrics that degenerate or
are undefined outside an open set.

## i. Overview

The Levi-Civita connection, curvature tensor, Ricci and scalar curvature on `U` are computed by
the Christoffel symbols `christoffel g`: these are the chart theorems of `Coordinates.lean`
(O'Neill, Proposition 3.13 and Lemma 3.38, the latter with the sign `R = -R^{O'Neill}` of
`CovariantDerivative.curvature`) read in the inclusion chart. They are theorems about the existing
objects; no second connection is defined.

The two-dimensional form `-f(r) dt² + dr² / f(r)` on an open set where `f` is `C²` and
nonvanishing has Christoffel symbols `Γ^t_{tr} = f' / 2f`, `Γ^r_{tt} = f f' / 2`,
`Γ^r_{rr} = -f' / 2f`, and pointwise constant curvature `K = -f'' / 2`, so `Ric = -(f'' / 2) g`
and `scal = -f''`. In general relativity it is the `(t, r)` part of the static spherically,
planarly or hyperbolically symmetric spacetimes.

* `TopologicalSpace.Opens.metricOfContDiffOn U g symm nondegenerate hg`: the metric on `U`
  given by a field of forms that is `C^n`, symmetric and nondegenerate on `U`.

**Implementation notes**

The readout `tangentSpaceCastModel 𝓘(ℝ, V) x` is the chart frame of `U` at every point; the
hypothesis on `g` is stated with it so that the metrics built by `Opens.metricOfContDiffOn`
satisfy it by `rfl` (`inner_metricOfContDiffOn`). The chart theorems read vector fields through
the chart frame.

`Bundle` is not opened: its instances slow down elaboration here.

## ii. Key results

* `TopologicalSpace.Opens.extChartAt_eq_coe`, `extChartAt_symm_apply`, `mem_extChartAt_target`,
  `continuousLinearMapAt_trivializationAt`, `symmL_trivializationAt`, `mvfderiv_comp_val`: every
  chart of `U` is the inclusion (with `mfderiv_val` from `MFDeriv/Opens.lean`).
* `TopologicalSpace.Opens.contMDiffAt_bilinearForm_iff`: a field of bilinear forms on `U` is
  `C^n` exactly when its coordinate map is; `isContMDiffPseudoRiemannianBundle_iff_contDiffOn`
  is the metric version and `inner_metricOfContDiffOn` reads the constructed metric.
* `TopologicalSpace.Opens.metricInChart_eq_of_inner_eq`, `christoffel_metricInChart_eventuallyEq`:
  the metric of `U` in its charts.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.curvatureTensor_opens`: the curvature tensor on
  `U` in coordinates (O'Neill, Lemma 3.38); `ricci_eq_trace_opens` and
  `PseudoRiemannian.scalarCurvature_eq_trace_opens` are the contractions.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.hessian_coord_opens`:
  `Hess φ (u, w) = D²φ(u, w) - Dφ(Γ(u, w))`.
* The static form `-f(r) dt² + dr² / f(r)`: `PseudoRiemannian.contDiffOn_of_static`,
  `isInvertible_of_static`, `christoffel_of_static`, `fderiv_christoffel_of_static`,
  `curvature_christoffel_of_static`, `ne_zero_of_static_opens`, and on `U`
  `CovariantDerivative.IsPseudoLeviCivitaConnection.hasConstantCurvatureAt_of_static_opens`,
  `curvatureTensor_of_static_opens`, `ricci_of_static_opens`, `scalarCurvature_of_static_opens`:
  constant curvature `-f'' / 2`.

## iii. Table of contents

- A. The chart of an open subset
- B. Metrics read by a field of forms
- C. The Levi-Civita connection and its curvature on `U`
- D. The static form `-f(r) dt² + dr² / f(r)`
- E. The static metric `-f(r) dt² + dr² / f(r)` on an open subset of `ℝ × ℝ`

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 3.
-/

open NormedSpace PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative PseudoRiemannian
  TopologicalSpace
open scoped Manifold ContDiff Topology

/-!
## A. The chart of an open subset
-/

namespace TopologicalSpace.Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Opens V)

public section

omit [NormedSpace ℝ V] in
/-- Every chart of `U` is defined on all of `U`. -/
lemma mem_chartAt_source (x₀ x : U) : x ∈ (chartAt V x₀).source := by
  simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]

/-- Every chart of `U` is the inclusion. -/
lemma extChartAt_eq_coe (x₀ x : U) : extChartAt 𝓘(ℝ, V) x₀ x = x := by
  simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]

lemma mem_extChartAt_target (x₀ : U) {y : V} (hy : y ∈ U) :
    y ∈ (extChartAt 𝓘(ℝ, V) x₀).target := by
  have h := (extChartAt 𝓘(ℝ, V) x₀).map_source (x := ⟨y, hy⟩)
    (by rw [extChartAt_source]; exact U.mem_chartAt_source x₀ _)
  rwa [extChartAt_eq_coe] at h

lemma extChartAt_symm_apply (x₀ : U) {y : V} (hy : y ∈ U) :
    (extChartAt 𝓘(ℝ, V) x₀).symm y = ⟨y, hy⟩ := by
  have h := (extChartAt 𝓘(ℝ, V) x₀).left_inv (x := ⟨y, hy⟩)
    (by rw [extChartAt_source]; exact U.mem_chartAt_source x₀ _)
  rwa [extChartAt_eq_coe] at h

/-- The preferred trivialization of the tangent bundle of `U` reads vectors through the identity:
all charts of `U` restrict the identity of `V`. -/
lemma trivializationAt_snd (x₀ x : U) (v : TangentSpace 𝓘(ℝ, V) x) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ ⟨x, v⟩).2 =
      tangentSpaceCastModel 𝓘(ℝ, V) x v := by
  rw [TangentBundle.trivializationAt_apply]
  change tangentCoordChange 𝓘(ℝ, V) x x x v = v
  exact tangentCoordChange_self (mem_extChartAt_source x)

/-- The inverse of the preferred trivialization of the tangent bundle of `U` is the identity on
fibres. -/
lemma trivializationAt_symm (x₀ x : U) (v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).symm x v = v := by
  rw [← Bundle.Trivialization.symmL_apply (R := ℝ) _ (mem_chart_source V x),
    TangentBundle.symmL_trivializationAt_eq_core (b₀ := x₀) (b := x) (mem_chart_source V x)]
  exact (tangentBundleCore 𝓘(ℝ, V) U).coordChange_self _ _ (mem_chart_source V x) v

/-- The chart frame of `U` is the canonical identification: every chart restricts the
identity of `V`. -/
lemma continuousLinearMapAt_trivializationAt (x₀ x : U) (v : TangentSpace 𝓘(ℝ, V) x) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).continuousLinearMapAt ℝ x v =
      tangentSpaceCastModel 𝓘(ℝ, V) x v := by
  have hx : x ∈ (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).baseSet := by
    simpa using U.mem_chartAt_source x₀ x
  rw [← U.trivializationAt_snd x₀ x v]
  exact (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).continuousLinearMapAt_apply_of_mem ℝ hx v

/-- The inverse chart frame of `U` is the canonical identification. -/
lemma symmL_trivializationAt (x₀ x : U) (v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).symmL ℝ x v =
      (tangentSpaceCastModel 𝓘(ℝ, V) x).symm v := by
  have hx : x ∈ (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).baseSet := by
    simpa using U.mem_chartAt_source x₀ x
  rw [Bundle.Trivialization.symmL_apply _ hx, U.trivializationAt_symm x₀ x v]
  rfl

variable {U}

lemma mdifferentiableAt_comp_val_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : V → F} {x : U} :
    MDiffAt (φ ∘ (Subtype.val : U → V)) x ↔ DifferentiableAt ℝ φ x :=
  ((differentiableWithinAt_localInvariantProp).liftPropAt_iff_comp_subtype_val φ x).symm.trans
    mdifferentiableAt_iff_differentiableAt

/-- The manifold derivative of a function on `U` is the derivative of the function on `V` it
restricts; no differentiability is needed, both sides being `0` otherwise. -/
lemma mvfderiv_comp_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : V → F)
    (x : U) (v : TangentSpace 𝓘(ℝ, V) x) :
    mvfderiv 𝓘(ℝ, V) (φ ∘ (Subtype.val : U → V)) x v =
      fderiv ℝ φ x (tangentSpaceCastModel 𝓘(ℝ, V) x v) := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · rw [mvfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr hφ)
      ((contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero), mvfderiv_eq_fderiv]
    change fderiv ℝ φ x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → V) x v) = _
    rw [mfderiv_val]
    rfl
  · have h : ¬ MDiffAt (φ ∘ (Subtype.val : U → V)) x := mt mdifferentiableAt_comp_val_iff.mp hφ
    simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt h,
      fderiv_zero_of_not_differentiableAt hφ]

end

@[expose] public section

/-- The metric on `U` given by a field of forms `g : V → (V →L[ℝ] V →L[ℝ] ℝ)`, `C^n`,
symmetric and nondegenerate on `U` and arbitrary elsewhere; `g x` acts on the tangent space at
`x`. -/
noncomputable def metricOfContDiffOn {n : ℕ∞ω} (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    (symm : ∀ (x : U) (v w : V), g x v w = g x w v)
    (nondegenerate : ∀ (x : U) (v : V), (∀ w, g x v w = 0) → v = 0)
    (hg : ContDiffOn ℝ n g U) : PseudoRiemannianMetric 𝓘(ℝ, V) n U where
  pseudoInner x := g x
  symm x := symm x
  nondegenerate x := nondegenerate x
  contMDiff x := contMDiffAt_bilinearForm_iff.mpr (hg.contDiffAt (U.isOpen.mem_nhds x.2))

end

public section

/-- The constructed metric pairs tangent vectors by its data: it satisfies the defining hypothesis
of this file. -/
lemma inner_metricOfContDiffOn {n : ℕ∞ω} (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    (symm : ∀ (x : U) (v w : V), g x v w = g x w v)
    (nondegenerate : ∀ (x : U) (v : V), (∀ w, g x v w = 0) → v = 0)
    (hg : ContDiffOn ℝ n g U) :
    letI := (U.metricOfContDiffOn g symm nondegenerate hg).toPseudoInnerProductSpace
    ∀ (x : U) (u v : TangentSpace 𝓘(ℝ, V) x), pseudoInner ℝ u v =
      g x (tangentSpaceCastModel 𝓘(ℝ, V) x u) (tangentSpaceCastModel 𝓘(ℝ, V) x v) :=
  fun _ _ _ ↦ rfl

end

variable {U}

/-!
## B. Metrics read by a field of forms
-/

section Metric

variable [∀ x : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]
  {g : V → V →L[ℝ] V →L[ℝ] ℝ}
  (hg : ∀ (x : U) (u v : TangentSpace 𝓘(ℝ, V) x),
    pseudoInner ℝ u v = g x (tangentSpaceCastModel 𝓘(ℝ, V) x u) (tangentSpaceCastModel 𝓘(ℝ, V) x v))

include hg

public section

/-- Nondegeneracy in coordinates: `g x` is an isomorphism from `V` onto its dual. -/
lemma isInvertible_of_inner_eq [FiniteDimensional ℝ V] (x : U) : (g x).IsInvertible :=
  ⟨(sharpEquiv (TangentSpace 𝓘(ℝ, V) x)).symm, by
    ext u v
    exact hg x u v⟩

lemma symm_of_inner_eq (x : U) (u v : V) : g x u v = g x v u := by
  have h := hg x ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u)
    ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm v)
  have h' := hg x ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm v)
    ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h h'
  rw [← h, ← h', real_pseudoInner_comm]

lemma eventually_symm_of_inner_eq (x : U) :
    ∀ᶠ y in 𝓝 (x : V), ∀ u v, g y u v = g y v u := by
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy using symm_of_inner_eq hg ⟨y, hy⟩

/-- Metric regularity on `U` is coordinate regularity on `U`. -/
lemma isContMDiffPseudoRiemannianBundle_iff_contDiffOn {n : ℕ∞ω} :
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) n V (TangentSpace 𝓘(ℝ, V) : U → Type _) ↔
      ContDiffOn ℝ n g U := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g', hg', heq⟩ := h.exists_contMDiff
    have he : (fun y : U ↦ Bundle.TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
          (E := fun y : U ↦ TangentSpace 𝓘(ℝ, V) y →L[ℝ] TangentSpace 𝓘(ℝ, V) y →L[ℝ] ℝ) y
            (g' y)) =
        fun y : U ↦ Bundle.TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
          (E := fun y : U ↦ TangentSpace 𝓘(ℝ, V) y →L[ℝ] TangentSpace 𝓘(ℝ, V) y →L[ℝ] ℝ) y
            (g y) := by
      funext y
      congr 1
      ext u v
      exact (heq y u v).symm.trans (hg y u v)
    have h' := hg' ⟨x, hx⟩
    rw [he] at h'
    exact (contMDiffAt_bilinearForm_iff.mp h').contDiffWithinAt
  · exact ⟨fun x ↦ g x,
      fun x ↦ contMDiffAt_bilinearForm_iff.mpr (h.contDiffAt (U.isOpen.mem_nhds x.2)), hg⟩

/-- Raising an index on `U` is the inverse of the coordinate form. -/
lemma tangentSpaceCastModel_sharpL [FiniteDimensional ℝ V] (x : U)
    (η : TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, V) x (sharpL (TangentSpace 𝓘(ℝ, V) x) η) =
      (g x).inverse (η ∘L ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm :
        V →L[ℝ] TangentSpace 𝓘(ℝ, V) x)) := by
  symm
  rw [(isInvertible_of_inner_eq hg x).inverse_apply_eq]
  ext w
  rw [comp_apply, ContinuousLinearEquiv.coe_coe,
    ← pseudoInner_sharpL_left (E := TangentSpace 𝓘(ℝ, V) x), hg x,
    ContinuousLinearEquiv.apply_symm_apply]

omit hg in
/-- On an open subset the metric in any one chart reads the tangent metric everywhere. -/
lemma inner_metricInChart (x₀ x : U) (v w : TangentSpace 𝓘(ℝ, V) x) :
    pseudoInner ℝ v w = metricInChart 𝓘(ℝ, V) x₀ x (tangentSpaceCastModel 𝓘(ℝ, V) x v)
      (tangentSpaceCastModel 𝓘(ℝ, V) x w) := by
  rw [metricInChart_apply_of_mem_target (U.mem_extChartAt_target x₀ x.2),
    U.extChartAt_symm_apply x₀ x.2, U.symmL_trivializationAt, U.symmL_trivializationAt,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The metric of `U` in its charts: every chart of `U` restricts the identity of `V`, so on
`U` the metric components in the chart at any `x₀ : U` are the field of forms reading the metric. -/
lemma metricInChart_eq_of_inner_eq (x₀ : U) {y : V} (hy : y ∈ U) :
    metricInChart 𝓘(ℝ, V) x₀ y = g y := by
  ext v w
  have h := inner_metricInChart x₀ ⟨y, hy⟩ ((tangentSpaceCastModel 𝓘(ℝ, V) _).symm v)
    ((tangentSpaceCastModel 𝓘(ℝ, V) _).symm w)
  rw [hg, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Near every point of `U`, the metric components in the chart at any `x₀ : U` are `g`. -/
lemma metricInChart_eventuallyEq (x₀ x : U) :
    metricInChart 𝓘(ℝ, V) x₀ =ᶠ[𝓝 (x : V)] g := by
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy using metricInChart_eq_of_inner_eq hg x₀ hy

/-- Near every point of `U`, the Christoffel symbols of the metric in any chart of `U` are those
of `g`. -/
lemma christoffel_metricInChart_eventuallyEq (x₀ x : U) :
    christoffel (metricInChart 𝓘(ℝ, V) x₀) =ᶠ[𝓝 (x : V)] christoffel g := by
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  exact (metricInChart_eventuallyEq hg x₀ ⟨y, hy⟩).christoffel_eq

end

end Metric

end TopologicalSpace.Opens

/-!
## C. The Levi-Civita connection and its curvature on `U`
-/

section Opens

open TopologicalSpace.Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Opens V} [∀ x : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]
  {g : V → V →L[ℝ] V →L[ℝ] ℝ}
  (hg : ∀ (x : U) (u v : TangentSpace 𝓘(ℝ, V) x),
    pseudoInner ℝ u v = g x (tangentSpaceCastModel 𝓘(ℝ, V) x u) (tangentSpaceCastModel 𝓘(ℝ, V) x v))

include hg

namespace PseudoRiemannian

public section

/-- Scalar curvature on `U` in coordinates is the trace of `g⁻¹ Ric`. Neither torsion-freeness
nor metric compatibility is used. -/
lemma scalarCurvature_eq_trace_opens
    {cov : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : U → Type _)}
    [ContMDiffCovariantDerivative cov 1] (x : U) :
    cov.scalarCurvature x =
      LinearMap.trace ℝ V ((g x).inverse ∘L cov.ricci x).toLinearMap := by
  rw [scalarCurvature, ← LinearMap.trace_conj' _ (tangentSpaceCastModel 𝓘(ℝ, V) x).toLinearEquiv]
  congr 1
  ext w
  change tangentSpaceCastModel 𝓘(ℝ, V) x (sharpL (TangentSpace 𝓘(ℝ, V) x)
    (cov.ricci x ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm w))) = _
  rw [tangentSpaceCastModel_sharpL hg]
  rfl

end

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

variable [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) 1 V (TangentSpace 𝓘(ℝ, V) : U → Type _)]
  {cov : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : U → Type _)}

public section

/-- The Hessian of a function on `U` in coordinates,
`Hess φ (u, w) = D²φ(u, w) - Dφ(Γ(u, w))`. -/
lemma hessian_coord_opens (hcov : cov.IsPseudoLeviCivitaConnection) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : V → F} {x : U} (hφ : ContDiffAt ℝ 2 φ x)
    (u w : V) :
    cov.hessian (trivial 𝓘(ℝ, V) U F) (φ ∘ Subtype.val) x
        ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u) ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm w) =
      fderiv ℝ (fderiv ℝ φ) x u w - fderiv ℝ φ x (christoffel g x u w) := by
  set eT := trivializationAt V (TangentSpace 𝓘(ℝ, V)) x
  have hcw : (fun y : U ↦ (tangentSpaceCastModel 𝓘(ℝ, V) y).symm w) =
      fun y ↦ eT.symmL ℝ y w := funext fun y ↦ (U.symmL_trivializationAt x y w).symm
  have hcd : MDiffAt (T% (fun y : U ↦ (tangentSpaceCastModel 𝓘(ℝ, V) y).symm w)) x :=
    ((((eT.contMDiffOn_symmL_const (n := 1) w).congr fun y _ ↦ by
      rw [U.symmL_trivializationAt])).contMDiffAt (eT.open_baseSet.mem_nhds
        (by simp [eT]))).mdifferentiableAt one_ne_zero
  have hf : CMDiffAt 2 (φ ∘ (Subtype.val : U → V)) x :=
    contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr hφ)
  have h := cov.hessian_trivial_apply hf hcd ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u)
  have h1 : (fun y : U ↦ mvfderiv 𝓘(ℝ, V) (φ ∘ Subtype.val) y
      ((tangentSpaceCastModel 𝓘(ℝ, V) y).symm w)) = (fun z ↦ fderiv ℝ φ z w) ∘ Subtype.val := by
    funext y
    rw [mvfderiv_comp_val, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hdφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt one_ne_zero
  have hΓ : tangentSpaceCastModel 𝓘(ℝ, V) x
      (cov (fun y : U ↦ (tangentSpaceCastModel 𝓘(ℝ, V) y).symm w) x
        ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u)) = christoffel g x u w := by
    rw [← U.continuousLinearMapAt_trivializationAt x x, hcw,
      hcov.continuousLinearMapAt_apply_symmL (U.mem_chartAt_source x x),
      U.continuousLinearMapAt_trivializationAt, ContinuousLinearEquiv.apply_symm_apply,
      extChartAt_eq_coe, (christoffel_metricInChart_eventuallyEq hg x x).eq_of_nhds]
  rw [h, h1, mvfderiv_comp_val, mvfderiv_comp_val, hΓ,
    fderiv_clm_apply hdφ (differentiableAt_const w)]
  simp

section Riemann

variable [ContMDiffCovariantDerivative cov 1]

/-- The curvature tensor on `U` in coordinates,
`R(u, v)w = ∂_u Γ(v, w) - ∂_v Γ(u, w) + Γ(u, Γ(v, w)) - Γ(v, Γ(u, w))`, with the library's sign
convention `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`: the chart formula
`IsPseudoLeviCivitaConnection.continuousLinearMapAt_curvatureTensor` in the inclusion chart. -/
lemma curvatureTensor_opens (hcov : cov.IsPseudoLeviCivitaConnection) (x : U) (u v w : V) :
    tangentSpaceCastModel 𝓘(ℝ, V) x (cov.curvatureTensor x
      ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u) ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm v)
        ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm w)) =
      fderiv ℝ (christoffel g) x u v w - fderiv ℝ (christoffel g) x v u w +
        christoffel g x u (christoffel g x v w) -
        christoffel g x v (christoffel g x u w) := by
  have h := hcov.continuousLinearMapAt_curvatureTensor (U.mem_chartAt_source x x) u v w
  have hev := christoffel_metricInChart_eventuallyEq hg x x
  rw [U.symmL_trivializationAt, U.symmL_trivializationAt, U.symmL_trivializationAt,
    U.continuousLinearMapAt_trivializationAt, extChartAt_eq_coe, hev.fderiv_eq,
    hev.eq_of_nhds] at h
  exact h

/-- Ricci curvature on `U` in coordinates, the trace of `w ↦ R(w, u)v`:
`Ric(u, v) = ∂_k Γ^k_{uv} - ∂_u Γ^k_{kv} + Γ^k_{kl} Γ^l_{uv} - Γ^k_{ul} Γ^l_{kv}`. -/
lemma ricci_eq_trace_opens (hcov : cov.IsPseudoLeviCivitaConnection) (x : U) (u v : V) :
    cov.ricci x ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u)
        ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm v) =
      LinearMap.trace ℝ V (((fderiv ℝ (christoffel g) x).flip u).flip v).toLinearMap -
        LinearMap.trace ℝ V ((fderiv ℝ (christoffel g) x u).flip v).toLinearMap +
        LinearMap.trace ℝ V ((christoffel g x).flip (christoffel g x u v)).toLinearMap -
        LinearMap.trace ℝ V
          ((christoffel g x u).comp ((christoffel g x).flip v)).toLinearMap := by
  rw [ricci_apply,
    ← LinearMap.trace_conj' _ (tangentSpaceCastModel 𝓘(ℝ, V) x).toLinearEquiv,
    ← map_sub, ← map_add, ← map_sub]
  congr 1
  ext w
  change tangentSpaceCastModel 𝓘(ℝ, V) x (cov.curvatureTensor x
    ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm w) ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u)
      ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm v)) = _
  rw [hcov.curvatureTensor_opens hg]
  simp

end Riemann

end

end CovariantDerivative.IsPseudoLeviCivitaConnection

end Opens

/-!
## D. The static form `-f(r) dt² + dr² / f(r)`
-/

section StaticForm

variable {s : Set (ℝ × ℝ)} {f : ℝ → ℝ} {g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
  (hgs : ∀ p ∈ s, ∀ u v : ℝ × ℝ, g p u v = -(f p.2 * (u.1 * v.1)) + u.2 * v.2 / f p.2)

include hgs

namespace PseudoRiemannian

public section

/-- The static form `-f(r) dt² + dr² / f(r)` is `C²` where `f` is `C²` and nonvanishing. -/
lemma contDiffOn_of_static (hf : ∀ p ∈ s, ContDiffAt ℝ 2 f p.2) (h0 : ∀ p ∈ s, f p.2 ≠ 0) :
    ContDiffOn ℝ 2 g s := by
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v
  refine ContDiffOn.congr (fun p hp ↦ ?_) fun p hp ↦ hgs p hp u v
  have hfp := (hf p hp).comp p contDiffAt_snd
  exact ((hfp.mul contDiffAt_const).neg.add
    (contDiffAt_const.div hfp (h0 p hp))).contDiffWithinAt

/-- Where `f ≠ 0` the static form is nondegenerate, hence invertible. -/
lemma isInvertible_of_static {p : ℝ × ℝ} (hp : p ∈ s) (h0 : f p.2 ≠ 0) :
    (g p).IsInvertible := by
  refine isInvertible_of_nondegenerate fun v hv ↦ ?_
  have h1 := hv (1, 0)
  have h2 := hv (0, 1)
  rw [hgs p hp] at h1 h2
  simp only [mul_one, mul_zero, add_zero, neg_zero, zero_add, zero_div, neg_eq_zero] at h1 h2
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_left h0) ((div_eq_zero_iff.mp h2).resolve_right h0)

/-- The Christoffel symbols of `-f(r) dt² + dr² / f(r)` on an open set where `f` is `C²` and
nonvanishing: `Γ^t_{tr} = Γ^t_{rt} = f' / 2f`, `Γ^r_{tt} = f f' / 2`, `Γ^r_{rr} = -f' / 2f`. -/
lemma christoffel_of_static (hs : IsOpen s) (hf : ∀ p ∈ s, ContDiffAt ℝ 2 f p.2)
    (h0 : ∀ p ∈ s, f p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ s) (u v : ℝ × ℝ) :
    christoffel g p u v = (deriv f p.2 / (2 * f p.2) * (u.1 * v.2 + u.2 * v.1),
      f p.2 * deriv f p.2 / 2 * (u.1 * v.1) - deriv f p.2 / (2 * f p.2) * (u.2 * v.2)) := by
  have hd : DifferentiableAt ℝ g p :=
    ((contDiffOn_of_static hgs hf h0).differentiableOn (by norm_num)).differentiableAt
      (hs.mem_nhds hp)
  have h0' := h0 p hp
  have hfd : HasDerivAt f (deriv f p.2) p.2 :=
    ((hf p hp).differentiableAt (by norm_num)).hasDerivAt
  have hD (h u v : ℝ × ℝ) : fderiv ℝ g p h u v =
      h.2 * (-(deriv f p.2 * (u.1 * v.1)) - deriv f p.2 / f p.2 ^ 2 * (u.2 * v.2)) := by
    have he : (fun y ↦ g y u v) =ᶠ[𝓝 p]
        fun y ↦ -(f y.2 * (u.1 * v.1)) + u.2 * v.2 / f y.2 := by
      filter_upwards [hs.mem_nhds hp] with y hy using hgs y hy u v
    have hF := (((hfd.mul_const (u.1 * v.1)).neg.add
      ((hasDerivAt_const p.2 (u.2 * v.2)).div hfd h0')).comp_hasFDerivAt p
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
    rw [fderiv_apply₂ hd, he.fderiv_eq,
      HasFDerivAt.fderiv (f := fun y : ℝ × ℝ ↦ -(f y.2 * (u.1 * v.1)) + u.2 * v.2 / f y.2) hF]
    simp only [zero_mul, zero_sub, smul_apply, coe_snd', smul_eq_mul]
    field_simp
    ring
  have hinv := isInvertible_of_static hgs hp h0'
  refine hinv.injective (ext fun w ↦ ?_)
  rw [apply_christoffel hinv, hD, hD, hD, hgs p hp]
  field_simp
  ring

/-- The derivative of the Christoffel symbols of `-f(r) dt² + dr² / f(r)`. -/
lemma fderiv_christoffel_of_static (hs : IsOpen s) (hf : ∀ p ∈ s, ContDiffAt ℝ 2 f p.2)
    (h0 : ∀ p ∈ s, f p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ s) (h u v : ℝ × ℝ) :
    fderiv ℝ (christoffel g) p h u v =
      ((deriv (deriv f) p.2 * f p.2 - deriv f p.2 ^ 2) / (2 * f p.2 ^ 2) * h.2 *
          (u.1 * v.2 + u.2 * v.1),
        ((deriv f p.2 ^ 2 + f p.2 * deriv (deriv f) p.2) / 2 * (u.1 * v.1) -
          (deriv (deriv f) p.2 * f p.2 - deriv f p.2 ^ 2) / (2 * f p.2 ^ 2) * (u.2 * v.2)) *
          h.2) := by
  have hΓ : DifferentiableAt ℝ (christoffel g) p :=
    ((contDiffOn_christoffel (n := 1) hs
      (by rw [one_add_one_eq_two]; exact contDiffOn_of_static hgs hf h0)
      fun q hq ↦ isInvertible_of_static hgs hq (h0 q hq)).differentiableOn
        one_ne_zero).differentiableAt (hs.mem_nhds hp)
  have he : (fun y ↦ christoffel g y u v) =ᶠ[𝓝 p] fun y ↦
      (deriv f y.2 / (2 * f y.2) * (u.1 * v.2 + u.2 * v.1),
        f y.2 * deriv f y.2 / 2 * (u.1 * v.1) - deriv f y.2 / (2 * f y.2) * (u.2 * v.2)) := by
    filter_upwards [hs.mem_nhds hp] with y hy using christoffel_of_static hgs hs hf h0 hy u v
  have h0' := h0 p hp
  have hfd : HasDerivAt f (deriv f p.2) p.2 :=
    ((hf p hp).differentiableAt (by norm_num)).hasDerivAt
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) p.2) p.2 :=
    (((hf p hp).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hA := (hdd.div (hfd.const_mul 2) (mul_ne_zero two_ne_zero h0')).comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hB := ((hfd.mul hdd).div_const 2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hF := (hA.mul_const (u.1 * v.2 + u.2 * v.1)).prodMk
    ((hB.mul_const (u.1 * v.1)).sub (hA.mul_const (u.2 * v.2)))
  rw [fderiv_apply₂ hΓ, he.fderiv_eq, HasFDerivAt.fderiv (f := fun y : ℝ × ℝ ↦
    (deriv f y.2 / (2 * f y.2) * (u.1 * v.2 + u.2 * v.1),
      f y.2 * deriv f y.2 / 2 * (u.1 * v.1) - deriv f y.2 / (2 * f y.2) * (u.2 * v.2))) hF]
  simp only [ContinuousLinearMap.prod_apply, smul_apply, coe_snd', smul_eq_mul, sub_apply,
    Prod.mk.injEq]
  constructor <;> field_simp

/-- The coordinate curvature of `-f(r) dt² + dr² / f(r)` has the constant-curvature form, with
the point-dependent coefficient `K = -f'' / 2`. -/
lemma curvature_christoffel_of_static (hs : IsOpen s) (hf : ∀ p ∈ s, ContDiffAt ℝ 2 f p.2)
    (h0 : ∀ p ∈ s, f p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ s) (u v w : ℝ × ℝ) :
    fderiv ℝ (christoffel g) p u v w - fderiv ℝ (christoffel g) p v u w +
        christoffel g p u (christoffel g p v w) -
        christoffel g p v (christoffel g p u w) =
      (-(deriv (deriv f) p.2 / 2)) • (g p v w • u - g p u w • v) := by
  rw [fderiv_christoffel_of_static hgs hs hf h0 hp,
    fderiv_christoffel_of_static hgs hs hf h0 hp, christoffel_of_static hgs hs hf h0 hp,
    christoffel_of_static hgs hs hf h0 hp, christoffel_of_static hgs hs hf h0 hp,
    christoffel_of_static hgs hs hf h0 hp, hgs p hp, hgs p hp]
  have h0' := h0 p hp
  ext <;> simp <;> field_simp <;> ring

end

end PseudoRiemannian

end StaticForm

/-!
## E. The static metric `-f(r) dt² + dr² / f(r)` on an open subset of `ℝ × ℝ`
-/

section StaticOpens

open TopologicalSpace.Opens

variable {U : Opens (ℝ × ℝ)} [∀ p : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)]
  {g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {f : ℝ → ℝ}
  (hg : ∀ (p : U) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), pseudoInner ℝ u v =
    g p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v))
  (hgs : ∀ p ∈ U, ∀ u v : ℝ × ℝ, g p u v = -(f p.2 * (u.1 * v.1)) + u.2 * v.2 / f p.2)

include hg hgs

namespace PseudoRiemannian

public section

omit hgs in
/-- Nondegeneracy excludes a zero coefficient in the reciprocal diagonal form at a point. -/
lemma ne_zero_of_reciprocal (p : U) {a : ℝ}
    (ha : ∀ u v : ℝ × ℝ, g p u v = -(a * (u.1 * v.1)) + u.2 * v.2 / a) : a ≠ 0 := by
  intro h0
  have h : ((1, 0) : ℝ × ℝ) = 0 :=
    (Opens.isInvertible_of_inner_eq hg p).injective (ext fun w ↦ by simp [ha, h0])
  simp at h

/-- On `U`, the coefficient `f` of `-f(r) dt² + dr² / f(r)` vanishes nowhere: at a zero of `f`, the
form would vanish identically. -/
lemma ne_zero_of_static_opens (p : U) : f p.1.2 ≠ 0 :=
  ne_zero_of_reciprocal hg p (hgs p p.2)

end

end PseudoRiemannian

variable (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f p.2)

include hf

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

variable [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)]
  {cov : CovariantDerivative 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)}
  [ContMDiffCovariantDerivative cov 1]

public section

/-- The curvature formula of `-f(r) dt² + dr² / f(r)` on `U`, with `K = -f'' / 2`. -/
lemma curvatureTensor_of_static_opens (hcov : cov.IsPseudoLeviCivitaConnection) (p : U)
    (u v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    cov.curvatureTensor p u v w =
      (-(deriv (deriv f) p.1.2 / 2)) • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v) := by
  have h0 (q : ℝ × ℝ) (hq : q ∈ U) : f q.2 ≠ 0 := ne_zero_of_static_opens hg hgs ⟨q, hq⟩
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p).injective
  have h := hcov.curvatureTensor_opens hg p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u)
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p w)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h, curvature_christoffel_of_static hgs U.isOpen hf h0 p.2, map_smul, map_sub, map_smul,
    map_smul, hg, hg]

/-- The metric `-f(r) dt² + dr² / f(r)` on `U` has constant curvature `K = -f'' / 2` at each
point. -/
lemma hasConstantCurvatureAt_of_static_opens (hcov : cov.IsPseudoLeviCivitaConnection) (p : U) :
    cov.HasConstantCurvatureAt (-(deriv (deriv f) p.1.2 / 2)) p :=
  hasConstantCurvatureAt_of_curvatureTensor_eq (hcov.curvatureTensor_of_static_opens hg hgs hf p)

/-- The Ricci curvature of `-f(r) dt² + dr² / f(r)` on `U` is `-(f'' / 2) g`. -/
lemma ricci_of_static_opens (hcov : cov.IsPseudoLeviCivitaConnection) (p : U) :
    cov.ricci p = (-(deriv (deriv f) p.1.2 / 2)) • PseudoInnerProductSpace.pseudoInnerSL := by
  rw [ricci_eq_of_curvatureTensor_eq (hcov.curvatureTensor_of_static_opens hg hgs hf p)]
  norm_num [Module.finrank_prod]

/-- The scalar curvature of `-f(r) dt² + dr² / f(r)` on `U` is `-f''`. -/
lemma scalarCurvature_of_static_opens (hcov : cov.IsPseudoLeviCivitaConnection) (p : U) :
    cov.scalarCurvature p = -deriv (deriv f) p.1.2 := by
  rw [scalarCurvature_eq_of_curvatureTensor_eq (hcov.curvatureTensor_of_static_opens hg hgs hf p)]
  norm_num [Module.finrank_prod]

end

end CovariantDerivative.IsPseudoLeviCivitaConnection

end StaticOpens
