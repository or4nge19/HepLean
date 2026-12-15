/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Normal
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.ExponentialLocal
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Metrizable
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Convex open sets of a connection

An open set `U` is *convex* for a connection `∇` on the tangent bundle
(`CovariantDerivative.IsConvexOpen`, O'Neill, Definition 5.5) when it is a normal neighbourhood of
each of its points: any two points of `U` are joined by a unique geodesic segment in `U`.

## i. Overview

The
notion is affine: no metric, no signature, no torsion condition.

Every interior point has arbitrarily small convex neighbourhoods
(`CovariantDerivative.exists_isConvexOpen_subset`, O'Neill, Proposition 5.7, after Whitehead), for
a `C¹` connection on a `C³` manifold with corners: a small ball of a chart, for a Euclidean
structure on the model space, is convex, because along a geodesic the squared Euclidean radius
`‖z - z₀‖²` has second derivative `2 ‖z'‖² - 2 ⟪z - z₀, Γ(z)(z', z')⟫ ≥ 0` near the centre
(`convexOn_norm_sq_sub_of_spray`), and the displacement vectors come from the two-point
exponential map near the zero section (`CovariantDerivative.exists_partialDiffeomorph_proj_exp`).
On a convex set the displacement vector `Δ (p, q) = exp_p⁻¹ q`
(`CovariantDerivative.displacement`) is `C^n` for a `C^n` connection, its image is open, and
`E = (π, exp)` is a `C^n` diffeomorphism of that image onto `U × U` inverted by `Δ` (O'Neill,
Lemma 5.9).

* `CovariantDerivative.IsConvexOpen cov U`: `U` is a convex open set (O'Neill, Definition 5.5).
* `CovariantDerivative.displacement cov U`: the displacement vector `(p, q) ↦ exp_p⁻¹ q` of `U`,
  read in the normal domain that `U` determines at `p`.

**Implementation notes**

The definitions are affine and hold on manifolds with corners for `C¹` connections; beats O'Neill
(Levi-Civita connections of smooth metrics, no boundary) there. A convex open set lies in the
interior of `M` (`CovariantDerivative.IsConvexOpen.isInteriorPoint`), which is why Lemma 5.9 needs
no boundarylessness.

## ii. Key results

* `CovariantDerivative.exists_isConvexOpen_subset`: convex neighbourhoods (O'Neill, Proposition
  5.7).
* `CovariantDerivative.IsConvexOpen.contMDiffOn_displacement`,
  `CovariantDerivative.IsConvexOpen.isOpen_image_displacement`,
  `CovariantDerivative.IsConvexOpen.exists_partialDiffeomorph_displacement`: O'Neill, Lemma 5.9.
* `CovariantDerivative.IsConvexOpen.velocityWithin_eq_displacement`: the displacement vector is
  the initial velocity of every geodesic segment in `U`.
* `CovariantDerivative.eventually_forall_maximalGeodesic_mem`: geodesic segments near an interior
  one stay in every open set containing it.
* `CovariantDerivative.isSigmaCompact_connectedComponent` and
  `CovariantDerivative.paracompactSpace` give σ-compactness of each component and
  paracompactness of the entire manifold in the boundaryless case.

## iii. Table of contents

- A. The squared radius along a spray
- B. Convex open sets

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 5 (Definition 5.5, Lemma 5.6, Proposition 5.7 and Lemma 5.9).
-/

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology

/-!
## A. The squared radius along a spray
-/

section Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public section

/-- **The squared radius is convex along a quadratic spray near its centre**: let `T : E →L F` be
a linear map into an inner product space with `‖x‖ ≤ c_S ‖T x‖` and `‖T x‖ ≤ c_T ‖x‖`, and let
`z, w` solve `z' = w`, `w' = -Γ(z)(w, w)` on `[a, b]` with `‖Γ(z)(u, u)‖ ≤ C ‖u‖²` and
`‖T (z - z₀)‖ c_T C c_S² ≤ 1` there. Then `t ↦ ‖T (z t - z₀)‖²` is convex on `[a, b]`: its second
derivative is `2 ‖T w‖² - 2 ⟪T (z - z₀), T Γ(z)(w, w)⟫ ≥ 0`. -/
lemma convexOn_norm_sq_sub_of_spray {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →L[ℝ] F) {cS cT C : ℝ} (hcT : 0 ≤ cT) (hC : 0 ≤ C) (hS : ∀ x, ‖x‖ ≤ cS * ‖T x‖)
    (hT : ∀ x, ‖T x‖ ≤ cT * ‖x‖) {Γ : E → E →L[ℝ] E →L[ℝ] E} {z w : ℝ → E} {z₀ : E} {a b : ℝ}
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (w t) t)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (-Γ (z t) (w t) (w t)) t)
    (hΓ : ∀ t ∈ Icc a b, ∀ u, ‖Γ (z t) u u‖ ≤ C * ‖u‖ ^ 2)
    (hsmall : ∀ t ∈ Icc a b, ‖T (z t - z₀)‖ * (cT * C * cS ^ 2) ≤ 1) :
    ConvexOn ℝ (Icc a b) (fun t ↦ ‖T (z t - z₀)‖ ^ 2) := by
  have hY (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun t ↦ T (z t - z₀)) (T (w t)) t :=
    T.hasFDerivAt.comp_hasDerivAt t ((hz t ht).sub_const z₀)
  have hY' (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun t ↦ T (w t)) (T (-Γ (z t) (w t) (w t))) t :=
    T.hasFDerivAt.comp_hasDerivAt t (hw t ht)
  have hint : interior (Icc a b) ⊆ Icc a b := interior_subset
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
    (fun t ht ↦ (((hY t ht).norm_sq).continuousAt).continuousWithinAt)
    (f' := fun t ↦ 2 * inner ℝ (T (z t - z₀)) (T (w t)))
    (f'' := fun t ↦ 2 * (inner ℝ (T (z t - z₀)) (T (-Γ (z t) (w t) (w t))) +
      inner ℝ (T (w t)) (T (w t))))
    (fun t ht ↦ (hY t (hint ht)).norm_sq.hasDerivWithinAt)
    (fun t ht ↦ ((HasDerivAt.inner ℝ (hY t (hint ht)) (hY' t (hint ht))).const_mul 2)
      |>.hasDerivWithinAt)
    fun t ht ↦ ?_
  have ht := hint ht
  have h1 : ‖T (Γ (z t) (w t) (w t))‖ ≤ cT * (C * (cS * ‖T (w t)‖) ^ 2) :=
    (hT _).trans (mul_le_mul_of_nonneg_left ((hΓ t ht _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hS _) 2) hC)) hcT)
  have hcs : -inner ℝ (T (z t - z₀)) (T (-Γ (z t) (w t) (w t))) ≤
      ‖T (z t - z₀)‖ * ‖T (Γ (z t) (w t) (w t))‖ := by
    rw [map_neg, inner_neg_right, neg_neg]
    exact real_inner_le_norm _ _
  have key : ‖T (z t - z₀)‖ * ‖T (Γ (z t) (w t) (w t))‖ ≤ ‖T (w t)‖ ^ 2 := by
    calc ‖T (z t - z₀)‖ * ‖T (Γ (z t) (w t) (w t))‖
        ≤ ‖T (z t - z₀)‖ * (cT * (C * (cS * ‖T (w t)‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (‖T (z t - z₀)‖ * (cT * C * cS ^ 2)) * ‖T (w t)‖ ^ 2 := by ring
      _ ≤ 1 * ‖T (w t)‖ ^ 2 := mul_le_mul_of_nonneg_right (hsmall t ht) (by positivity)
      _ = ‖T (w t)‖ ^ 2 := one_mul _
  linarith [hcs, key, real_inner_self_eq_norm_sq (T (w t))]

/-- A field of bilinear maps continuous at `z₀` is bounded near `z₀`:
`‖Γ(z)(u, v)‖ ≤ C ‖u‖ ‖v‖` for `z` near `z₀`. -/
lemma ContinuousAt.eventually_norm_apply_apply_le {Γ : E → E →L[ℝ] E →L[ℝ] E} {z₀ : E}
    (hΓ : ContinuousAt Γ z₀) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ z in 𝓝 z₀, ∀ u v, ‖Γ z u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  -- the default instance search for `SeminormedAddGroup` on iterated operator spaces times out
  let _ : SeminormedAddGroup (E →L[ℝ] E →L[ℝ] E) :=
    NormedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup
  refine ⟨‖Γ z₀‖ + 1, by positivity, ?_⟩
  filter_upwards [hΓ.norm.eventually (eventually_lt_nhds (lt_add_one ‖Γ z₀‖))] with z hz u v
  calc ‖Γ z u v‖ ≤ ‖Γ z‖ * ‖u‖ * ‖v‖ := (Γ z).le_opNorm₂ u v
    _ ≤ (‖Γ z₀‖ + 1) * ‖u‖ * ‖v‖ := by gcongr

end

end Analysis

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-!
## B. Convex open sets
-/

section Definition

variable [IsManifold I 1 M] (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **O'Neill, Definition 5.5**: an open set that is a normal neighbourhood of each of its points.
It is affine: no metric and no signature enter. -/
@[expose] public def IsConvexOpen (U : Set M) : Prop :=
  IsOpen U ∧ ∀ p ∈ U, cov.IsNormalNeighborhood p U

/-- The **displacement vector** `Δ (p, q) = exp_p⁻¹ q` of `U` (O'Neill, Lemma 5.9): the logarithm
at `p`, read in the vectors whose radial segment stays in `U`. On a convex open set it is the
initial velocity of the geodesic segment from `p` to `q` in `U`
(`CovariantDerivative.IsConvexOpen.velocityWithin_eq_displacement`). -/
@[expose] public noncomputable def displacement (U : Set M) (pq : M × M) : TangentBundle I M :=
  ⟨pq.1, cov.logAt pq.1 (cov.normalDomain pq.1 U) pq.2⟩

public section

variable {cov} {U : Set M}

lemma isConvexOpen_iff : cov.IsConvexOpen U ↔ IsOpen U ∧ ∀ p ∈ U, cov.IsNormalNeighborhood p U :=
  Iff.rfl

lemma IsConvexOpen.isOpen (hU : cov.IsConvexOpen U) : IsOpen U :=
  hU.1

@[simp] lemma displacement_proj (pq : M × M) : (cov.displacement U pq).proj = pq.1 :=
  rfl

lemma displacement_def (pq : M × M) :
    cov.displacement U pq = ⟨pq.1, cov.logAt pq.1 (cov.normalDomain pq.1 U) pq.2⟩ :=
  rfl

lemma IsConvexOpen.isNormalNeighborhood (hU : cov.IsConvexOpen U) {p : M} (hp : p ∈ U) :
    cov.IsNormalNeighborhood p U :=
  hU.2 p hp

/-- The empty set is convex. -/
@[simp] lemma isConvexOpen_empty : cov.IsConvexOpen ∅ :=
  ⟨isOpen_empty, fun _ h ↦ h.elim⟩

/-- A convex open set lies in the interior of `M`: it is a normal neighbourhood of each of its
points. -/
lemma IsConvexOpen.isInteriorPoint (hU : cov.IsConvexOpen U) {q : M} (hq : q ∈ U) :
    I.IsInteriorPoint q := by
  obtain ⟨Ũ, hŨ, hŨU⟩ := hU.isNormalNeighborhood hq
  obtain ⟨v, hv, hvq⟩ := hŨU ▸ hq
  exact hvq ▸ hŨ.isInteriorPoint_expAt hv

end

end Definition

section Regular

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

public section

/-- **Geodesic segments near an interior one stay in every open set containing it**: if the
geodesic `γ_{v₀}` is defined on `[0, 1]`, interior there, and maps `[0, 1]` into an open `W`, then
so does `γ_v` for every `v` near `v₀`; the flow of the spray is continuous near interior orbits.
-/
lemma eventually_forall_maximalGeodesic_mem [ContMDiffCovariantDerivative cov 1]
    {v₀ : TangentBundle I M} (hv₀ : v₀ ∈ cov.expDomain)
    (hint : ∀ t ∈ Icc (0 : ℝ) 1, I.IsInteriorPoint (cov.maximalGeodesic v₀ t))
    {W : Set M} (hW : IsOpen W) (hmaps : ∀ t ∈ Icc (0 : ℝ) 1, cov.maximalGeodesic v₀ t ∈ W) :
    ∀ᶠ v in 𝓝 v₀, v ∈ cov.expDomain ∧ ∀ t ∈ Icc (0 : ℝ) 1, cov.maximalGeodesic v t ∈ W := by
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  have : IsManifold I.tangent ((1 : ℕ∞) : ℕ∞ω) (TangentBundle I M) := by
    have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
    have : IsManifold I ((1 : ℕ∞) : ℕ∞ω) M := IsManifold.of_le (n := 3) (by norm_num)
    have : ContMDiffVectorBundle ((1 : ℕ∞) : ℕ∞ω) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    infer_instance
  have hs : ContMDiff I.tangent I.tangent.tangent ((1 : ℕ∞) : ℕ∞ω) (T% cov.geodesicSpray) :=
    cov.contMDiff_geodesicSpray_one
  have hP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z : TangentBundle I M × ℝ in 𝓝 (v₀, t),
      z.2 ∈ cov.geodesicDomain z.1 ∧ cov.maximalGeodesic z.1 z.2 ∈ W := by
    intro t ht
    have hdom : t ∈ cov.geodesicDomain v₀ := cov.Icc_subset_geodesicDomain hv₀ ht
    have hflow := eventually_contMDiffAt_maximalIntegralCurve (I := I.tangent)
      (M := TangentBundle I M) (n := 1) (p := (t, v₀)) le_rfl hs hdom fun s hs ↦
        (Bundle.isInteriorPoint_totalSpace_iff _).mpr
          (hint s (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht hs))
    have hcont : ContinuousAt (fun q : ℝ × TangentBundle I M ↦
        cov.maximalGeodesic q.2 q.1) (t, v₀) :=
      (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).continuousAt.comp
        (hflow.self_of_nhds.2.continuousAt)
    have hW' := hcont.eventually (hW.mem_nhds (hmaps t ht))
    exact continuous_swap.continuousAt.eventually (hflow.and hW')
      |>.mono fun z hz ↦ ⟨hz.1.1, hz.2⟩
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun v t ↦ t ∈ cov.geodesicDomain v ∧ cov.maximalGeodesic v t ∈ W) hP] with v hv
  exact ⟨(hv 1 (right_mem_Icc.2 zero_le_one)).1, fun t ht ↦ (hv t ht).2⟩

section Displacement

variable [ContMDiffCovariantDerivative cov 1] {U : Set M}

/-- **Openness is automatic** in O'Neill's Definition 5.5: a set that is a normal neighbourhood of
each of its points is a neighbourhood of each of its points. -/
lemma isConvexOpen_iff_forall_isNormalNeighborhood :
    cov.IsConvexOpen U ↔ ∀ p ∈ U, cov.IsNormalNeighborhood p U :=
  ⟨fun hU ↦ hU.2, fun h ↦ ⟨isOpen_iff_mem_nhds.2 fun p hp ↦ (h p hp).mem_nhds, h⟩⟩

/-- On a convex open set, the vectors at `p ∈ U` whose radial segment stays in `U` form a normal
domain with image `U`. -/
lemma IsConvexOpen.isNormalDomain_normalDomain (hU : cov.IsConvexOpen U) {p : M} (hp : p ∈ U) :
    cov.IsNormalDomain p (cov.normalDomain p U) :=
  (hU.isNormalNeighborhood hp).isNormalDomain_normalDomain

lemma IsConvexOpen.image_normalDomain (hU : cov.IsConvexOpen U) {p : M} (hp : p ∈ U) :
    cov.expAt p '' cov.normalDomain p U = U :=
  (hU.isNormalNeighborhood hp).image_normalDomain

lemma IsConvexOpen.mem_image_normalDomain (hU : cov.IsConvexOpen U) {p q : M} (hp : p ∈ U)
    (hq : q ∈ U) : q ∈ cov.expAt p '' cov.normalDomain p U := by
  rw [hU.image_normalDomain hp]
  exact hq

/-- The displacement vector of `(p, q) ∈ U × U` lies in the normal domain of `U` at `p`. -/
lemma IsConvexOpen.displacement_snd_mem (hU : cov.IsConvexOpen U) {pq : M × M}
    (hpq : pq ∈ U ×ˢ U) : (cov.displacement U pq).2 ∈ cov.normalDomain pq.1 U :=
  logAt_mem (hU.mem_image_normalDomain hpq.1 hpq.2)

lemma IsConvexOpen.displacement_mem_expDomain (hU : cov.IsConvexOpen U) {pq : M × M}
    (hpq : pq ∈ U ×ˢ U) : cov.displacement U pq ∈ cov.expDomain :=
  (hU.displacement_snd_mem hpq).1

/-- **`exp ∘ Δ` is the second projection** on `U × U`. -/
lemma IsConvexOpen.exp_displacement (hU : cov.IsConvexOpen U) {pq : M × M}
    (hpq : pq ∈ U ×ˢ U) : cov.exp (cov.displacement U pq) = pq.2 :=
  expAt_logAt (hU.mem_image_normalDomain hpq.1 hpq.2)

/-- The geodesic segment `t ↦ exp_p (t Δ(p, q))` stays in `U`. -/
lemma IsConvexOpen.expAt_smul_displacement_mem (hU : cov.IsConvexOpen U) {pq : M × M}
    (hpq : pq ∈ U ×ˢ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cov.expAt pq.1 (t • (cov.displacement U pq).2) ∈ U :=
  (hU.displacement_snd_mem hpq).2 t ht

/-- The displacement vector vanishes on the diagonal. -/
lemma IsConvexOpen.displacement_self (hU : cov.IsConvexOpen U) {p : M} (hp : p ∈ U) :
    cov.displacement U (p, p) = ⟨p, 0⟩ :=
  congrArg (fun v ↦ (⟨p, v⟩ : TangentBundle I M)) (hU.isNormalDomain_normalDomain hp).logAt_self

/-- **Uniqueness of the displacement vector**: a vector at `p` whose radial segment stays in `U`
and which `exp_p` sends to `q` is `Δ (p, q)`. -/
lemma IsConvexOpen.displacement_eq (hU : cov.IsConvexOpen U) {pq : M × M}
    {w : TangentSpace I pq.1} (hw : w ∈ cov.normalDomain pq.1 U)
    (hexp : cov.expAt pq.1 w = pq.2) : cov.displacement U pq = ⟨pq.1, w⟩ := by
  have h0 : cov.expAt pq.1 ((0 : ℝ) • w) = pq.1 :=
    ((cov.maximalGeodesic_eq_expAt (cov.zero_mem_geodesicDomain ⟨pq.1, w⟩)).2).symm.trans
      (cov.maximalGeodesic_zero _)
  have hp : pq.1 ∈ U := h0 ▸ hw.2 0 (left_mem_Icc.2 zero_le_one)
  have h := (hU.isNormalDomain_normalDomain hp).logAt_expAt hw
  rw [hexp] at h
  exact congrArg (fun v ↦ (⟨pq.1, v⟩ : TangentBundle I M)) h

/-- The geodesic segment from `p` to `q` in `U` has initial velocity `Δ (p, q)` (O'Neill,
Proposition 3.31 in the normal neighbourhood `U` of `p`). -/
lemma IsConvexOpen.isGeodesicOn_displacement (hU : cov.IsConvexOpen U) {pq : M × M}
    (hpq : pq ∈ U ×ˢ U) :
    cov.IsGeodesicOn (fun t ↦ cov.expAt pq.1 (t • (cov.displacement U pq).2)) (Icc 0 1) ∧
      velocityWithin I (fun t ↦ cov.expAt pq.1 (t • (cov.displacement U pq).2)) (Icc 0 1) 0 =
        cov.displacement U pq := by
  obtain ⟨hg, -, -, -, hv, -⟩ :=
    (hU.isNormalDomain_normalDomain hpq.1).isGeodesicOn_radial_and_unique
      (hU.mem_image_normalDomain hpq.1 hpq.2)
  exact ⟨hg, hv⟩

/-- **The displacement vector is the initial velocity of every geodesic segment in `U`** from `p`
to `q` (O'Neill, Definition 5.5 with Proposition 3.31). -/
lemma IsConvexOpen.velocityWithin_eq_displacement (hU : cov.IsConvexOpen U) {pq : M × M}
    {σ : ℝ → M} (hσ : cov.IsGeodesicOn σ (Icc 0 1)) (h0 : σ 0 = pq.1)
    (h1 : σ 1 = pq.2) (hσU : MapsTo σ (Icc 0 1) U) :
    velocityWithin I σ (Icc 0 1) 0 = cov.displacement U pq := by
  have hp : pq.1 ∈ U := h0 ▸ hσU (left_mem_Icc.2 zero_le_one)
  exact ((hU.isNormalDomain_normalDomain hp).velocityWithin_eq_and_eqOn hσ h0 h1
    (by rw [hU.image_normalDomain hp]; exact hσU)).1

/-- **Displacement vectors are compatible with restriction** to a smaller convex open set. -/
lemma IsConvexOpen.displacement_eqOn_of_subset (hU : cov.IsConvexOpen U) {V : Set M}
    (hV : cov.IsConvexOpen V) (hVU : V ⊆ U) :
    EqOn (cov.displacement V) (cov.displacement U) (V ×ˢ V) := fun pq hpq ↦
  congrArg (fun v ↦ (⟨pq.1, v⟩ : TangentBundle I M))
    ((hU.isNormalDomain_normalDomain (hVU hpq.1)).logAt_eqOn_of_subset (normalDomain_mono hVU)
      (hV.mem_image_normalDomain hpq.1 hpq.2))

/-- The image of `U × U` under the displacement vector: the vectors over `U` whose radial segment
stays in `U`. -/
lemma IsConvexOpen.image_displacement (hU : cov.IsConvexOpen U) :
    cov.displacement U '' (U ×ˢ U) = {v | v.proj ∈ U ∧ v.2 ∈ cov.normalDomain v.proj U} := by
  ext v
  refine ⟨?_, fun ⟨hp, hw⟩ ↦ ⟨(v.proj, cov.exp v),
    ⟨hp, cov.image_normalDomain_subset U (mem_image_of_mem (cov.expAt v.proj) hw)⟩,
    hU.displacement_eq hw rfl⟩⟩
  rintro ⟨pq, hpq, rfl⟩
  exact ⟨hpq.1, hU.displacement_snd_mem hpq⟩

/-- **The image of the displacement vector is open** (O'Neill, Lemma 5.9): radial segments near
one in `U` stay in `U` (`CovariantDerivative.eventually_forall_maximalGeodesic_mem`). -/
lemma IsConvexOpen.isOpen_image_displacement (hU : cov.IsConvexOpen U) :
    IsOpen (cov.displacement U '' (U ×ˢ U)) := by
  rw [hU.image_displacement, isOpen_iff_mem_nhds]
  rintro ⟨p, w⟩ ⟨hp, hw⟩
  have hv : (⟨p, w⟩ : TangentBundle I M) ∈ cov.expDomain := hw.1
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : cov.maximalGeodesic ⟨p, w⟩ t ∈ U := by
    rw [(cov.maximalGeodesic_eq_expAt (cov.Icc_subset_geodesicDomain hv ht)).2]
    exact hw.2 t ht
  filter_upwards [eventually_forall_maximalGeodesic_mem hv
    (fun t ht ↦ hU.isInteriorPoint (hseg t ht)) hU.isOpen hseg,
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).continuousAt.preimage_mem_nhds
      (hU.isOpen.mem_nhds hp)] with v hv' hvp
  refine ⟨hvp, hv'.1, fun t ht ↦ ?_⟩
  rw [← (cov.maximalGeodesic_eq_expAt (cov.Icc_subset_geodesicDomain hv'.1 ht)).2]
  exact hv'.2 t ht

end Displacement

/-- **O'Neill, Lemma 5.9**: on a convex open set `U`, the displacement vector
`Δ (p, q) = exp_p⁻¹ q`, the initial velocity of the geodesic segment from `p` to `q` in `U`, is
`C^n` on `U × U`, for a `C^n` connection on a `C^{n+2}` manifold with corners, `1 ≤ n`. It inverts
`E = (π, exp)` there, by O'Neill, Lemma 5.6, and the uniqueness of geodesic segments in `U`
(O'Neill, Proposition 3.31). Beats O'Neill (smooth metrics, no boundary) by its connection, its
regularity and the boundary of `M`. -/
lemma IsConvexOpen.contMDiffOn_displacement {n : ℕ∞} [IsManifold I (n + 2) M]
    [ContMDiffCovariantDerivative cov n] (hn : 1 ≤ n) {U : Set M} (hU : cov.IsConvexOpen U) :
    ContMDiffOn (I.prod I) I.tangent n (cov.displacement U) (U ×ˢ U) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hninf : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivative cov 1 := ContMDiffCovariantDerivative.of_le cov hn1 hninf
  intro pq₀ hpq₀
  obtain ⟨p₀, q₀⟩ := pq₀
  have hŨ₀ := hU.isNormalDomain_normalDomain hpq₀.1
  have hq₀ := hU.mem_image_normalDomain hpq₀.1 hpq₀.2
  set w₀ := cov.logAt p₀ (cov.normalDomain p₀ U) q₀ with hw₀
  have hw₀U : w₀ ∈ cov.normalDomain p₀ U := logAt_mem hq₀
  have hv₀ : (⟨p₀, w₀⟩ : TangentBundle I M) ∈ cov.expDomain := hŨ₀.subset_expDomainAt hw₀U
  have hF := cov.isLocalDiffeomorphAt_proj_exp hn
    (fun t ht ↦ hŨ₀.isInteriorPoint_expAt (hŨ₀.smul_mem hw₀U ht.1 ht.2.le))
    (hŨ₀.isInvertible_mfderiv w₀ hw₀U)
  set ψ := hF.localInverse with hψ
  have hFv₀ : (p₀, cov.exp ⟨p₀, w₀⟩) = (p₀, q₀) := by
    rw [Prod.mk.injEq]
    exact ⟨rfl, expAt_logAt hq₀⟩
  have hψ₀ : ψ (p₀, q₀) = ⟨p₀, w₀⟩ := by
    rw [← hFv₀]
    exact hF.localInverse_left_inv hF.localInverse_mem_target
  have hψc : ContinuousAt ψ (p₀, q₀) := by
    rw [← hFv₀]
    exact hF.continuousAt_localInverse
  have hψs : (p₀, q₀) ∈ ψ.source := by
    rw [← hFv₀]
    exact hF.localInverse_mem_source
  -- nearby geodesic segments stay in `U`
  have hseg := eventually_forall_maximalGeodesic_mem (cov := cov) hv₀
    (fun t ht ↦ by
      rw [(cov.maximalGeodesic_eq_expAt (cov.Icc_subset_geodesicDomain hv₀ ht)).2]
      exact hŨ₀.isInteriorPoint_expAt (hŨ₀.smul_mem hw₀U ht.1 ht.2))
    hU.isOpen fun t ht ↦ by
      rw [(cov.maximalGeodesic_eq_expAt (cov.Icc_subset_geodesicDomain hv₀ ht)).2]
      exact hw₀U.2 t ht
  rw [← hψ₀] at hseg
  have hev : cov.displacement U =ᶠ[𝓝 (p₀, q₀)] ψ := by
    filter_upwards [hψc.eventually hseg, (hU.isOpen.prod hU.isOpen).mem_nhds hpq₀,
      ψ.open_source.mem_nhds hψs] with pq hseg' hpq hψpq
    obtain ⟨p, q⟩ := pq
    have hFψ' : ((ψ (p, q)).proj, cov.exp (ψ (p, q))) = (p, q) :=
      hF.localInverse_right_inv hψpq
    have hFψ := Prod.ext_iff.mp hFψ'
    rcases hv : ψ (p, q) with ⟨p', w⟩
    rw [hv] at hFψ hseg'
    obtain ⟨hpp, hexp⟩ := hFψ
    have hpp' : p' = p := hpp
    subst hpp'
    have hwU : w ∈ cov.normalDomain p' U := ⟨hseg'.1, fun t ht ↦ by
      have h := hseg'.2 t ht
      rwa [(cov.maximalGeodesic_eq_expAt (cov.Icc_subset_geodesicDomain hseg'.1 ht)).2] at h⟩
    exact hU.displacement_eq hwU hexp
  have hψC : ContMDiffAt (I.prod I) I.tangent n ψ (p₀, q₀) := by
    rw [← hFv₀]
    exact hF.contMDiffAt_localInverse
  exact (hψC.congr_of_eventuallyEq hev).contMDiffWithinAt

/-- **O'Neill, Lemma 5.9**: on a convex open set `U`, `E = (π, exp)` is a `C^n` diffeomorphism of
the open set `Δ (U × U)` onto `U × U`, with inverse the displacement vector `Δ`, for a `C^n`
connection on a `C^{n+2}` manifold with corners, `1 ≤ n`. -/
lemma IsConvexOpen.exists_partialDiffeomorph_displacement {n : ℕ∞} [IsManifold I (n + 2) M]
    [ContMDiffCovariantDerivative cov n] (hn : 1 ≤ n) {U : Set M} (hU : cov.IsConvexOpen U) :
    ∃ Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) n,
      Φ.source = cov.displacement U '' (U ×ˢ U) ∧ Φ.target = U ×ˢ U ∧
      EqOn (Φ : TangentBundle I M → M × M) (fun v ↦ (v.proj, cov.exp v)) Φ.source ∧
      EqOn (Φ.symm : M × M → TangentBundle I M) (cov.displacement U) (U ×ˢ U) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hninf : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivative cov 1 := ContMDiffCovariantDerivative.of_le cov hn1 hninf
  have hE (pq : M × M) (hpq : pq ∈ U ×ˢ U) :
      ((cov.displacement U pq).proj, cov.exp (cov.displacement U pq)) = pq :=
    Prod.ext rfl (hU.exp_displacement hpq)
  have hinj : InjOn (fun v : TangentBundle I M ↦ (v.proj, cov.exp v))
      (cov.displacement U '' (U ×ˢ U)) := by
    rintro _ ⟨pq, hpq, rfl⟩ _ ⟨pq', hpq', rfl⟩ h
    exact congrArg (cov.displacement U) ((hE pq hpq).symm.trans (h.trans (hE pq' hpq')))
  have himage : (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) ''
      (cov.displacement U '' (U ×ˢ U)) = U ×ˢ U := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨cov.displacement U z, mem_image_of_mem _ hz, hE z hz⟩⟩
    rintro ⟨_, ⟨pq, hpq, rfl⟩, rfl⟩
    exact (congrArg (· ∈ U ×ˢ U) (hE pq hpq)).mpr hpq
  have hloc : IsLocalDiffeomorphOn I.tangent (I.prod I) n
      (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) (cov.displacement U '' (U ×ˢ U)) := by
    rintro ⟨_, pq, hpq, rfl⟩
    have hw := hU.displacement_snd_mem hpq
    exact cov.isLocalDiffeomorphAt_proj_exp hn
      (fun t ht ↦ hU.isInteriorPoint (hw.2 t ⟨ht.1, ht.2.le⟩))
      ((hU.isNormalDomain_normalDomain hpq.1).isInvertible_mfderiv _ hw)
  rcases isEmpty_or_nonempty (TangentBundle I M) with hT | hT
  · have : IsEmpty M := ⟨fun x ↦ hT.false ⟨x, 0⟩⟩
    let Φ₀ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) n :=
      { toFun := fun v ↦ (v.proj, cov.exp v)
        invFun := fun z ↦ (isEmptyElim z.1 : TangentBundle I M)
        source := ∅
        target := ∅
        map_source' := fun _ h ↦ h.elim
        map_target' := fun _ h ↦ h.elim
        left_inv' := fun _ h ↦ h.elim
        right_inv' := fun _ h ↦ h.elim
        open_source := isOpen_empty
        open_target := isOpen_empty
        contMDiffOn_toFun := contMDiffOn_empty
        contMDiffOn_invFun := contMDiffOn_empty }
    exact ⟨Φ₀, (eq_empty_of_isEmpty _).symm, (eq_empty_of_isEmpty _).symm,
      fun v _ ↦ isEmptyElim v, fun z _ ↦ isEmptyElim z.1⟩
  obtain ⟨Φ, hΦs, hΦt, hΦ, hΦsymm⟩ :=
    hloc.exists_partialDiffeomorph hU.isOpen_image_displacement hinj
  refine ⟨Φ, hΦs, hΦt.trans himage, fun v _ ↦ congrFun hΦ v, fun pq hpq ↦ ?_⟩
  have hmem : pq ∈ (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) ''
      (cov.displacement U '' (U ×ˢ U)) := by
    rw [himage]
    exact hpq
  rw [hΦsymm]
  exact hinj (invFunOn_mem hmem) (mem_image_of_mem _ hpq)
    ((invFunOn_eq hmem).trans (hE pq hpq).symm)

variable (cov) in
/-- **O'Neill, Proposition 5.7** (after Whitehead): every interior point `p` has arbitrarily small
convex neighbourhoods, for a `C¹` connection on the tangent bundle of a `C³` manifold with
corners. In the chart at `p`, with a Euclidean structure `T` on the model space, the ball
`‖T (φ q - φ p)‖ < δ` is convex for small `δ`: along a geodesic, where the connection coefficients
are bounded, the squared radius is convex (`convexOn_norm_sq_sub_of_spray`), so a short geodesic
between two points of the ball stays in it, and the two-point exponential map
(`CovariantDerivative.exists_partialDiffeomorph_proj_exp`) gives its initial vector. Beats O'Neill
(smooth metrics, no boundary) by being affine, `C¹` and valid at interior points of manifolds with
corners. -/
lemma exists_isConvexOpen_subset [ContMDiffCovariantDerivative cov 1] {p : M}
    (hp : I.IsInteriorPoint p) {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ U ⊆ W, p ∈ U ∧ cov.IsConvexOpen U := by
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 2) M := by
    rw [(by norm_num : (((1 : ℕ∞) : ℕ∞ω) + 2) = 3)]; infer_instance
  have : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) := ‹ContMDiffCovariantDerivative cov 1›
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  have : ContMDiffVectorBundle ((1 : ℕ∞ω) + 1) E (TangentSpace I : M → Type _) I := by
    have : IsManifold I ((1 : ℕ∞ω) + 1 + 1) M := IsManifold.of_le (n := 3) (by norm_num)
    exact TangentBundle.contMDiffVectorBundle
  set φ := extChartAt I p with hφ
  set z₀ := φ p with hz₀
  set eT := trivializationAt E (TangentSpace I : M → Type _) p with heT
  set T : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).toContinuousLinearMap
    with hT
  set T' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E :=
    (toEuclidean : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).symm.toContinuousLinearMap
    with hT'
  have hTT (x : E) : T' (T x) = x := toEuclidean.symm_apply_apply x
  set Γ := cov.connectionCoeff p with hΓdef
  have hint : z₀ ∈ interior φ.target := I.isInteriorPoint_iff.mp hp
  have hpw0 : (eT ⟨p, 0⟩).2 = 0 := TangentBundle.trivializationAt_mk_self_snd p 0
  have hsz : φ.symm z₀ = p := φ.left_inv (mem_extChartAt_source p)
  -- the two-point exponential map and the flow of the spray in the chart
  obtain ⟨U₀, -, hpU₀, Φ₂, hpΦ₂, -, hU₀T, hΦ₂, hΦ₂diag⟩ :=
    cov.exists_partialDiffeomorph_proj_exp (n := 1) le_rfl hp
  obtain ⟨V, hV, hV0, Φ, hΦ, hΦU, hΦ0, hΦd, hexp⟩ :=
    cov.exists_exp_smul_eq_extChartAt_symm (n := 1) le_rfl hp
  -- a region around `z₀` where the connection coefficients are bounded
  have hΓ : ContDiffOn ℝ 1 Γ (interior φ.target) :=
    (cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) p).mono fun z hz ↦
      ⟨interior_subset hz, by simpa using (extChartAt I p).map_target (interior_subset hz)⟩
  have hΓc : ContinuousAt Γ z₀ := hΓ.continuousOn.continuousAt (isOpen_interior.mem_nhds hint)
  obtain ⟨C, hC0, hCev⟩ := hΓc.eventually_norm_apply_apply_le
  obtain ⟨cT, hcT0, hcT⟩ := T.bound
  obtain ⟨cS, hcS0, hcS⟩ := T'.bound
  have hTS (x : E) : ‖x‖ ≤ cS * ‖T x‖ := by
    have h := hcS (T x)
    rwa [hTT] at h
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_interior.mem_nhds hint) hCev)
  have hK0 : 0 ≤ cT * C * cS ^ 2 := by positivity
  set δ₀ : ℝ := min (1 / (cT * C * cS ^ 2 + 1)) (η / (cS + 1)) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (div_pos one_pos (by linarith)) (div_pos hη (by linarith))
  have hR (z : E) (hz : ‖T (z - z₀)‖ < δ₀) :
      z ∈ interior φ.target ∧ ∀ u v, ‖Γ z u v‖ ≤ C * ‖u‖ * ‖v‖ := by
    refine hηsub ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have h2 : ‖T (z - z₀)‖ ≤ η / (cS + 1) := hz.le.trans (min_le_right _ _)
    have h3 : cS * (η / (cS + 1)) < η := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    calc ‖z - z₀‖ ≤ cS * ‖T (z - z₀)‖ := hTS _
      _ ≤ cS * (η / (cS + 1)) := mul_le_mul_of_nonneg_left h2 hcS0.le
      _ < η := h3
  have hsmall (z : E) (hz : ‖T (z - z₀)‖ < δ₀) : ‖T (z - z₀)‖ * (cT * C * cS ^ 2) ≤ 1 := by
    have h1 : ‖T (z - z₀)‖ ≤ 1 / (cT * C * cS ^ 2 + 1) := hz.le.trans (min_le_left _ _)
    calc ‖T (z - z₀)‖ * (cT * C * cS ^ 2) ≤ 1 / (cT * C * cS ^ 2 + 1) * (cT * C * cS ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hK0
      _ ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
          linarith
  -- the flow of the zero vector stays at `z₀`, so short flows stay in the region
  have hΦz₀ (t : ℝ) (ht : t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2)) : (Φ (t, (z₀, 0))).1 = z₀ := by
    have h := (hexp ⟨p, 0⟩ (mem_chart_source H p) (by rw [hpw0]; exact hV0) t ht).2
    rw [hpw0] at h
    have hmem : (Φ (t, (z₀, 0))).1 ∈ φ.target :=
      interior_subset (hΦU _ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hV0⟩)
    refine φ.symm.injOn hmem (φ.map_source (mem_extChartAt_source p)) ?_
    have h0 : cov.exp ⟨p, (0 : E)⟩ = p := cov.exp_zero p
    rw [← h, hsz, smul_zero]
    exact h0
  have hRopen : IsOpen {z : E | ‖T (z - z₀)‖ < δ₀} :=
    isOpen_lt (T.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const
  have htube : ∀ᶠ q in 𝓝 ((z₀, 0) : E × E), ∀ t ∈ Icc (0 : ℝ) 1, ‖T ((Φ (t, q)).1 - z₀)‖ < δ₀ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ ?_
    have htI : t ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc : ContinuousAt Φ (t, (z₀, 0)) :=
      hΦ.continuousOn.continuousAt ((isOpen_Ioo.prod hV).mem_nhds ⟨htI, hV0⟩)
    have hc' : ContinuousAt (fun z : (E × E) × ℝ ↦ (Φ (z.2, z.1)).1) ((z₀, 0), t) :=
      continuous_fst.continuousAt.comp
        (ContinuousAt.comp (f := Prod.swap) (x := ((z₀, 0), t)) hc continuous_swap.continuousAt)
    refine hc'.eventually (hRopen.mem_nhds ?_)
    simp only [Set.mem_ofPred_eq]
    rw [hΦz₀ t ⟨by linarith [ht.1], by linarith [ht.2]⟩, sub_self, map_zero, norm_zero]
    exact hδ₀pos
  -- the chart of `TM` at the zero vector at `p`
  set ext := extChartAt I.tangent (⟨p, 0⟩ : TangentBundle I M) with hext
  have hextsrc (v : TangentBundle I M) : v ∈ ext.source ↔ v.proj ∈ (chartAt H p).source := by
    rw [hext, extChartAt_source]
    exact TangentBundle.mem_chart_source_iff _ _
  have hextv {v : TangentBundle I M} (hv : v.proj ∈ (chartAt H p).source) :
      ext v = (φ v.proj, (eT v).2) :=
    extChartAt_totalSpace_apply (IB := I) (p := (⟨p, 0⟩ : TangentBundle I M))
      (by simpa [heT] using hv)
  have hext0 : ext ⟨p, 0⟩ = (z₀, 0) := by
    rw [hextv (v := ⟨p, 0⟩) (mem_chart_source H p), hpw0]
  have hsymm : ∀ᶠ y in 𝓝 ((z₀, 0) : E × E), ext.symm y ∈ Φ₂.source := by
    have h := continuousAt_extChartAt_symm (I := I.tangent) (⟨p, 0⟩ : TangentBundle I M)
    rw [← hext, hext0] at h
    refine h.eventually (Φ₂.open_source.mem_nhds ?_)
    rw [← hext0, ext.left_inv ((hextsrc _).mpr (mem_chart_source H p))]
    exact hpΦ₂
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (hV.mem_nhds hV0) htube) hsymm)
  -- the vectors of the ball `S` in the chart of `TM`: inside the two-point domain, and star-shaped
  -- in each fibre
  set S : Set (TangentBundle I M) := ext.source ∩ ext ⁻¹' Metric.ball (z₀, 0) ρ with hS
  have hSo : IsOpen S := isOpen_extChartAt_preimage' _ Metric.isOpen_ball
  have hSsrc : S ⊆ Φ₂.source := fun v hv ↦ by
    have h := (hρsub hv.2).2
    rwa [Set.mem_ofPred_eq, ext.left_inv hv.1] at h
  have hSmem {q : M} (hq : q ∈ (chartAt H p).source) {u : E} :
      (⟨q, u⟩ : TangentBundle I M) ∈ S ↔ dist (φ q, (eT ⟨q, u⟩).2) (z₀, 0) < ρ := by
    rw [hS, mem_inter_iff, hextsrc, mem_preimage, hextv (v := ⟨q, u⟩) hq, Metric.mem_ball]
    exact and_iff_right hq
  have hfib {q : M} (hq : q ∈ (chartAt H p).source) {u : E}
      (hu : (⟨q, u⟩ : TangentBundle I M) ∈ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      (⟨q, t • u⟩ : TangentBundle I M) ∈ S := by
    have hb : q ∈ eT.baseSet := by simpa [heT] using hq
    have hlin : (eT ⟨q, t • u⟩).2 = t • (eT ⟨q, u⟩).2 :=
      (eT.continuousLinearMapAt_apply_of_mem (R := ℝ) hb (t • u)).symm.trans
        (((eT.continuousLinearMapAt ℝ q).map_smul t u).trans
          (congrArg (t • ·) (eT.continuousLinearMapAt_apply_of_mem (R := ℝ) hb u)))
    rw [hSmem hq] at hu
    rw [hSmem hq, hlin]
    simp only [Prod.dist_eq] at hu ⊢
    refine lt_of_le_of_lt (max_le_max le_rfl ?_) hu
    rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  have hzero {q : M} (hq : q ∈ (chartAt H p).source) (hqρ : dist (φ q) z₀ < ρ) :
      (⟨q, 0⟩ : TangentBundle I M) ∈ S := by
    have hb : q ∈ eT.baseSet := by simpa [heT] using hq
    have h0 : (eT ⟨q, (0 : E)⟩).2 = 0 := by
      have h := (eT.continuousLinearMapAt ℝ q).map_zero
      rw [eT.continuousLinearMapAt_apply_of_mem (R := ℝ) hb] at h
      exact h
    refine (hSmem hq (u := (0 : E))).mpr ?_
    rw [h0]
    simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hqρ
  -- the two-point map restricted to `S`, and a product neighbourhood in its target
  set Φ₂' := Φ₂.restrOpen S hSo with hΦ₂'
  have hpS : (⟨p, 0⟩ : TangentBundle I M) ∈ S :=
    hzero (mem_chart_source H p) (by rw [dist_self]; exact hρ)
  have hpT : (p, p) ∈ Φ₂.target ∩ Φ₂.symm ⁻¹' S :=
    ⟨hU₀T ⟨hpU₀, hpU₀⟩, by rw [mem_preimage, hΦ₂diag p hpU₀]; exact hpS⟩
  obtain ⟨U₁, U₂, hU₁, hp₁, hU₂, hp₂, hU₁₂⟩ :=
    mem_nhds_prod_iff'.mp (Φ₂'.open_target.mem_nhds hpT)
  -- the convex ball
  set N : Set M := (((U₁ ∩ U₂) ∩ W) ∩ (chartAt H p).source) ∩ {q | dist (φ q) z₀ < ρ} with hN
  have hNp : N ∈ 𝓝 p := by
    refine inter_mem (inter_mem (inter_mem (inter_mem (hU₁.mem_nhds hp₁) (hU₂.mem_nhds hp₂))
      hW) (chart_source_mem_nhds H p)) ?_
    exact (continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds z₀ hρ)
  have hNz : φ.symm ⁻¹' N ∩ {z : E | ‖T (z - z₀)‖ < δ₀} ∈ 𝓝 z₀ := by
    refine inter_mem ((continuousAt_extChartAt_symm p).preimage_mem_nhds ?_)
      (hRopen.mem_nhds (by simpa using hδ₀pos))
    rw [hsz]
    exact hNp
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hNz
  set δ : ℝ := ε / (cS + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδsub (z : E) (hz : ‖T (z - z₀)‖ < δ) :
      z ∈ φ.symm ⁻¹' N ∩ {z : E | ‖T (z - z₀)‖ < δ₀} := by
    refine hεsub ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have h3 : cS * (ε / (cS + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    calc ‖z - z₀‖ ≤ cS * ‖T (z - z₀)‖ := hTS _
      _ ≤ cS * δ := mul_le_mul_of_nonneg_left hz.le hcS0.le
      _ < ε := h3
  have hδo : IsOpen {z : E | ‖T (z - z₀)‖ < δ} :=
    isOpen_lt (T.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const
  set B : Set M := φ.source ∩ φ ⁻¹' {z : E | ‖T (z - z₀)‖ < δ} with hB
  have hBo : IsOpen B := isOpen_extChartAt_preimage' p hδo
  have hpB : p ∈ B := by
    have h : ‖T (z₀ - z₀)‖ < δ := by rw [sub_self, map_zero, norm_zero]; exact hδ
    exact ⟨mem_extChartAt_source p, h⟩
  have hBN {q : M} (hq : q ∈ B) : q ∈ N := by
    have h := (hδsub _ hq.2).1
    rwa [mem_preimage, φ.left_inv hq.1] at h
  have hBc {q : M} (hq : q ∈ B) : q ∈ (chartAt H p).source := (hBN hq).1.2
  -- **convexity**: a short geodesic between two points of `B` stays in `B`
  have hconv {q : M} (hq : q ∈ B) {u : E} (huS : (⟨q, u⟩ : TangentBundle I M) ∈ S)
      (huB : cov.exp ⟨q, u⟩ ∈ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      cov.exp ⟨q, t • u⟩ ∈ B := by
    have hqc := hBc hq
    set r₀ : E × E := (φ q, (eT ⟨q, u⟩).2) with hr₀
    have hr₀ρ : r₀ ∈ Metric.ball ((z₀, 0) : E × E) ρ := (hSmem hqc).mp huS
    have hr₀V : r₀ ∈ V := (hρsub hr₀ρ).1.1
    have hreg := (hρsub hr₀ρ).1.2
    have hI (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hI3 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s ∈ Ioo (-3 : ℝ) 3 :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hexpq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : cov.exp ⟨q, s • u⟩ = φ.symm (Φ (s, r₀)).1 :=
      (hexp ⟨q, u⟩ hqc hr₀V s (hI s hs)).2
    have hzT (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (Φ (s, r₀)).1 ∈ φ.target :=
      interior_subset (hΦU _ ⟨hI3 s hs, hr₀V⟩)
    have hcvx := convexOn_norm_sq_sub_of_spray T hcT0.le hC0 hTS hcT (Γ := Γ)
      (z := fun s ↦ (Φ (s, r₀)).1) (w := fun s ↦ (Φ (s, r₀)).2) (z₀ := z₀) (a := 0) (b := 1)
      (fun s hs ↦ (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt s
        (hΦd r₀ hr₀V s (hI3 s hs)))
      (fun s hs ↦ (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt s
        (hΦd r₀ hr₀V s (hI3 s hs)))
      (fun s hs u ↦ ((hR _ (hreg s hs)).2 u u).trans_eq (by ring))
      (fun s hs ↦ hsmall _ (hreg s hs))
    have h0B : ‖T ((Φ (0, r₀)).1 - z₀)‖ < δ := by
      rw [hΦ0 r₀ hr₀V]
      exact hq.2
    have h1B : ‖T ((Φ (1, r₀)).1 - z₀)‖ < δ := by
      have h1 := hexpq 1 (right_mem_Icc.2 zero_le_one)
      rw [one_smul] at h1
      have h := huB.2
      rw [h1, mem_preimage, φ.right_inv (hzT 1 (right_mem_Icc.2 zero_le_one))] at h
      exact h
    have hft := hcvx.le_on_segment (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (by rw [segment_eq_Icc zero_le_one]; exact ht)
    have htB : ‖T ((Φ (t, r₀)).1 - z₀)‖ < δ := by
      refine lt_of_pow_lt_pow_left₀ 2 hδ.le (hft.trans_lt (max_lt ?_ ?_))
      · exact pow_lt_pow_left₀ h0B (norm_nonneg _) two_ne_zero
      · exact pow_lt_pow_left₀ h1B (norm_nonneg _) two_ne_zero
    rw [hexpq t ht]
    refine ⟨φ.map_target (hzT t ht), ?_⟩
    rw [mem_preimage, φ.right_inv (hzT t ht)]
    exact htB
  refine ⟨B, fun q hq ↦ (hBN hq).1.1.2, hpB, hBo, fun q hq ↦ ?_⟩
  have hqc := hBc hq
  have hqU : q ∈ U₁ ∩ U₂ := (hBN hq).1.1.1
  -- the normal domain at `q`
  set Wq : Set (TangentSpace I q) :=
    {u | (⟨q, u⟩ : TangentBundle I M) ∈ S ∧ cov.exp ⟨q, u⟩ ∈ B} with hWq
  have hFΦ {v : TangentBundle I M} (hv : v ∈ S) : Φ₂ v = (v.proj, cov.exp v) :=
    (hΦ₂ (hSsrc hv)).symm
  refine ⟨Wq, ⟨?_, ?_, ?_, ?_, fun v hv ↦ ?_⟩, ?_⟩
  · have hO : IsOpen (S ∩ Φ₂ ⁻¹' (univ ×ˢ B)) :=
      (Φ₂.contMDiffOn.continuousOn.mono hSsrc).isOpen_inter_preimage hSo (isOpen_univ.prod hBo)
    have heq : Wq = (fun u : E ↦ (⟨q, u⟩ : TangentBundle I M)) ⁻¹' (S ∩ Φ₂ ⁻¹' (univ ×ˢ B)) := by
      ext u
      refine ⟨fun hu ↦ ⟨hu.1, ?_⟩, fun hu ↦ ⟨hu.1, ?_⟩⟩
      · rw [mem_preimage, hFΦ hu.1]
        exact ⟨mem_univ _, hu.2⟩
      · have h := hu.2
        rw [mem_preimage, hFΦ hu.1] at h
        exact h.2
    rw [heq]
    exact hO.preimage (FiberBundle.continuous_totalSpaceMk E _ q)
  · refine ⟨hzero hqc (hBN hq).2, ?_⟩
    rw [cov.exp_zero]
    exact hq
  · intro u hu a b ha hb hab
    rw [smul_zero, zero_add]
    exact ⟨hfib hqc hu.1 hb (by linarith), hconv hq hu.1 hu.2 ⟨hb, by linarith⟩⟩
  · intro u hu u' hu' huu'
    have h : Φ₂ ⟨q, u⟩ = Φ₂ ⟨q, u'⟩ := by
      rw [hFΦ hu.1, hFΦ hu'.1]
      exact congrArg (Prod.mk q) huu'
    exact TotalSpace.mk_injective q (Φ₂.injOn (hSsrc hu.1) (hSsrc hu'.1) h)
  · have hsrc := hSsrc hv.1
    have hloc := Φ₂.isLocalDiffeomorphAt I.tangent (I.prod I) _ hsrc
    have heqF : (fun v : TangentBundle I M ↦ (v.proj, cov.exp v)) =ᶠ[𝓝 ⟨q, v⟩] Φ₂ :=
      Filter.eventuallyEq_of_mem (Φ₂.open_source.mem_nhds hsrc) hΦ₂
    have hdF : (mfderiv I.tangent (I.prod I) (fun v : TangentBundle I M ↦ (v.proj, cov.exp v))
        ⟨q, v⟩).IsInvertible := by
      rw [heqF.mfderiv_eq]
      exact hloc.isInvertible_mfderiv (by simp)
    have hdexp : MDifferentiableAt I.tangent I cov.exp ⟨q, v⟩ :=
      mdifferentiableAt_snd.comp _
        ((hloc.mdifferentiableAt (by simp)).congr_of_eventuallyEq heqF)
    exact (cov.isInvertible_mfderiv_proj_exp_iff hdexp).mp hdF
  · ext r
    refine ⟨fun ⟨u, hu, hur⟩ ↦ hur ▸ hu.2, fun hr ↦ ?_⟩
    have hT' : (q, r) ∈ Φ₂'.target := hU₁₂ ⟨hqU.1, (hBN hr).1.1.1.2⟩
    have hv : Φ₂.symm (q, r) ∈ Φ₂.source ∩ S := Φ₂'.map_target hT'
    have hFv : Φ₂ (Φ₂.symm (q, r)) = (q, r) := Φ₂'.right_inv hT'
    rw [hFΦ hv.2, Prod.mk.injEq] at hFv
    have hvq : (⟨q, (Φ₂.symm (q, r)).2⟩ : TangentBundle I M) = Φ₂.symm (q, r) :=
      TotalSpace.ext hFv.1.symm HEq.rfl
    refine ⟨(Φ₂.symm (q, r)).2, ⟨hvq ▸ hv.2, ?_⟩, ?_⟩
    · rw [hvq, hFv.2]
      exact hr
    · exact (congrArg cov.exp hvq).trans hFv.2

variable (cov) in
/-- **Convex open sets form a basis of the neighbourhoods** of every interior point (O'Neill,
Proposition 5.7). -/
lemma nhds_basis_isConvexOpen [ContMDiffCovariantDerivative cov 1] {p : M}
    (hp : I.IsInteriorPoint p) : (𝓝 p).HasBasis (fun U ↦ p ∈ U ∧ cov.IsConvexOpen U) id := by
  refine ⟨fun W ↦ ⟨fun hW ↦ ?_, fun ⟨U, ⟨hpU, hU⟩, hUW⟩ ↦
    mem_of_superset (hU.isOpen.mem_nhds hpU) hUW⟩⟩
  obtain ⟨U, hUW, hpU, hU⟩ := cov.exists_isConvexOpen_subset hp hW
  exact ⟨U, ⟨hpU, hU⟩, hUW⟩

variable (cov) in
/-- Each component of a finite-dimensional Hausdorff manifold without boundary
carrying a `C¹` affine connection is σ-compact. Repeated exponential images of
countable dense samples have clopen closure, hence cover the starting component
after one more exponential step. -/
lemma isSigmaCompact_connectedComponent [ContMDiffCovariantDerivative cov 1]
    [BoundarylessManifold I M] (p : M) : IsSigmaCompact (connectedComponent p) := by
  let F (x : M) : cov.expDomainAt x → M := fun v ↦ cov.expAt x v
  have hc (x : M) : Continuous (F x) :=
    cov.continuousOn_exp.comp_continuous
      ((FiberBundle.continuous_totalSpaceMk E (TangentSpace I) x).comp continuous_subtype_val)
      fun v ↦ v.property
  have hreach (x : M) : ∃ U ∈ 𝓝 x, ∀ y ∈ U, U ⊆ range (F y) := by
    obtain ⟨U, -, hx, hU⟩ := cov.exists_isConvexOpen_subset
      BoundarylessManifold.isInteriorPoint (univ_mem : univ ∈ 𝓝 x)
    refine ⟨U, hU.isOpen.mem_nhds hx, fun y hy z hz ↦ ?_⟩
    have h : (y, z) ∈ U ×ˢ U := ⟨hy, hz⟩
    exact ⟨⟨(cov.displacement U (y, z)).2, hU.displacement_mem_expDomain h⟩,
      hU.exp_displacement h⟩
  have (x : M) : SecondCountableTopology (TangentSpace I x) :=
    inferInstanceAs (SecondCountableTopology E)
  have (x : M) : LocallyCompactSpace (TangentSpace I x) :=
    inferInstanceAs (LocallyCompactSpace E)
  choose D hD hd using fun x : M ↦ TopologicalSpace.exists_countable_dense (cov.expDomainAt x)
  let step (A : Set M) := ⋃ x ∈ A, F x '' D x
  let S (n : ℕ) := step^[n] {p}
  let A := ⋃ n, S n
  have hA : A.Countable := by
    apply countable_iUnion
    intro n
    induction n with
    | zero => exact countable_singleton _
    | succ n ih =>
      simp only [S, iterate_succ_apply']
      exact ih.biUnion fun x _ ↦ (hD x).image _
  have hcl : (⋃ y ∈ A, range (F y)) ⊆ closure A := by
    refine iUnion₂_subset fun y hy ↦ ((hc y).range_subset_closure_image_dense (hd y)).trans ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    refine closure_mono fun z hz ↦ mem_iUnion.mpr ⟨n + 1, ?_⟩
    simp only [S, iterate_succ_apply']
    exact mem_iUnion₂.mpr ⟨y, hn, hz⟩
  have hopen : ∀ x ∈ closure A, (⋃ y ∈ A, range (F y)) ∈ 𝓝 x := by
    intro x hx
    obtain ⟨U, hu, hr⟩ := hreach x
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hx U hu
    exact mem_of_superset hu ((hr y hy).trans (fun _ hz ↦ mem_iUnion₂.mpr ⟨y, hy', hz⟩))
  have hclosed : IsClopen (closure A) :=
    ⟨isClosed_closure, isOpen_iff_mem_nhds.mpr fun x hx ↦ mem_of_superset (hopen x hx) hcl⟩
  have hp : p ∈ closure A := subset_closure (mem_iUnion.mpr ⟨0, mem_singleton p⟩)
  have hsub : connectedComponent p ⊆ ⋃ y ∈ A, range (F y) :=
    fun x hx ↦ mem_of_mem_nhds (hopen x (hclosed.connectedComponent_subset hp hx))
  refine IsSigmaCompact.of_isClosed_subset ?_ isClosed_connectedComponent hsub
  refine isSigmaCompact_biUnion hA fun y _ ↦ ?_
  have : LocallyCompactSpace (cov.expDomainAt y) := (cov.isOpen_expDomainAt y).locallyCompactSpace
  exact isSigmaCompact_range (hc y)

variable (cov) in
/-- A `C¹` affine connection makes a finite-dimensional Hausdorff manifold without
boundary paracompact, even with uncountably many components. -/
lemma paracompactSpace [ContMDiffCovariantDerivative cov 1] [BoundarylessManifold I M] :
    ParacompactSpace M :=
  (Manifold.paracompactSpace_iff_isSigmaCompact_connectedComponent I M).2
    cov.isSigmaCompact_connectedComponent

variable (cov) in
/-- In the preconnected case a single component covers the entire manifold. -/
lemma sigmaCompactSpace [ContMDiffCovariantDerivative cov 1] [BoundarylessManifold I M]
    [PreconnectedSpace M] : SigmaCompactSpace M := by
  rcases isEmpty_or_nonempty M with h | ⟨⟨p⟩⟩
  · infer_instance
  rw [← isSigmaCompact_univ_iff, ← PreconnectedSpace.connectedComponent_eq_univ p]
  exact cov.isSigmaCompact_connectedComponent p

end

end Regular

end CovariantDerivative
