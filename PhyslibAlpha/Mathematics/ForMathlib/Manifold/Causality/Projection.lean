/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Cauchy
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Escape

/-!
# Projection onto a Cauchy hypersurface along a timelike flow

Let `v` be a `C¹` vector field on a Hausdorff Banach manifold with corners, tangent to the
boundary and timelike for a cone structure.

## i. Overview

Its maximal integral curves are timelike curves
without endpoints, so each meets a Cauchy hypersurface `S` at exactly one time. Sending a point to
that crossing is a continuous open retraction `π : M → S`, constant along the curves; on the
frontier of a future set (`I⁺(F) ⊆ F`) it is injective with open image (O'Neill, Proposition
14.31). On a preconnected manifold a future set with nonempty compact frontier therefore forces
`S` to be compact, and for the future set `I⁺(A)` of a compact trapped set this is the compactness
step of Penrose's theorem.

**Implementation notes**

O'Neill proves the projection continuous and open by invariance of domain, once `S` is known to be
a topological hypersurface. Here both follow by bracketing: two times of a curve around its
crossing put the curve in `I⁻(S)` and in `I⁺(S)`, open conditions that persist for nearby starting
points because the flow domain is open and the flow continuous on it. The same bracketing, with
`I⁻(x)` outside the closure of a future set `F` and `I⁺(x)` in its interior for `x` on its
frontier, makes the projection of the frontier open. The values of `maximalIntegralCurve` off its
domain are never used.

The projection uses a `C¹` timelike field tangent to the boundary on a Hausdorff Banach
manifold with corners. In `IsCauchyHypersurface.isCompact_of_isFutureTrapped`, the compact
nonempty source `A` need only satisfy `closure (I⁺(A)) ⊆ J⁺(A)` and relative compactness
of `E⁺(A)`. The Cauchy hypersurface supplies chronology.

The examples in `tests/Counterexamples/Projection.lean` are complemented by
`PeanoProjection` (nonuniqueness for continuous fields), `BranchingProjection`
(non-Hausdorff flow), `ProjectionRays` (one ray at a time) and `IncompleteFlow`
(existence of integral curves).

## ii. Key results

* `IsMIntegralCurveOn.contMDiffOn`: integral curves of continuous fields are `C¹`, corners
  included; `IsMIntegralCurveOn.isTimelikeCurveOn`: those of timelike fields are timelike.
* `eq_zero_of_tendsto_maximalIntegralCurve_atTop`, `eq_zero_of_tendsto_maximalIntegralCurve_atBot`:
  an endpoint of a maximal integral curve of a `C¹` field tangent to the boundary is a zero of the
  field; `isFutureInextendibleOn_maximalIntegralCurve`, `isPastInextendibleOn_maximalIntegralCurve`.
* `ConeStructure.IsCauchyHypersurface.isChronological`: a Cauchy hypersurface excludes closed
  timelike curves, for every cone structure.
* `ConeStructure.IsCauchyHypersurface.isAchronal_of_forall_mem`: a Cauchy hypersurface whose
  points end and start inextendible timelike curves, on arbitrary intervals, is achronal.
* `ConeStructure.IsAchronal.mem_chronoPast_iff`, `ConeStructure.IsAchronal.mem_chronoFuture_iff`:
  on a timelike curve, the points before and after its crossing with an achronal set.
* `ConeStructure.isAchronal_frontier`: the frontier of a future set is achronal (O'Neill,
  Corollary 14.27); `ConeStructure.frontier_chronoFuture_subset_horismosFuture`;
  `IsCompact.exists_forall_not_chronoLT`: chronologically minimal points of compact sets.
* `ConeStructure.IsAchronal.continuous_of_forall_mem`: the crossing time is continuous.
* `ConeStructure.IsCauchyHypersurface.exists_projection`: the projection (O'Neill, Proposition
  14.31); `ConeStructure.IsCauchyHypersurface.isPreconnected` and
  `ConeStructure.IsCauchyHypersurface.nonempty_homeomorph` (O'Neill, Corollary 14.32).
* `ConeStructure.IsCauchyHypersurface.nonempty_homeomorph_frontier`,
  `ConeStructure.IsCauchyHypersurface.isCompact_of_isCompact_frontier`: a nonempty compact
  frontier of a future set is homeomorphic to the hypersurface, which is then compact;
  `ConeStructure.IsCauchyHypersurface.isCompact_of_isFutureTrapped`: Penrose's compactness step
  (O'Neill, proof of Theorem 14.61; Minguzzi, Theorem 6.23).

## iii. Table of contents

- A. Integral curves
- B. Future sets
- C. Projection along a timelike flow

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 14: future sets and Corollary 14.27, p. 415; Proposition 14.31 and Corollary 14.32,
  p. 417; Theorem 14.61 and its proof, pp. 436–437.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019), Theorem 6.23,
  p. 179.
* R. Penrose, *Gravitational collapse and space-time singularities*, Phys. Rev. Lett. 14 (1965),
  57–59.
* S. Lang, *Differential and Riemannian Manifolds*, Springer (1995), Chapter IV, §2.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {γ : ℝ → M} {s : Set ℝ}

/-!
## A. Integral curves
-/

/-- An integral curve of a vector field continuous along it is `C¹` on its set of times, corners
included: read in a chart, its derivative is the chart field along it. -/
lemma IsMIntegralCurveOn.contMDiffOn [IsManifold I 1 M] (hγ : IsMIntegralCurveOn γ v s)
    (hv : ContinuousOn (fun t ↦ (T% v) (γ t)) s) : ContMDiffOn 𝓘(ℝ) I 1 γ s := by
  intro t ht
  have hc : ContinuousOn γ s := fun u hu ↦ (hγ u hu).continuousWithinAt
  set e := extChartAt I (γ t)
  set q₀ : TangentBundle I M := ⟨γ t, v (γ t)⟩
  have hF : ContinuousOn (fun u ↦ (extChartAt I.tangent q₀ ((T% v) (γ u))).2)
      (s ∩ γ ⁻¹' e.source) :=
    continuous_snd.comp_continuousOn ((continuousOn_extChartAt q₀).comp
      (hv.mono inter_subset_left) fun u hu ↦ by
        rw [extChartAt_source, TangentBundle.mem_chart_source_iff]
        exact (extChartAt_source I (γ t)).subset hu.2)
  rw [contMDiffWithinAt_iff_target_of_mem_source (mem_chart_source H (γ t)),
    contMDiffWithinAt_iff_contDiffWithinAt, ← zero_add (1 : WithTop ℕ∞),
    contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)]
  refine ⟨hc t ht, s ∩ γ ⁻¹' e.source, by
    rw [insert_eq_of_mem ht]
    exact inter_mem self_mem_nhdsWithin
      ((hc t ht).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds _)), by simp,
    fun u ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (extChartAt I.tangent q₀ ((T% v) (γ u))).2,
    fun u hu ↦ ?_, (contDiffWithinAt_zero (s := s ∩ γ ⁻¹' e.source)
      ⟨ht, mem_extChartAt_source _⟩).2 ⟨univ, univ_mem,
      ((ContinuousLinearMap.smulRightL ℝ ℝ E (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
        hF).mono inter_subset_left⟩⟩
  have hd := (hγ.hasDerivWithinAt_extChartAt hu.1 hu.2).mono
    (inter_subset_left (t := γ ⁻¹' e.source))
  have hx : (extChartAt I (γ t)).symm (extChartAt I (γ t) (γ u)) = γ u :=
    (extChartAt I (γ t)).left_inv hu.2
  rw [VectorField.writtenInExtChartAt_eq_extChartAt_snd] at hd
  beta_reduce at hd
  rw [hx] at hd
  exact hd.hasFDerivWithinAt

/-- An integral curve on an interval of a vector field continuous along it, with velocities in `S`,
is a piecewise cone curve for `S` without breaks. -/
lemma IsMIntegralCurveOn.isPiecewiseConeCurveOn [IsManifold I 1 M]
    {S : ∀ x : M, Set (TangentSpace I x)} (hγ : IsMIntegralCurveOn γ v s) (hs : s.OrdConnected)
    (hv : ContinuousOn (fun t ↦ (T% v) (γ t)) s) (hS : ∀ t ∈ s, v (γ t) ∈ S (γ t)) :
    IsPiecewiseConeCurveOn I 1 S γ s :=
  IsPiecewiseConeCurveOn.of_contMDiffOn hs (hγ.contMDiffOn hv) le_rfl fun c d hcd hsub t htcd ↦ by
    rw [hγ.velocityWithin_eq (hsub htcd) ((uniqueDiffOn_Icc hcd t htcd).mono hsub)]
    exact hS t (hsub htcd)

section Maximal

variable [IsManifold I 1 M] [T2Space M] [CompleteSpace E]

/-- Each slice of the flow domain is open. -/
lemma isOpen_maximalIntegralCurveDomain_of_isTangentToBoundary (hv : CMDiff 1 (T% v))
    (htan : Manifold.IsTangentToBoundary v) (x : M) : IsOpen (maximalIntegralCurveDomain v x) :=
  (isOpen_maximalIntegralCurveDomain hv htan).preimage (continuous_id.prodMk continuous_const)

omit [CompleteSpace E] in
/-- Flowing back from a point of the maximal integral curve through `x` returns to `x`. -/
lemma maximalIntegralCurve_maximalIntegralCurve_neg (hv : CMDiff 1 (T% v)) {x : M} {a : ℝ}
    (ha : a ∈ maximalIntegralCurveDomain v x) :
    -a ∈ maximalIntegralCurveDomain v (maximalIntegralCurve v x a) ∧
      maximalIntegralCurve v (maximalIntegralCurve v x a) (-a) = x := by
  have h0 : -a ∈ maximalIntegralCurveDomain v (maximalIntegralCurve v x a) := by
    rw [(maximalIntegralCurveDomain_maximalIntegralCurve hv ha).1, mem_ofPred_eq, neg_add_cancel]
    exact zero_mem_maximalIntegralCurveDomain v x
  refine ⟨h0, ?_⟩
  rw [(maximalIntegralCurve_add hv ha h0).2, add_neg_cancel, maximalIntegralCurve_zero]

/-- Off the zeros of a `C¹` field tangent to the boundary, the maximal integral curve leaves its
starting point at some small positive time. -/
lemma exists_pos_maximalIntegralCurve_ne (hv : CMDiff 1 (T% v))
    (htan : Manifold.IsTangentToBoundary v) {y : M} (hy : v y ≠ 0) :
    ∃ δ > 0, δ ∈ maximalIntegralCurveDomain v y ∧ maximalIntegralCurve v y δ ≠ y := by
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1
    (isOpen_maximalIntegralCurveDomain_of_isTangentToBoundary hv htan y) 0
    (zero_mem_maximalIntegralCurveDomain v y)
  have hIcc : Icc 0 (ε / 2) ⊆ maximalIntegralCurveDomain v y := fun t ht ↦ hεD (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2])
  by_contra hc
  push Not at hc
  have hconst : ∀ t ∈ Icc 0 (ε / 2), maximalIntegralCurve v y t = y := fun t ht ↦ by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, maximalIntegralCurve_zero]
    · exact hc t h (hIcc ht)
  have hd := ((isMIntegralCurveOn_maximalIntegralCurve hv y).hasDerivWithinAt_extChartAt
    (zero_mem_maximalIntegralCurveDomain v y) (by
      rw [maximalIntegralCurve_zero]; exact mem_extChartAt_source y)).mono hIcc
  have hd' : HasDerivWithinAt (extChartAt I y ∘ maximalIntegralCurve v y) 0 (Icc 0 (ε / 2)) 0 :=
    (hasDerivWithinAt_const 0 _ (extChartAt I y y)).congr (fun t ht ↦ by simp [hconst t ht])
      (by simp)
  have h := (uniqueDiffOn_Icc (half_pos hε) 0 ⟨le_rfl, (half_pos hε).le⟩).eq_deriv _ hd hd'
  rw [maximalIntegralCurve_zero, VectorField.writtenInExtChartAt_extChartAt
    (mem_extChartAt_source y)] at h
  have h2 : tangentCoordChange I y y y (v y : E) = (v y : E) :=
    tangentCoordChange_self (mem_extChartAt_source y)
  exact hy (h2.symm.trans h)

/-- A limit of a maximal integral curve of a `C¹` field tangent to the boundary at the top of its
domain is a zero of the field. Finite and infinite maximal times are treated alike. -/
lemma eq_zero_of_tendsto_maximalIntegralCurve_atTop (hv : CMDiff 1 (T% v))
    (htan : Manifold.IsTangentToBoundary v) {x y : M}
    (h : Tendsto (fun t : maximalIntegralCurveDomain v x ↦ maximalIntegralCurve v x t) atTop
      (𝓝 y)) : v y = 0 := by
  classical
  by_contra hy
  obtain ⟨δ, hδ, hδD, hne⟩ := exists_pos_maximalIntegralCurve_ne hv htan hy
  have hev := eventually_continuousAt_maximalIntegralCurve hv htan (p := (δ, y)) hδD
  have hc : Tendsto (fun z : M ↦ ((δ, z) : ℝ × M)) (𝓝 y) (𝓝 (δ, y)) :=
    (continuous_const.prodMk continuous_id).tendsto y
  have hcont := hev.self_of_nhds.2.tendsto.comp hc
  set D := maximalIntegralCurveDomain v x
  have : Nonempty D := ⟨⟨0, zero_mem_maximalIntegralCurveDomain v x⟩⟩
  have hev' := h.eventually (hc.eventually hev)
  let w : D → D := fun t ↦ if ht : (t : ℝ) + δ ∈ D then ⟨t + δ, ht⟩ else t
  have hw : Tendsto w atTop atTop := tendsto_atTop_mono (fun t ↦ by
    by_cases ht : (t : ℝ) + δ ∈ D
    · simpa [w, ht, ← Subtype.coe_le_coe] using hδ.le
    · simp [w, ht]) tendsto_id
  refine hne (tendsto_nhds_unique ((hcont.comp h).congr' ?_) (h.comp hw))
  filter_upwards [hev'] with t ht
  have hadd := maximalIntegralCurve_add hv t.2 ht.1
  have hmem : (t : ℝ) + δ ∈ D := hadd.1
  simp only [comp_apply, w, hmem, ↓reduceDIte]
  exact hadd.2

/-- A limit of a maximal integral curve of a `C¹` field tangent to the boundary at the bottom of
its domain is a zero of the field. -/
lemma eq_zero_of_tendsto_maximalIntegralCurve_atBot (hv : CMDiff 1 (T% v))
    (htan : Manifold.IsTangentToBoundary v) {x y : M}
    (h : Tendsto (fun t : maximalIntegralCurveDomain v x ↦ maximalIntegralCurve v x t) atBot
      (𝓝 y)) : v y = 0 := by
  have hv' : CMDiff 1 (T% (-v)) := hv.neg_section
  have hD : ∀ t, t ∈ maximalIntegralCurveDomain (-v) x ↔ -t ∈ maximalIntegralCurveDomain v x :=
    fun t ↦ by rw [maximalIntegralCurveDomain_neg, Set.mem_neg]
  have hu : Tendsto (fun t : maximalIntegralCurveDomain (-v) x ↦
      (⟨-t, (hD t).1 t.2⟩ : maximalIntegralCurveDomain v x)) atTop atBot :=
    tendsto_atBot.2 fun b ↦ (eventually_ge_atTop (⟨-b, (hD _).2 (by simp)⟩ :
      maximalIntegralCurveDomain (-v) x)).mono fun t ht ↦ by
        rw [← Subtype.coe_le_coe] at ht ⊢
        simp only at ht ⊢
        linarith
  have h' := eq_zero_of_tendsto_maximalIntegralCurve_atTop hv' htan.neg
    ((h.comp hu).congr fun t ↦ by simp [maximalIntegralCurve_neg hv])
  simpa using h'

/-- The maximal integral curves of a nowhere vanishing `C¹` field tangent to the boundary have no
future endpoint. -/
lemma isFutureInextendibleOn_maximalIntegralCurve (hv : CMDiff 1 (T% v))
    (htan : Manifold.IsTangentToBoundary v) (hz : ∀ x, v x ≠ 0) (x : M) :
    IsFutureInextendibleOn (maximalIntegralCurve v x) (maximalIntegralCurveDomain v x) :=
  fun y _ h ↦ hz y (eq_zero_of_tendsto_maximalIntegralCurve_atTop hv htan h)

/-- The maximal integral curves of a nowhere vanishing `C¹` field tangent to the boundary have no
past endpoint. -/
lemma isPastInextendibleOn_maximalIntegralCurve (hv : CMDiff 1 (T% v))
    (htan : Manifold.IsTangentToBoundary v) (hz : ∀ x, v x ≠ 0) (x : M) :
    IsPastInextendibleOn (maximalIntegralCurve v x) (maximalIntegralCurveDomain v x) :=
  fun y _ h ↦ hz y (eq_zero_of_tendsto_maximalIntegralCurve_atBot hv htan h)

end Maximal

/-- A preconnected set meeting a set and its complement meets its frontier. -/
lemma IsPreconnected.inter_frontier_nonempty {X : Type*} [TopologicalSpace X] {K F : Set X}
    (hK : IsPreconnected K) (h₁ : (K ∩ F).Nonempty) (h₂ : (K \ F).Nonempty) :
    (K ∩ frontier F).Nonempty := by
  by_contra h
  have hcover : K ⊆ interior F ∪ (closure F)ᶜ := fun x hx ↦ by
    by_contra h'
    rw [mem_union, not_or, mem_compl_iff, not_not] at h'
    exact h ⟨x, hx, h'.2, h'.1⟩
  obtain ⟨x, hxK, hxF⟩ := h₁
  obtain ⟨y, hyK, hyF⟩ := h₂
  have hx : x ∈ interior F := (hcover hxK).resolve_right (not_not.2 (subset_closure hxF))
  have hy : y ∈ (closure F)ᶜ := (hcover hyK).resolve_left fun h ↦ hyF (interior_subset h)
  obtain ⟨z, -, hz₁, hz₂⟩ := hK _ _ isOpen_interior isClosed_closure.isOpen_compl hcover
    ⟨x, hxK, hx⟩ ⟨y, hyK, hy⟩
  exact hz₂ (interior_subset_closure hz₁)

namespace Manifold.ConeStructure

variable {C : ConeStructure I M} {S F A : Set M} {a b : ℝ}

section Timelike

variable [IsManifold I 1 M]

/-- An integral curve on an interval of a vector field continuous and timelike along it is a
timelike curve. -/
lemma _root_.IsMIntegralCurveOn.isTimelikeCurveOn (hγ : IsMIntegralCurveOn γ v s)
    (hs : s.OrdConnected) (hv : ContinuousOn (fun t ↦ (T% v) (γ t)) s)
    (ht : ∀ t ∈ s, v (γ t) ∈ C.timelike.cone (γ t)) : C.IsTimelikeCurveOn γ s :=
  hγ.isPiecewiseConeCurveOn hs hv ht

/-- The maximal integral curves of a `C¹` timelike vector field are timelike curves. -/
lemma isTimelikeCurveOn_maximalIntegralCurve [T2Space M] (hv : CMDiff 1 (T% v))
    (ht : ∀ x, v x ∈ C.timelike.cone x) (x : M) :
    C.IsTimelikeCurveOn (maximalIntegralCurve v x) (maximalIntegralCurveDomain v x) :=
  (isMIntegralCurveOn_maximalIntegralCurve hv x).isTimelikeCurveOn
    (ordConnected_maximalIntegralCurveDomain v x) (hv.continuous.comp_continuousOn fun t ht ↦
      (isMIntegralCurveOn_maximalIntegralCurve hv x t ht).continuousWithinAt) fun _ _ ↦ ht _

/-- **Before the crossing.** On a timelike curve, a parameter whose point is in the chronological
past of an achronal set precedes every parameter whose point is in the set. -/
lemma IsAchronal.lt_of_mem_chronoPast (hS : C.IsAchronal S) (hγ : C.IsTimelikeCurveOn γ s)
    (ha : a ∈ s) (hb : b ∈ s) (hpa : γ a ∈ C.chronoPast S) (hbS : γ b ∈ S) : a < b := by
  obtain ⟨q, hq, haq⟩ := hpa
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with hba | rfl
  · exact hS _ hbS q hq ((hγ.chronoLT_of_lt hb ha hba).trans haq)
  · exact hS _ hbS q hq haq

/-- **After the crossing.** On a timelike curve, a parameter whose point is in the chronological
future of an achronal set follows every parameter whose point is in the set. -/
lemma IsAchronal.lt_of_mem_chronoFuture (hS : C.IsAchronal S) (hγ : C.IsTimelikeCurveOn γ s)
    (ha : a ∈ s) (hb : b ∈ s) (haS : γ a ∈ S) (hfb : γ b ∈ C.chronoFuture S) : a < b := by
  obtain ⟨p, hp, hpb⟩ := hfb
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with hba | rfl
  · exact hS p hp _ haS (hpb.trans (hγ.chronoLT_of_lt hb ha hba))
  · exact hS p hp _ haS hpb

/-- On a timelike curve meeting an achronal set at `b`, the points in the chronological past of
the set are those before `b`. -/
lemma IsAchronal.mem_chronoPast_iff (hS : C.IsAchronal S) (hγ : C.IsTimelikeCurveOn γ s)
    (ha : a ∈ s) (hb : b ∈ s) (hbS : γ b ∈ S) : γ a ∈ C.chronoPast S ↔ a < b :=
  ⟨fun h ↦ hS.lt_of_mem_chronoPast hγ ha hb h hbS, fun h ↦ ⟨γ b, hbS, hγ.chronoLT_of_lt ha hb h⟩⟩

/-- On a timelike curve meeting an achronal set at `a`, the points in the chronological future of
the set are those after `a`. -/
lemma IsAchronal.mem_chronoFuture_iff (hS : C.IsAchronal S) (hγ : C.IsTimelikeCurveOn γ s)
    (ha : a ∈ s) (hb : b ∈ s) (haS : γ a ∈ S) : γ b ∈ C.chronoFuture S ↔ a < b :=
  ⟨fun h ↦ hS.lt_of_mem_chronoFuture hγ ha hb haS h, fun h ↦ ⟨γ a, haS, hγ.chronoLT_of_lt ha hb h⟩⟩

/-- A timelike segment on `[0, 1]`, with a past inextendible timelike curve ending at its start
and a future inextendible timelike curve starting at its end, extends to a timelike curve without
endpoints. The rays live on any intervals with last, respectively first, parameter `0`. -/
lemma IsTimelikeCurveOn.exists_inextendible_of_isGreatest_of_isLeast {ρ σ : ℝ → M}
    {s₁ s₂ : Set ℝ} (hγ : C.IsTimelikeCurveOn γ (Icc 0 1)) (hs₁ : IsGreatest s₁ 0)
    (hρ : C.IsTimelikeCurveOn ρ s₁) (hρp : IsPastInextendibleOn ρ s₁) (hρ0 : ρ 0 = γ 0)
    (hs₂ : IsLeast s₂ 0) (hσ : C.IsTimelikeCurveOn σ s₂) (hσf : IsFutureInextendibleOn σ s₂)
    (hσ0 : σ 0 = γ 1) :
    ∃ γ' : ℝ → M, ∃ s : Set ℝ, Icc 0 1 ⊆ s ∧ EqOn γ' γ (Icc 0 1) ∧ C.IsTimelikeCurveOn γ' s ∧
      IsPastInextendibleOn γ' s ∧ IsFutureInextendibleOn γ' s := by
  have h2 : (fun t : ℝ ↦ 1 * t + -1) ⁻¹' s₂ ⊆ Ici 1 := fun t ht ↦ by
    have := hs₂.2 ht
    simp only [mem_Ici]
    linarith
  have h1 : (1 : ℝ) ∈ (fun t : ℝ ↦ 1 * t + -1) ⁻¹' s₂ := by simpa using hs₂.1
  have hc₁ := hγ.piecewise (hσ.comp_mul_add_of_pos one_pos (-1)) Icc_subset_Iic_self h2
    (right_mem_Icc.2 zero_le_one) h1 (by simp [hσ0])
  have h3 : Icc 0 1 ∪ (fun t : ℝ ↦ 1 * t + -1) ⁻¹' s₂ ⊆ Ici 0 :=
    union_subset (fun t ht ↦ ht.1) (h2.trans (Ici_subset_Ici.2 zero_le_one))
  have hc := hρ.piecewise hc₁ (fun t ht ↦ hs₁.2 ht) h3 hs₁.1
    (Or.inl (left_mem_Icc.2 zero_le_one)) (by simp [hρ0])
  refine ⟨(Iic 0).piecewise ρ ((Iic 1).piecewise γ fun t ↦ σ (1 * t + -1)),
    s₁ ∪ (Icc 0 1 ∪ (fun t : ℝ ↦ 1 * t + -1) ⁻¹' s₂),
    subset_union_left.trans subset_union_right, fun t ht ↦ ?_, hc,
    (isPastInextendibleIn_union_iff h3 hs₁.1).2
      (hρp.congr fun t ht ↦ (piecewise_eq_of_mem _ _ _ (hs₁.2 ht)).symm), ?_⟩
  · rcases ht.1.eq_or_lt with h | h
    · simp [← h, hρ0]
    · simp [not_le.2 h, ht.2]
  rw [← union_assoc]
  refine (isFutureInextendibleIn_union_iff (union_subset (fun t (ht : t ∈ s₁) ↦
    (hs₁.2 ht).trans zero_le_one) Icc_subset_Iic_self) h1).2
    (((isFutureInextendibleIn_comp_mul_add_iff one_pos).2 hσf).congr fun t ht ↦ ?_)
  have ht1 : (1 : ℝ) ≤ t := h2 ht
  rcases ht1.eq_or_lt with h | h
  · simp [← h, hσ0]
  · simp [not_le.2 h, not_le.2 (zero_lt_one.trans h)]

/-- A Cauchy hypersurface is achronal when each of its points ends a past inextendible timelike
curve and starts a future inextendible one, on arbitrary intervals. -/
lemma IsCauchyHypersurface.isAchronal_of_forall_mem (hS : C.IsCauchyHypersurface S)
    (hρ : ∀ x ∈ S, ∃ ρ : ℝ → M, ∃ s : Set ℝ, IsGreatest s 0 ∧ C.IsTimelikeCurveOn ρ s ∧
      IsPastInextendibleOn ρ s ∧ ρ 0 = x)
    (hσ : ∀ x ∈ S, ∃ σ : ℝ → M, ∃ s : Set ℝ, IsLeast s 0 ∧ C.IsTimelikeCurveOn σ s ∧
      IsFutureInextendibleOn σ s ∧ σ 0 = x) :
    C.IsAchronal S := by
  rintro p hp q hq ⟨γ, hγ, rfl, rfl⟩
  obtain ⟨ρ, s₁, hs₁, hρ, hρp, hρ0⟩ := hρ _ hp
  obtain ⟨σ, s₂, hs₂, hσ, hσf, hσ0⟩ := hσ _ hq
  obtain ⟨γ', s, hsub, heq, hγ', hp', hf'⟩ :=
    hγ.exists_inextendible_of_isGreatest_of_isLeast hs₁ hρ hρp hρ0 hs₂ hσ hσf hσ0
  obtain ⟨t, -, hu⟩ := hS γ' s hγ' hp' hf'
  have h0 := hu 0 ⟨hsub (left_mem_Icc.2 zero_le_one), by
    rw [heq (left_mem_Icc.2 zero_le_one)]; exact hp⟩
  have h1 := hu 1 ⟨hsub (right_mem_Icc.2 zero_le_one), by
    rw [heq (right_mem_Icc.2 zero_le_one)]; exact hq⟩
  exact zero_ne_one (h0.trans h1.symm)

/-- **A cone structure with a Cauchy hypersurface is chronological**, with no further hypothesis:
repeated periodically, a closed timelike curve is a timelike curve without endpoints that meets the
hypersurface at no parameter or at two. -/
lemma IsCauchyHypersurface.isChronological (hS : C.IsCauchyHypersurface S) :
    C.IsChronological := by
  rintro p ⟨σ, hσ, hσ0, hσ1⟩
  have hpiece : ∀ k : ℤ, C.IsTimelikeCurveOn (fun t ↦ σ (Int.fract t)) (Icc (k : ℝ) (k + 1)) := by
    intro k
    have hpre : (fun t : ℝ ↦ 1 * t + -(k : ℝ)) ⁻¹' Icc 0 1 = Icc (k : ℝ) (k + 1) := by
      ext t
      simp only [mem_preimage, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have h := hσ.comp_mul_add_of_pos one_pos (-(k : ℝ))
    rw [hpre] at h
    refine h.congr fun t ht ↦ ?_
    rcases ht.2.lt_or_eq with h' | h'
    · have hf : Int.fract t = t - k :=
        Int.fract_eq_iff.2 ⟨by linarith [ht.1], by linarith, k, by ring⟩
      dsimp only
      rw [hf, one_mul, sub_eq_add_neg]
    · simp [h', hσ0, hσ1]
  have hn : ∀ (k : ℤ) (n : ℕ),
      C.IsTimelikeCurveOn (fun t ↦ σ (Int.fract t)) (Icc (k : ℝ) (k + n)) := by
    intro k n
    induction n with
    | zero =>
      exact (hpiece k).mono (s' := Icc (k : ℝ) (k + ((0 : ℕ) : ℝ)))
        (Icc_subset_Icc le_rfl (by simp)) ordConnected_Icc
    | succ n ih =>
      have h := hpiece (k + n)
      push_cast at h ⊢
      rw [← add_assoc]
      exact ih.union_Icc h
  have hγ : C.IsTimelikeCurveOn (fun t ↦ σ (Int.fract t)) univ :=
    IsPiecewiseConeCurveOn.of_forall_Icc ordConnected_univ fun a b _ ↦
      (hn ⌊a⌋ ⌈b - ⌊a⌋⌉₊).mono (Icc_subset_Icc (Int.floor_le a) (by
        linarith [Nat.le_ceil (b - ⌊a⌋)])) ordConnected_Icc
  have : T1Space M := I.t1Space M
  obtain ⟨t₁, ht₁, hne⟩ := hσ.isCausalCurveOn.exists_ne zero_lt_one
  have hfr : Int.fract t₁ = t₁ :=
    Int.fract_eq_self.2 ⟨ht₁.1, ht₁.2.lt_of_ne fun h ↦ hne (by rw [h, hσ1, hσ0])⟩
  have hlim : ∀ (u : ℕ → ℤ) (l : Filter (univ : Set ℝ)) (q : M),
      (∀ c : ℝ, Tendsto (fun n ↦ (⟨(u n : ℝ) + c, mem_univ _⟩ : (univ : Set ℝ))) atTop l) →
      ¬ Tendsto (fun t : (univ : Set ℝ) ↦ σ (Int.fract (t : ℝ))) l (𝓝 q) := by
    intro u l q hu h
    have hc : ∀ c : ℝ, σ (Int.fract c) = q := fun c ↦ by
      have h' : Tendsto (fun _ : ℕ ↦ σ (Int.fract c)) atTop (𝓝 q) :=
        (h.comp (hu c)).congr fun n ↦ by simp [Int.fract_intCast_add]
      exact tendsto_const_nhds_iff.1 h'
    have h1 := hc t₁
    have h0 := hc 0
    rw [hfr] at h1
    rw [Int.fract_zero] at h0
    exact hne (h1.trans h0.symm)
  obtain ⟨t, ⟨-, htS⟩, hu⟩ := hS _ univ hγ
    (fun q _ ↦ hlim (fun n ↦ -(n : ℤ)) atBot q fun c ↦ tendsto_atBot.2 fun b ↦
      (tendsto_atBot.1 (tendsto_atBot_add_const_right _ c
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)) (b : ℝ)).mono
        fun n hn ↦ Subtype.coe_le_coe.1 (by simpa using hn))
    (fun q _ ↦ hlim (fun n ↦ (n : ℤ)) atTop q fun c ↦ tendsto_atTop.2 fun b ↦
      (tendsto_atTop.1 (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)
        (b : ℝ)).mono fun n hn ↦ Subtype.coe_le_coe.1 (by simpa using hn))
  have h1 := hu (t + 1) ⟨mem_univ _, by rwa [Int.fract_add_one]⟩
  linarith


/-!
## B. Future sets
-/

/-- The chronological future of a point of the closure of a future set lies in its interior. -/
lemma chronoFuture_subset_interior_of_mem_closure (hF : C.chronoFuture F ⊆ F) {x : M}
    (hx : x ∈ closure F) : C.chronoFuture {x} ⊆ interior F := by
  refine interior_maximal (fun y hy ↦ ?_) (C.isOpen_chronoFuture _)
  obtain ⟨z, hzy, hzF⟩ := mem_closure_iff_nhds.1 hx _ ((C.isOpen_chronoPast {y}).mem_nhds
    (C.mem_chronoPast_singleton.2 (C.mem_chronoFuture_singleton.1 hy)))
  exact hF ⟨z, hzF, C.mem_chronoPast_singleton.1 hzy⟩

/-- The chronological past of a point of the frontier of a future set avoids its closure. -/
lemma chronoPast_subset_compl_closure_of_mem_frontier (hF : C.chronoFuture F ⊆ F) {x : M}
    (hx : x ∈ frontier F) : C.chronoPast {x} ⊆ (closure F)ᶜ := fun _ hy hyF ↦
  hx.2 (chronoFuture_subset_interior_of_mem_closure hF hyF
    (C.mem_chronoFuture_singleton.2 (C.mem_chronoPast_singleton.1 hy)))

/-- The frontier of a future set is achronal (O'Neill, Corollary 14.27). -/
lemma isAchronal_frontier (hF : C.chronoFuture F ⊆ F) : C.IsAchronal (frontier F) :=
  fun _ hx _ hy hxy ↦ hy.2 (chronoFuture_subset_interior_of_mem_closure hF hx.1
    (C.mem_chronoFuture_singleton.2 hxy))

/-- When `J⁺(A)` contains the closure of `I⁺(A)`, the frontier of `I⁺(A)` lies in the future
horismos `E⁺(A)`. -/
lemma frontier_chronoFuture_subset_horismosFuture
    (hJ : closure (C.chronoFuture A) ⊆ C.causalFuture A) :
    frontier (C.chronoFuture A) ⊆ C.horismosFuture A := by
  rw [(C.isOpen_chronoFuture A).frontier_eq]
  exact fun x hx ↦ ⟨hJ hx.1, hx.2⟩

/-- In a chronological cone structure, a nonempty compact set has a point with no chronological
predecessor in the set: finitely many chronological futures of its points cover it otherwise, and
a finite set has a minimal element for the transitive irreflexive relation `≪`. -/
lemma _root_.IsCompact.exists_forall_not_chronoLT (hA : IsCompact A) (hne : A.Nonempty)
    (hc : C.IsChronological) : ∃ a ∈ A, ∀ b ∈ A, ¬ C.ChronoLT b a := by
  by_contra hcon
  push Not at hcon
  have hcov : A ⊆ ⋃ a ∈ A, C.chronoFuture {a} := fun x hx ↦ by
    obtain ⟨a, ha, hax⟩ := hcon x hx
    exact mem_biUnion ha (C.mem_chronoFuture_singleton.2 hax)
  obtain ⟨t, htA, htf, hcov'⟩ :=
    hA.elim_finite_subcover_image (fun a _ ↦ C.isOpen_chronoFuture {a}) hcov
  have : Finite t := htf.to_subtype
  have : IsTrans t fun x y ↦ C.ChronoLT x y := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  have : Std.Irrefl fun x y : t ↦ C.ChronoLT x y := ⟨fun x ↦ hc x⟩
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨b, hbt, -⟩ := mem_iUnion₂.1 (hcov' ha₀)
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl fun x y : t ↦
    C.ChronoLT x y).has_min univ ⟨⟨b, hbt⟩, trivial⟩
  obtain ⟨c, hct, hc'⟩ := mem_iUnion₂.1 (hcov' (htA m.2))
  exact hm ⟨c, hct⟩ trivial (C.mem_chronoFuture_singleton.1 hc')

/-!
## C. Projection along a timelike flow
-/

section Projection

variable [T2Space M] [CompleteSpace E] (hv : CMDiff 1 (T% v))
  (hb : Manifold.IsTangentToBoundary v) (ht : ∀ x, v x ∈ C.timelike.cone x)
include hv hb ht

/-- The maximal integral curve of a `C¹` timelike field tangent to the boundary meets a Cauchy
hypersurface at exactly one time. -/
lemma IsCauchyHypersurface.existsUnique_maximalIntegralCurve (hS : C.IsCauchyHypersurface S)
    (x : M) : ∃! t, t ∈ maximalIntegralCurveDomain v x ∧ maximalIntegralCurve v x t ∈ S := by
  have hz : ∀ y, v y ≠ 0 := fun y h ↦ C.timelike.blunt y (h ▸ ht y)
  exact hS _ _ (isTimelikeCurveOn_maximalIntegralCurve hv ht x)
    (isPastInextendibleOn_maximalIntegralCurve hv hb hz x)
    (isFutureInextendibleOn_maximalIntegralCurve hv hb hz x)

/-- A Cauchy hypersurface is achronal when a `C¹` timelike field tangent to the boundary exists:
its maximal integral curves are the rays of `IsCauchyHypersurface.isAchronal_of_forall_mem`. -/
lemma IsCauchyHypersurface.isAchronal_of_isTangentToBoundary
    (hS : C.IsCauchyHypersurface S) : C.IsAchronal S := by
  have hz : ∀ y, v y ≠ 0 := fun y h ↦ C.timelike.blunt y (h ▸ ht y)
  have h0 : ∀ x, (0 : ℝ) ∈ maximalIntegralCurveDomain v x :=
    zero_mem_maximalIntegralCurveDomain v
  refine hS.isAchronal_of_forall_mem (fun x _ ↦ ⟨maximalIntegralCurve v x,
    maximalIntegralCurveDomain v x ∩ Iic 0, ⟨⟨h0 x, mem_Iic.2 le_rfl⟩, fun _ h ↦ h.2⟩,
    (isTimelikeCurveOn_maximalIntegralCurve hv ht x).mono inter_subset_left
      ((ordConnected_maximalIntegralCurveDomain v x).inter ordConnected_Iic),
    (isPastInextendibleIn_inter_Iic (h0 x)).2
      (isPastInextendibleOn_maximalIntegralCurve hv hb hz x),
    maximalIntegralCurve_zero v x⟩) fun x _ ↦ ⟨maximalIntegralCurve v x,
    maximalIntegralCurveDomain v x ∩ Ici 0, ⟨⟨h0 x, mem_Ici.2 le_rfl⟩, fun _ h ↦ h.2⟩,
    (isTimelikeCurveOn_maximalIntegralCurve hv ht x).mono inter_subset_left
      ((ordConnected_maximalIntegralCurveDomain v x).inter ordConnected_Ici),
    (isFutureInextendibleIn_inter_Ici (h0 x)).2
      (isFutureInextendibleOn_maximalIntegralCurve hv hb hz x),
    maximalIntegralCurve_zero v x⟩

/-- **Bracketing.** If every maximal integral curve of a `C¹` timelike field tangent to the
boundary meets an achronal set, the time at which it does depends continuously on the starting
point: two times bracketing the crossing put the curve in the chronological past and future of the
set, open conditions that persist nearby. No invariance of domain is used. -/
lemma IsAchronal.continuous_of_forall_mem (hA : C.IsAchronal S) {τ : M → ℝ}
    (hτ : ∀ x, τ x ∈ maximalIntegralCurveDomain v x ∧ maximalIntegralCurve v x (τ x) ∈ S) :
    Continuous τ := by
  have hγ := isTimelikeCurveOn_maximalIntegralCurve hv ht (C := C)
  refine continuous_iff_continuousAt.2 fun x ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb' ↦ ?_⟩
    <;> obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (isOpen_maximalIntegralCurveDomain_of_isTangentToBoundary hv hb x) _ (hτ x).1
  · have hD : max a (τ x - ε / 2) ∈ maximalIntegralCurveDomain v x := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right a (τ x - ε / 2), max_lt ha (by linarith :
        τ x - ε / 2 < τ x)])
    have hlt : max a (τ x - ε / 2) < τ x := max_lt ha (by linarith)
    filter_upwards [eventually_mem_maximalIntegralCurveDomain_and_mem hv hb hD
      (C.isOpen_chronoPast S) ⟨_, (hτ x).2, (hγ x).chronoLT_of_lt hD (hτ x).1 hlt⟩] with z hz
    exact (le_max_left _ _).trans_lt (hA.lt_of_mem_chronoPast (hγ z) hz.1 (hτ z).1 hz.2 (hτ z).2)
  · have hD : min b (τ x + ε / 2) ∈ maximalIntegralCurveDomain v x := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right b (τ x + ε / 2), lt_min hb' (by linarith :
        τ x < τ x + ε / 2)])
    have hlt : τ x < min b (τ x + ε / 2) := lt_min hb' (by linarith)
    filter_upwards [eventually_mem_maximalIntegralCurveDomain_and_mem hv hb hD
      (C.isOpen_chronoFuture S) ⟨_, (hτ x).2, (hγ x).chronoLT_of_lt (hτ x).1 hD hlt⟩] with z hz
    exact (hA.lt_of_mem_chronoFuture (hγ z) (hτ z).1 hz.1 (hτ z).2 hz.2).trans_le
      (min_le_left _ _)

/-- **Projection onto a Cauchy hypersurface** along the maximal integral curves of a `C¹` timelike
field tangent to the boundary (O'Neill, Proposition 14.31 and its proof). The retraction `π`, which
sends `x` to the point where its curve meets `S`, is continuous and open and constant along the
curves; it is injective on every achronal set, and the frontier of every future set has open
image. Bracketing replaces invariance of domain, and the field need not be complete. -/
lemma IsCauchyHypersurface.exists_projection (hS : C.IsCauchyHypersurface S) :
    ∃ π : C(M, S), IsOpenMap π ∧ (∀ y : S, π y = y) ∧
      (∀ x, ∃ t ∈ maximalIntegralCurveDomain v x, maximalIntegralCurve v x t = π x) ∧
      (∀ x, ∀ t ∈ maximalIntegralCurveDomain v x, π (maximalIntegralCurve v x t) = π x) ∧
      (∀ A : Set M, C.IsAchronal A → InjOn π A) ∧
      ∀ F : Set M, C.chronoFuture F ⊆ F → IsOpen (π '' frontier F) := by
  choose τ hτ hτu using hS.existsUnique_maximalIntegralCurve hv hb ht
  have hγ := isTimelikeCurveOn_maximalIntegralCurve hv ht (C := C)
  have hτc : Continuous τ :=
    (hS.isAchronal_of_isTangentToBoundary hv hb ht).continuous_of_forall_mem hv hb ht hτ
  have hπc : Continuous fun x ↦ maximalIntegralCurve v x (τ x) :=
    (continuousOn_maximalIntegralCurve hv hb).comp_continuous (hτc.prodMk continuous_id)
      fun x ↦ (hτ x).1
  let π : C(M, S) := ⟨fun x ↦ ⟨_, (hτ x).2⟩, hπc.subtype_mk _⟩
  have hπ : ∀ x, (π x : M) = maximalIntegralCurve v x (τ x) := fun _ ↦ rfl
  have hfix : ∀ y : S, π y = y := fun y ↦ Subtype.ext (by
    rw [hπ, ← hτu y 0 ⟨zero_mem_maximalIntegralCurveDomain v y, by
      rw [maximalIntegralCurve_zero]; exact y.2⟩, maximalIntegralCurve_zero])
  have horb : ∀ x, ∀ t ∈ maximalIntegralCurveDomain v x,
      π (maximalIntegralCurve v x t) = π x := fun x t htD ↦ by
    obtain ⟨hD, hΦ⟩ := maximalIntegralCurveDomain_maximalIntegralCurve hv htD
    have hmem : τ x - t ∈ maximalIntegralCurveDomain v (maximalIntegralCurve v x t) := by
      rw [hD, mem_ofPred_eq, sub_add_cancel]
      exact (hτ x).1
    have heq : maximalIntegralCurve v (maximalIntegralCurve v x t) (τ x - t) =
        maximalIntegralCurve v x (τ x) := by rw [hΦ _ hmem, sub_add_cancel]
    refine Subtype.ext ?_
    rw [hπ, hπ, ← hτu _ _ ⟨hmem, heq ▸ (hτ x).2⟩, heq]
  have hback : ∀ x, -τ x ∈ maximalIntegralCurveDomain v (π x) ∧
      maximalIntegralCurve v (π x) (-τ x) = x := fun x ↦
    maximalIntegralCurve_maximalIntegralCurve_neg hv (hτ x).1
  refine ⟨π, fun U hU ↦ isOpen_iff_mem_nhds.2 ?_, hfix, fun x ↦ ⟨τ x, (hτ x).1, rfl⟩, horb,
    fun A hA x hx x' hx' hxx' ↦ ?_, fun F hF ↦ isOpen_iff_mem_nhds.2 ?_⟩
  · rintro _ ⟨x, hxU, rfl⟩
    have hev := (continuous_subtype_val.tendsto (π x)).eventually
      (eventually_mem_maximalIntegralCurveDomain_and_mem hv hb (hback x).1 hU (by
        rw [(hback x).2]; exact hxU))
    filter_upwards [hev] with z hz
    exact ⟨_, hz.2, (horb z (-τ x) hz.1).trans (hfix z)⟩
  · have h1 := hback x
    have h2 := hback x'
    rw [← hxx'] at h2
    rcases lt_trichotomy (-τ x) (-τ x') with hlt | heq | hgt
    · exact absurd ((hγ (π x)).chronoLT_of_lt h1.1 h2.1 hlt) (by
        rw [h1.2, h2.2]; exact hA _ hx _ hx')
    · rw [← h1.2, ← h2.2, heq]
    · exact absurd ((hγ (π x)).chronoLT_of_lt h2.1 h1.1 hgt) (by
        rw [h1.2, h2.2]; exact hA _ hx' _ hx)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hD0, hx0⟩ := hback x
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (isOpen_maximalIntegralCurveDomain_of_isTangentToBoundary hv hb (π x)) _ hD0
    have hmem : ∀ c, |c| < ε → -τ x + c ∈ maximalIntegralCurveDomain v (π x) := fun c hc ↦
      hball (by rwa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left])
    have ha := hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
    have hb' := hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
    have hpast : maximalIntegralCurve v (π x) (-τ x + -(ε / 2)) ∈ (closure F)ᶜ :=
      chronoPast_subset_compl_closure_of_mem_frontier hF hx (C.mem_chronoPast_singleton.2 (by
        have h := (hγ (π x)).chronoLT_of_lt ha hD0 (by linarith)
        rwa [hx0] at h))
    have hfut : maximalIntegralCurve v (π x) (-τ x + ε / 2) ∈ interior F :=
      chronoFuture_subset_interior_of_mem_closure hF hx.1 (C.mem_chronoFuture_singleton.2 (by
        have h := (hγ (π x)).chronoLT_of_lt hD0 hb' (by linarith)
        rwa [hx0] at h))
    have hev := (continuous_subtype_val.tendsto (π x)).eventually
      ((eventually_mem_maximalIntegralCurveDomain_and_mem hv hb ha
        isClosed_closure.isOpen_compl hpast).and
      (eventually_mem_maximalIntegralCurveDomain_and_mem hv hb hb' isOpen_interior hfut))
    filter_upwards [hev] with z ⟨⟨haz, hza⟩, hbz, hzb⟩
    have hsub := (ordConnected_maximalIntegralCurveDomain v z).out haz hbz
    obtain ⟨_, ⟨u, hu, rfl⟩, hw⟩ := (isPreconnected_Icc.image _
      ((hγ z).continuousOn.mono hsub)).inter_frontier_nonempty
      ⟨_, mem_image_of_mem _ (right_mem_Icc.2 (by linarith)), interior_subset hzb⟩
      ⟨_, mem_image_of_mem _ (left_mem_Icc.2 (by linarith)), fun h ↦ hza (subset_closure h)⟩
    exact ⟨_, hw, (horb z u (hsub hu)).trans (hfix z)⟩

/-- A Cauchy hypersurface of a preconnected manifold with a `C¹` timelike field tangent to the
boundary is preconnected: it is the image of the projection (O'Neill, Proposition 14.31). -/
lemma IsCauchyHypersurface.isPreconnected [PreconnectedSpace M]
    (hS : C.IsCauchyHypersurface S) : IsPreconnected S := by
  obtain ⟨π, -, hfix, -⟩ := hS.exists_projection hv hb ht
  have hrange : range (fun x ↦ (π x : M)) = S := Subset.antisymm
    (range_subset_iff.2 fun x ↦ (π x).2) fun y hy ↦ ⟨y, congrArg Subtype.val (hfix ⟨y, hy⟩)⟩
  rw [← hrange, ← image_univ]
  exact isPreconnected_univ.image _ (continuous_subtype_val.comp π.continuous).continuousOn

/-- **Any two Cauchy hypersurfaces are homeomorphic** (O'Neill, Corollary 14.32), given a `C¹`
timelike field tangent to the boundary: the projections onto each, restricted to the other, are
mutually inverse. -/
lemma IsCauchyHypersurface.nonempty_homeomorph (hS : C.IsCauchyHypersurface S) {T : Set M}
    (hT : C.IsCauchyHypersurface T) : Nonempty (S ≃ₜ T) := by
  obtain ⟨π, -, hπ, hπc, hπo, -⟩ := hS.exists_projection hv hb ht
  obtain ⟨ρ, -, hρ, hρc, hρo, -⟩ := hT.exists_projection hv hb ht
  have h1 : ∀ y : S, π (ρ y) = y := fun y ↦ by
    obtain ⟨t, htD, hty⟩ := hρc y
    rw [← hty, hπo y t htD, hπ y]
  have h2 : ∀ z : T, ρ (π z) = z := fun z ↦ by
    obtain ⟨t, htD, htz⟩ := hπc z
    rw [← htz, hρo z t htD, hρ z]
  exact ⟨⟨⟨fun y ↦ ρ y, fun z ↦ π z, h1, h2⟩, ρ.continuous.comp continuous_subtype_val,
    π.continuous.comp continuous_subtype_val⟩⟩

/-- **The compact-frontier theorem.** On a preconnected manifold with a `C¹` timelike field
tangent to the boundary, the projection onto a Cauchy hypersurface restricts to a homeomorphism
from the frontier of any future set, if that frontier is nonempty and compact: its image is open,
compact and nonempty, hence all of the hypersurface (O'Neill, proof of Theorem 14.61). -/
lemma IsCauchyHypersurface.nonempty_homeomorph_frontier [PreconnectedSpace M]
    (hS : C.IsCauchyHypersurface S) (hF : C.chronoFuture F ⊆ F) (hne : (frontier F).Nonempty)
    (hk : IsCompact (frontier F)) : Nonempty (frontier F ≃ₜ S) := by
  obtain ⟨π, -, -, -, -, hinj, hfront⟩ := hS.exists_projection hv hb ht
  have : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.1 (hS.isPreconnected hv hb ht)
  have huniv := IsClopen.eq_univ ⟨(hk.image π.continuous).isClosed, hfront F hF⟩ (hne.image π)
  have : CompactSpace (frontier F) := isCompact_iff_compactSpace.1 hk
  have hbij : Bijective fun x : frontier F ↦ π x :=
    ⟨fun x y h ↦ Subtype.ext (hinj _ (isAchronal_frontier hF) x.2 y.2 h), fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := huniv.symm ▸ mem_univ y
      exact ⟨⟨x, hx⟩, hxy⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    (π.continuous.comp continuous_subtype_val)⟩

/-- **The compact-frontier contradiction.** On a preconnected manifold with a `C¹` timelike field
tangent to the boundary, a Cauchy hypersurface is compact as soon as some future set has a
nonempty compact frontier. -/
lemma IsCauchyHypersurface.isCompact_of_isCompact_frontier [PreconnectedSpace M]
    (hS : C.IsCauchyHypersurface S) (hF : C.chronoFuture F ⊆ F) (hne : (frontier F).Nonempty)
    (hk : IsCompact (frontier F)) : IsCompact S := by
  obtain ⟨e⟩ := hS.nonempty_homeomorph_frontier hv hb ht hF hne hk
  have : CompactSpace (frontier F) := isCompact_iff_compactSpace.1 hk
  exact isCompact_iff_compactSpace.2 e.compactSpace

/-- The projection of a compact future boundary covers the part of a Cauchy
hypersurface in every ambient component that meets the boundary. This part is
compact even if the full Cauchy hypersurface has other, noncompact components. -/
lemma IsCauchyHypersurface.isCompact_inter_connectedComponent_of_isCompact_frontier
    (hS : C.IsCauchyHypersurface S) (hF : C.chronoFuture F ⊆ F) {x : M}
    (hne : (connectedComponent x ∩ frontier F).Nonempty) (hk : IsCompact (frontier F)) :
    IsCompact (S ∩ connectedComponent x) := by
  obtain ⟨π, -, hfix, -, -, -, ho⟩ := hS.exists_projection hv hb ht
  have hc := hk.image π.continuous
  have hcl : IsClopen (π '' frontier F) := ⟨hc.isClosed, ho F hF⟩
  obtain ⟨a, ha, haf⟩ := hne
  have hsub : connectedComponent x ⊆ π ⁻¹' (π '' frontier F) :=
    isPreconnected_connectedComponent.subset_isClopen (hcl.preimage π.continuous)
      ⟨a, ha, mem_image_of_mem π haf⟩
  have he : S ∩ connectedComponent x =
      Subtype.val '' (π '' frontier F) ∩ connectedComponent x := by
    ext y
    constructor
    · rintro ⟨hy, hyx⟩
      refine ⟨⟨⟨y, hy⟩, ?_, rfl⟩, hyx⟩
      rw [← hfix ⟨y, hy⟩]
      exact hsub hyx
    · rintro ⟨⟨z, -, rfl⟩, hz⟩
      exact ⟨z.2, hz⟩
  rw [he]
  exact (hc.image continuous_subtype_val).inter_right isClosed_connectedComponent

/-- A compact source with relatively compact future horismos forces compact
Cauchy slices in every connected component that it meets. In each such
component a chronological minimum of the source lies outside its open future,
and the timelike flow supplies an event inside that future. -/
lemma IsCauchyHypersurface.isCompact_inter_connectedComponent_of_isFutureTrapped
    (hS : C.IsCauchyHypersurface S) {x : M} (hx : x ∈ A) (hA : IsCompact A)
    (hJ : closure (C.chronoFuture A) ⊆ C.causalFuture A)
    (hE : IsCompact (closure (C.horismosFuture A))) :
    IsCompact (S ∩ connectedComponent x) := by
  refine hS.isCompact_inter_connectedComponent_of_isCompact_frontier hv hb ht
    (C.chronoFuture_chronoFuture A).subset
    (isPreconnected_connectedComponent.inter_frontier_nonempty ?_ ?_)
    (hE.of_isClosed_subset isClosed_frontier
      ((frontier_chronoFuture_subset_horismosFuture hJ).trans subset_closure))
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (isOpen_maximalIntegralCurveDomain_of_isTangentToBoundary hv hb x) 0
      (zero_mem_maximalIntegralCurveDomain v x)
    have hD : ε / 2 ∈ maximalIntegralCurveDomain v x := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    have h := (isTimelikeCurveOn_maximalIntegralCurve hv ht (C := C) x).chronoLT_of_lt
      (zero_mem_maximalIntegralCurveDomain v x) hD (half_pos hε)
    rw [maximalIntegralCurve_zero] at h
    exact ⟨_, h.causalLE.connectedComponent_eq.symm ▸ mem_connectedComponent, x, hx, h⟩
  · obtain ⟨a, ha, hmin⟩ := (hA.inter_right isClosed_connectedComponent).exists_forall_not_chronoLT
      ⟨x, hx, mem_connectedComponent⟩ hS.isChronological
    refine ⟨a, ha.2, ?_⟩
    rintro ⟨b, hb, hba⟩
    refine hmin b ⟨hb, ?_⟩ hba
    rw [connectedComponent_eq ha.2, ← hba.causalLE.connectedComponent_eq]
    exact mem_connectedComponent

/-- **Penrose's compactness step** (Penrose 1965; Minguzzi, Living Review, Theorem 6.23): on a
preconnected manifold with a `C¹` timelike field tangent to the boundary, a Cauchy hypersurface is
compact if a nonempty compact set `A` has relatively compact future horismos `E⁺(A)` and `J⁺(A)`
contains the closure of `I⁺(A)` (as when `J⁺(A)` is closed). The frontier of the future set
`I⁺(A)` lies in `E⁺(A)`, and is nonempty because Cauchy hypersurfaces exclude closed timelike
curves. No causality, plainness or global hyperbolicity is assumed. -/
lemma IsCauchyHypersurface.isCompact_of_isFutureTrapped [PreconnectedSpace M]
    (hS : C.IsCauchyHypersurface S) (hne : A.Nonempty) (hA : IsCompact A)
    (hJ : closure (C.chronoFuture A) ⊆ C.causalFuture A)
    (hE : IsCompact (closure (C.horismosFuture A))) : IsCompact S := by
  obtain ⟨x, hx⟩ := hne
  simpa only [PreconnectedSpace.connectedComponent_eq_univ, inter_univ] using
    hS.isCompact_inter_connectedComponent_of_isFutureTrapped hv hb ht hx hA hJ hE

end Projection

end Timelike

end Manifold.ConeStructure

end
