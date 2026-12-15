/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.LocalFlow
public import Mathlib.Analysis.ODE.ExistUnique
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.Viability
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Equiv
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Maximal integral curves

Integral curves of a `C¹` vector field `v` on a Hausdorff manifold with corners are unique on
every interval of times, whether or not they meet the boundary
(`isMIntegralCurveOn_eqOn_of_contMDiffAt`): read in a chart, the field is Lipschitz within the
convex model range, and Grönwall's inequality applies to curves that stay in it. Gluing the
integral curves through `x` gives the *maximal integral curve* `maximalIntegralCurve v x`, defined
on the union `maximalIntegralCurveDomain v x` of their intervals (Lang IV §2). The intervals may
be closed, so a curve may run into the boundary of `M`. As a function of `(t, x)` it is the
maximal flow, with the group law `maximalIntegralCurve_add`; for a complete field
(`IsMComplete`) it is Mathlib's `Flow ℝ M` (`IsMComplete.toFlow`).

## i. Overview

A field is *tangent to the boundary* (`Manifold.IsTangentToBoundary`) when `±v` lie in the positive
tangent cone of the model range. For such a `C¹` field on a Banach manifold with corners the flow
domain `{(t, x) | t ∈ maximalIntegralCurveDomain v x}` is open and the flow is continuous on it
(`isOpen_maximalIntegralCurveDomain`, `continuousOn_maximalIntegralCurve`), and a compactly
supported field is complete (`isMComplete_of_hasCompactSupport`); tangency is forced by
completeness (`Manifold.isTangentToBoundary_of_isMComplete`). The flow of a `C^n` field
(`1 ≤ n ≤ ∞`) is `C^n` near every point of its domain whose orbit stays in the interior of `M`
(`eventually_contMDiffAt_maximalIntegralCurve`), hence on its whole domain on a manifold without
boundary (`contMDiffOn_maximalIntegralCurve`).

* `maximalIntegralCurveDomain v x`, `maximalIntegralCurve v x`: the maximal integral curve of `v`
  through `x` at time `0`, and its interval of times.
* `IsMComplete v`: every maximal integral curve is defined for all time.
* `Manifold.IsTangentToBoundary v`: `±v` point into the model range at every point.

**Implementation notes**

Uniqueness beats Mathlib's `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff`, which asks the curves to
stay in the interior of `M`, by allowing the boundary and corners. At a boundary point the local
flow comes from the invariance of the convex model range under the chart field
(`exists_continuousOn_forall_mem_hasDerivAt_of_mem_posTangentConeAt`). The positive tangent cone
is forced: the symmetric cone `tangentConeAt ℝ` of `[0, ∞)` at `0` is all of `ℝ`. `C^n`
dependence at the boundary needs a `C^n` extension of the chart field across the model range,
which is not proved here.

## ii. Key results

* `isMIntegralCurveOn_eqOn_of_contMDiffAt`: uniqueness of integral curves on intervals, corners
  allowed.
* `isMIntegralCurveOn_maximalIntegralCurve`, `eqOn_maximalIntegralCurve`: the maximal integral
  curve is an integral curve on its whole domain, and every integral curve through `x` on an
  interval of times containing `0` is a restriction of it (Lang IV §2, Theorem 2.1).
* `maximalIntegralCurve_add`: the group law (Lang IV §2, Theorem 2.2).
* `maximalIntegralCurve_smul`, `maximalIntegralCurve_neg`, `IsMComplete.smul`: rescaling the field
  rescales time.
* `isOpen_maximalIntegralCurveDomain`, `continuousOn_maximalIntegralCurve`: the flow domain is open
  and the flow is continuous on it, corners allowed (Lang IV §2, Theorem 2.6).
* `eventually_contMDiffAt_maximalIntegralCurve`, `contMDiffOn_maximalIntegralCurve`: the flow of
  a `C^n` field is `C^n` near the points of its domain whose orbit is interior, and on its whole
  domain without boundary (Lang IV §2, Theorem 2.6).
* `isMComplete_of_hasCompactSupport`: completeness of compactly supported fields (Lang IV §2,
  Corollary 2.4, with compact support in place of a compact manifold).
* `Manifold.IsTangentToBoundary.add`, `Manifold.IsTangentToBoundary.smul`,
  `Manifold.isTangentToBoundary_iff_writtenInExtChartAt`: the fields tangent to the boundary form a
  convex cone, and tangency may be read in the preferred chart at any point.

## iii. Table of contents

- A. Maximal integral curves
- B. Uniqueness, boundary and corners included
- C. Gluing integral curves
- D. The maximal integral curve
- E. Tangency to the boundary
- F. Smoothness of the flow along orbits in the interior
- G. Boundary and corners: openness of the flow domain and continuity of the flow
- H. Completeness of compactly supported fields

## iv. References

* Serge Lang, *Differential and Riemannian Manifolds*, Springer (1995), Chapter IV, §2.
* [J. M. Lee, *Introduction to Smooth Manifolds*][lee2012], Theorem 9.12.
-/

/-!
## A. Maximal integral curves
-/

@[expose] public noncomputable section

open Set Function Filter Metric
open scoped Manifold Topology ContDiff

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {γ γ' : ℝ → M} {s : Set ℝ} {t₀ : ℝ}

/-- Every curve is an integral curve of every field on a single time. -/
lemma isMIntegralCurveOn_singleton (γ : ℝ → M) (t : ℝ) : IsMIntegralCurveOn γ v {t} := by
  rintro _ rfl
  exact ⟨continuousWithinAt_singleton, by simp [mfld_simps]⟩

/-!
## B. Uniqueness, boundary and corners included
-/

section Uniqueness

variable [IsManifold I 1 M]

/-- Two integral curves of a field `C¹` at `γ t₀`, agreeing at `t₀`, agree near `t₀` within any
order-connected set of times containing `t₀`, boundary and corners included: in the chart at
`γ t₀` the field is Lipschitz within the convex model range, and Grönwall's inequality applies. -/
lemma isMIntegralCurveOn_eventuallyEq_of_contMDiffAt (hs : s.OrdConnected) (ht₀ : t₀ ∈ s)
    (hv : CMDiffAt 1 (T% v) (γ t₀)) (hγ : IsMIntegralCurveOn γ v s)
    (hγ' : IsMIntegralCurveOn γ' v s) (h : γ t₀ = γ' t₀) : γ =ᶠ[𝓝[s] t₀] γ' := by
  set p := γ t₀ with hp
  set c := extChartAt I p with hc
  set f := VectorField.writtenInExtChartAt I p v with hf
  obtain ⟨K, W, hW, hlip⟩ :=
    (VectorField.contDiffWithinAt_writtenInExtChartAt hv).exists_lipschitzOnWith I.convex_range
  -- near `t₀` within `s`, each curve stays in the chart and solves the chart equation in `W`
  have hsol {g : ℝ → M} (hg : IsMIntegralCurveOn g v s) (hg0 : g t₀ = p) :
      ∀ᶠ t in 𝓝[s] t₀, g t ∈ c.source ∧
        HasDerivWithinAt (c ∘ g) (f ((c ∘ g) t)) s t ∧ (c ∘ g) t ∈ W := by
    have hcont : ContinuousWithinAt g s t₀ := hg.continuousWithinAt ht₀
    have hsrc : ∀ᶠ t in 𝓝[s] t₀, g t ∈ c.source :=
      hcont.eventually_mem (hg0 ▸ extChartAt_source_mem_nhds p)
    have htend : Tendsto (c ∘ g) (𝓝[s] t₀) (𝓝[range I] (c p)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hsrc.mono fun t ht ↦
        extChartAt_target_subset_range p (c.map_source ht)⟩
      have h1 : ContinuousAt c (g t₀) := hg0 ▸ continuousAt_extChartAt p
      exact hg0 ▸ (h1.comp_continuousWithinAt hcont).tendsto
    filter_upwards [hsrc, htend hW, self_mem_nhdsWithin] with t ht htW hts
    refine ⟨ht, ?_, htW⟩
    have hd := hg.hasDerivWithinAt (t₀ := t₀) hts (hg0 ▸ ht)
    rw [hg0] at hd
    rwa [comp_apply, hf, VectorField.writtenInExtChartAt_extChartAt ht]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hsol hγ rfl).and (hsol hγ' h.symm))
  refine Metric.mem_nhdsWithin_iff.2 ⟨δ, hδ, fun τ ⟨hτ, hτs⟩ ↦ ?_⟩
  -- the times between `t₀` and `τ` are in `s` and in the ball
  have hmem {t : ℝ} (ht : t ∈ uIcc t₀ τ) : dist t t₀ < δ ∧ t ∈ s := by
    refine ⟨lt_of_le_of_lt ?_ (Metric.mem_ball.1 hτ), hs.uIcc_subset ht₀ hτs ht⟩
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_sub_left_of_mem_uIcc ht
  have hgood {t : ℝ} (ht : t ∈ uIcc t₀ τ) := hball ⟨Metric.mem_ball.2 (hmem ht).1, (hmem ht).2⟩
  have hcomp : c (γ τ) = c (γ' τ) := by
    rcases le_total t₀ τ with hle | hle
    · have hsub : Icc t₀ τ ⊆ uIcc t₀ τ := Icc_subset_uIcc
      have hsub' {t : ℝ} (ht : t ∈ Ico t₀ τ) : Icc t τ ⊆ s := fun z hz ↦
        (hmem (hsub ⟨ht.1.trans hz.1, hz.2⟩)).2
      refine ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ f) (s := fun _ ↦ W)
        (fun _ _ ↦ hlip) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ (hgood (hsub
        (Ico_subset_Icc_self ht))).1.2.2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        (fun t ht ↦ (hgood (hsub (Ico_subset_Icc_self ht))).2.2.2) (congrArg c h)
        ⟨hle, le_rfl⟩
      · exact (hgood (hsub ht)).1.2.1.continuousWithinAt.mono fun z hz ↦ (hmem (hsub hz)).2
      · exact ((hgood (hsub (Ico_subset_Icc_self ht))).1.2.1.mono (hsub' ht)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE ht.2)
      · exact (hgood (hsub ht)).2.2.1.continuousWithinAt.mono fun z hz ↦ (hmem (hsub hz)).2
      · exact ((hgood (hsub (Ico_subset_Icc_self ht))).2.2.1.mono (hsub' ht)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE ht.2)
    · have hsub : Icc τ t₀ ⊆ uIcc t₀ τ := Icc_subset_uIcc'
      have hsub' {t : ℝ} (ht : t ∈ Ioc τ t₀) : Icc τ t ⊆ s := fun z hz ↦
        (hmem (hsub ⟨hz.1, hz.2.trans ht.2⟩)).2
      refine ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ f) (s := fun _ ↦ W)
        (fun _ _ ↦ hlip) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ (hgood (hsub
        (Ioc_subset_Icc_self ht))).1.2.2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        (fun t ht ↦ (hgood (hsub (Ioc_subset_Icc_self ht))).2.2.2) (congrArg c h)
        ⟨le_rfl, hle⟩
      · exact (hgood (hsub ht)).1.2.1.continuousWithinAt.mono fun z hz ↦ (hmem (hsub hz)).2
      · exact ((hgood (hsub (Ioc_subset_Icc_self ht))).1.2.1.mono (hsub' ht)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE ht.1)
      · exact (hgood (hsub ht)).2.2.1.continuousWithinAt.mono fun z hz ↦ (hmem (hsub hz)).2
      · exact ((hgood (hsub (Ioc_subset_Icc_self ht))).2.2.1.mono (hsub' ht)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE ht.1)
  have hτ' := hgood (right_mem_uIcc (a := t₀) (b := τ))
  exact c.injOn hτ'.1.1 hτ'.2.1 hcomp

/-- **Uniqueness of integral curves**, boundary and corners included: two integral curves of a
field `C¹` along the first, on a preconnected set of times, agreeing at one time, agree on the whole
set. Beats Mathlib's `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff` (curves in the interior of `M`, open
intervals) by allowing the boundary and any interval. -/
lemma isMIntegralCurveOn_eqOn_of_contMDiffAt [T2Space M] (hs : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hv : ∀ t ∈ s, CMDiffAt 1 (T% v) (γ t)) (hγ : IsMIntegralCurveOn γ v s)
    (hγ' : IsMIntegralCurveOn γ' v s) (h : γ t₀ = γ' t₀) : EqOn γ γ' s := by
  have hs' : s.OrdConnected := isPreconnected_iff_ordConnected.1 hs
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  have hA : IsClopen {t : s | s.domRestrict γ t = s.domRestrict γ' t} := by
    refine ⟨isClosed_eq hγ.continuousOn.domRestrict hγ'.continuousOn.domRestrict,
      isOpen_iff_mem_nhds.2 fun t ht ↦ ?_⟩
    exact (eventually_nhds_subtype_iff s t (fun τ ↦ γ τ = γ' τ)).2
      (isMIntegralCurveOn_eventuallyEq_of_contMDiffAt hs' t.2 (hv t t.2) hγ hγ' ht)
  intro t ht
  exact (eq_univ_iff_forall.1 (hA.eq_univ ⟨⟨t₀, ht₀⟩, h⟩) ⟨t, ht⟩ :)

end Uniqueness

/-!
## C. Gluing integral curves
-/

/-- Of two order-connected sets of times that meet, the first is a neighbourhood within their
union of each of its points outside the second. -/
lemma mem_nhdsWithin_union_of_notMem {A B : Set ℝ} (hA : A.OrdConnected) (hB : B.OrdConnected)
    (hAB : (A ∩ B).Nonempty) {τ : ℝ} (hτA : τ ∈ A) (hτB : τ ∉ B) : A ∈ 𝓝[A ∪ B] τ := by
  obtain ⟨τ₀, hτ₀A, hτ₀B⟩ := hAB
  rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hτ₀B hτB).symm with hlt | hlt
  · refine mem_nhdsWithin.2 ⟨Iio τ₀, isOpen_Iio, hlt, fun z ⟨hz, hzAB⟩ ↦ ?_⟩
    rcases hzAB with hzA | hzB
    · exact hzA
    · refine hA.out hτA hτ₀A ⟨?_, (mem_Iio.1 hz).le⟩
      by_contra! hzτ
      exact hτB (hB.out hzB hτ₀B ⟨hzτ.le, hlt.le⟩)
  · refine mem_nhdsWithin.2 ⟨Ioi τ₀, isOpen_Ioi, hlt, fun z ⟨hz, hzAB⟩ ↦ ?_⟩
    rcases hzAB with hzA | hzB
    · exact hzA
    · refine hA.out hτ₀A hτA ⟨(mem_Ioi.1 hz).le, ?_⟩
      by_contra! hzτ
      exact hτB (hB.out hτ₀B hzB ⟨hlt.le, hzτ.le⟩)

/-- Two integral curves on order-connected sets of times that meet, agreeing on the intersection,
glue to an integral curve on the union. -/
lemma IsMIntegralCurveOn.piecewise {γ₁ γ₂ : ℝ → M} {A B : Set ℝ} [∀ t, Decidable (t ∈ A)]
    (hA : A.OrdConnected) (hB : B.OrdConnected) (hγ₁ : IsMIntegralCurveOn γ₁ v A)
    (hγ₂ : IsMIntegralCurveOn γ₂ v B) (hAB : (A ∩ B).Nonempty) (heq : EqOn γ₁ γ₂ (A ∩ B)) :
    IsMIntegralCurveOn (A.piecewise γ₁ γ₂) v (A ∪ B) := by
  have h₁ : IsMIntegralCurveOn (A.piecewise γ₁ γ₂) v A := hγ₁.congr (A.piecewise_eqOn γ₁ γ₂)
  have h₂ : IsMIntegralCurveOn (A.piecewise γ₁ γ₂) v B := hγ₂.congr fun t ht ↦ by
    by_cases htA : t ∈ A
    · rw [A.piecewise_eq_of_mem γ₁ γ₂ htA]
      exact heq ⟨htA, ht⟩
    · exact A.piecewise_eq_of_notMem γ₁ γ₂ htA
  rintro t (htA | htB)
  · by_cases htB : t ∈ B
    · exact (h₁ t htA).union (h₂ t htB)
    · exact (h₁ t htA).mono_of_mem_nhdsWithin (mem_nhdsWithin_union_of_notMem hA hB hAB htA htB)
  · by_cases htA : t ∈ A
    · exact (h₁ t htA).union (h₂ t htB)
    · refine (h₂ t htB).mono_of_mem_nhdsWithin ?_
      rw [union_comm]
      exact mem_nhdsWithin_union_of_notMem hB hA (inter_comm A B ▸ hAB) htB htA

/-!
## D. The maximal integral curve
-/

/-- The domain of the maximal integral curve of `v` through `x`: the times reached by an integral
curve of `v` through `x` at time `0` on a preconnected set of times. Closed ends are allowed, so
the curve may run into the boundary of `M`. -/
def maximalIntegralCurveDomain (v : (x : M) → TangentSpace I x) (x : M) : Set ℝ :=
  {t | ∃ γ : ℝ → M, ∃ s : Set ℝ, IsPreconnected s ∧ 0 ∈ s ∧ t ∈ s ∧ γ 0 = x ∧
    IsMIntegralCurveOn γ v s}

open scoped Classical in
/-- The maximal integral curve of `v` through `x` at time `0`, and `x` off its domain. Integral
curves through `x` are unique for a `C¹` field on a Hausdorff manifold
(`eqOn_maximalIntegralCurve`), so it does not depend on the choices made in its definition. -/
def maximalIntegralCurve (v : (x : M) → TangentSpace I x) (x : M) (t : ℝ) : M :=
  if h : t ∈ maximalIntegralCurveDomain v x then h.choose t else x

lemma zero_mem_maximalIntegralCurveDomain (v : (x : M) → TangentSpace I x) (x : M) :
    (0 : ℝ) ∈ maximalIntegralCurveDomain v x :=
  ⟨fun _ ↦ x, {0}, isPreconnected_singleton, rfl, rfl, rfl, isMIntegralCurveOn_singleton _ _⟩

lemma ordConnected_maximalIntegralCurveDomain (v : (x : M) → TangentSpace I x) (x : M) :
    (maximalIntegralCurveDomain v x).OrdConnected := by
  refine ⟨fun a ⟨γa, sa, hsa, h0a, ha, hxa, hγa⟩ b ⟨γb, sb, hsb, h0b, hb, hxb, hγb⟩ c hc ↦ ?_⟩
  rcases le_total c 0 with hc0 | hc0
  · exact ⟨γa, sa, hsa, h0a, (isPreconnected_iff_ordConnected.1 hsa).out ha h0a ⟨hc.1, hc0⟩,
      hxa, hγa⟩
  · exact ⟨γb, sb, hsb, h0b, (isPreconnected_iff_ordConnected.1 hsb).out h0b hb ⟨hc0, hc.2⟩,
      hxb, hγb⟩

lemma isPreconnected_maximalIntegralCurveDomain (v : (x : M) → TangentSpace I x) (x : M) :
    IsPreconnected (maximalIntegralCurveDomain v x) :=
  isPreconnected_iff_ordConnected.2 (ordConnected_maximalIntegralCurveDomain v x)

@[simp] lemma maximalIntegralCurve_zero (v : (x : M) → TangentSpace I x) (x : M) :
    maximalIntegralCurve v x 0 = x := by
  have h := zero_mem_maximalIntegralCurveDomain v x
  rw [maximalIntegralCurve, dite_eq_left h]
  exact h.choose_spec.choose_spec.2.2.2.1

lemma maximalIntegralCurve_of_notMem {x : M} {t : ℝ}
    (ht : t ∉ maximalIntegralCurveDomain v x) : maximalIntegralCurve v x t = x := by
  rw [maximalIntegralCurve, dite_eq_right ht]

/-- A vector field `v` on `M` is *complete* when through every point there passes an integral
curve defined for all time `t : ℝ`. -/
def IsMComplete (v : (x : M) → TangentSpace I x) : Prop :=
  ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v

/-- The maximal integral curves of a complete field are defined for all time. -/
lemma IsMComplete.maximalIntegralCurveDomain_eq_univ (hc : IsMComplete v) (x : M) :
    maximalIntegralCurveDomain v x = univ :=
  eq_univ_of_forall fun t ↦ by
    obtain ⟨γ, hγ0, hγ⟩ := hc x
    exact ⟨γ, univ, isPreconnected_univ, mem_univ 0, mem_univ t, hγ0, hγ.isMIntegralCurveOn _⟩

lemma mem_maximalIntegralCurveDomain_iff {x : M} {t : ℝ} :
    t ∈ maximalIntegralCurveDomain v x ↔ ∃ γ : ℝ → M, ∃ s : Set ℝ, IsPreconnected s ∧ 0 ∈ s ∧
      t ∈ s ∧ γ 0 = x ∧ IsMIntegralCurveOn γ v s :=
  Iff.rfl

lemma isMComplete_iff : IsMComplete v ↔ ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
  Iff.rfl

/-- Through a zero of `v`, the maximal integral curve is defined for all time. -/
lemma maximalIntegralCurveDomain_eq_univ_of_eq_zero {x : M} (h : v x = 0) :
    maximalIntegralCurveDomain v x = univ :=
  eq_univ_of_forall fun t ↦ ⟨fun _ ↦ x, univ, isPreconnected_univ, mem_univ 0, mem_univ t, rfl,
    (isMIntegralCurve_const h).isMIntegralCurveOn _⟩

/-- The zero field is complete: its integral curves are the constant curves. -/
lemma isMComplete_zero : IsMComplete (0 : (x : M) → TangentSpace I x) :=
  fun x ↦ ⟨fun _ ↦ x, rfl, isMIntegralCurve_const rfl⟩

/-- A constant multiple of a complete field is complete: its integral curves are those of the
field with time rescaled. No regularity of the field is needed. -/
lemma IsMComplete.smul (hc : IsMComplete v) (a : ℝ) : IsMComplete (a • v) := fun x ↦ by
  obtain ⟨γ, hγ0, hγ⟩ := hc x
  exact ⟨γ ∘ (· * a), by simp [hγ0], hγ.comp_mul a⟩

/-- The opposite of a complete field is complete: its integral curves run backwards. -/
lemma IsMComplete.neg (hc : IsMComplete v) : IsMComplete (-v) := by
  simpa only [neg_one_smul] using hc.smul (-1)

lemma isMComplete_smul_iff {a : ℝ} (ha : a ≠ 0) : IsMComplete (a • v) ↔ IsMComplete v :=
  ⟨fun hc ↦ by simpa only [inv_smul_smul₀ ha] using hc.smul a⁻¹, fun hc ↦ hc.smul a⟩

@[simp]
lemma isMComplete_neg_iff : IsMComplete (-v) ↔ IsMComplete v :=
  ⟨fun hc ↦ by simpa only [neg_neg] using hc.neg, IsMComplete.neg⟩

/-- An integral curve of `v` through `x`, with time scaled by `a`, is an integral curve of `a • v`
up to every time `t` with `t * a` in the domain of `v`. -/
lemma setOf_mul_mem_subset_maximalIntegralCurveDomain_smul (a : ℝ) (x : M) :
    {t | t * a ∈ maximalIntegralCurveDomain v x} ⊆ maximalIntegralCurveDomain (a • v) x := by
  rintro t ⟨γ, s, hs, h0, ht, hx, hγ⟩
  refine ⟨γ ∘ (· * a), {u | u * a ∈ s}, isPreconnected_iff_ordConnected.2
    ⟨fun p hp q hq r hr ↦ ?_⟩, by simpa using h0, ht, by simp [hx], hγ.comp_mul a⟩
  refine (isPreconnected_iff_ordConnected.1 hs).uIcc_subset (x := p * a) (y := q * a) hp hq ?_
  rw [← image_mul_const_uIcc]
  exact mem_image_of_mem (· * a) (Icc_subset_uIcc hr)

/-- **Rescaling time**: the domain of the maximal integral curve of `a • v` through `x` is the
domain of that of `v`, scaled by `a⁻¹`; for `a = 0` both are `univ`. No regularity of `v` is
needed. -/
lemma maximalIntegralCurveDomain_smul (a : ℝ) (x : M) :
    maximalIntegralCurveDomain (a • v) x = {t | t * a ∈ maximalIntegralCurveDomain v x} := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [maximalIntegralCurveDomain_eq_univ_of_eq_zero (v := (0 : ℝ) • v) (x := x)
      (by rw [zero_smul]; rfl)]
    ext t
    simp [zero_mem_maximalIntegralCurveDomain]
  refine Subset.antisymm (fun s hs ↦ ?_)
    (setOf_mul_mem_subset_maximalIntegralCurveDomain_smul (v := v) a x)
  have h := setOf_mul_mem_subset_maximalIntegralCurveDomain_smul (v := a • v) a⁻¹ x
  rw [inv_smul_smul₀ ha] at h
  have hsa : s * a * a⁻¹ ∈ maximalIntegralCurveDomain (a • v) x := by
    rwa [mul_inv_cancel_right₀ ha]
  exact @h (s * a) hsa

open scoped Pointwise in
/-- **Reversing time**: the domain of the maximal integral curve of `-v` is the negated domain of
that of `v`. -/
lemma maximalIntegralCurveDomain_neg (x : M) :
    maximalIntegralCurveDomain (-v) x = -maximalIntegralCurveDomain v x := by
  have h := maximalIntegralCurveDomain_smul (v := v) (-1) x
  rw [neg_one_smul] at h
  ext t
  rw [h, Set.mem_neg, mem_ofPred_eq, mul_neg_one]

section Maximal

variable [IsManifold I 1 M] [T2Space M]

/-- **Maximality** (Lang IV §2, Theorem 2.1): every integral curve of a `C¹` field through `x` at
time `0`, on a preconnected set of times containing `0`, is a restriction of the maximal integral
curve. Corners are allowed. -/
lemma eqOn_maximalIntegralCurve (hv : CMDiff 1 (T% v)) {x : M} (hs : IsPreconnected s)
    (h0 : 0 ∈ s) (hx : γ 0 = x) (hγ : IsMIntegralCurveOn γ v s) :
    s ⊆ maximalIntegralCurveDomain v x ∧ EqOn (maximalIntegralCurve v x) γ s := by
  refine ⟨fun t ht ↦ ⟨γ, s, hs, h0, ht, hx, hγ⟩, fun t ht ↦ ?_⟩
  have hD : t ∈ maximalIntegralCurveDomain v x := ⟨γ, s, hs, h0, ht, hx, hγ⟩
  rw [maximalIntegralCurve, dite_eq_left hD]
  obtain ⟨s', hs', h0', ht', hx', hγ'⟩ := hD.choose_spec
  have hss' : IsPreconnected (s' ∩ s) := isPreconnected_iff_ordConnected.2
    ((isPreconnected_iff_ordConnected.1 hs').inter (isPreconnected_iff_ordConnected.1 hs))
  exact isMIntegralCurveOn_eqOn_of_contMDiffAt hss' ⟨h0', h0⟩ (fun _ _ ↦ hv _)
    (hγ'.mono inter_subset_left) (hγ.mono inter_subset_right) (hx'.trans hx.symm) ⟨ht', ht⟩

/-- The maximal integral curve is an integral curve on every witness of its domain. -/
lemma isMIntegralCurveOn_maximalIntegralCurve_of_isMIntegralCurveOn (hv : CMDiff 1 (T% v))
    {x : M} (hs : IsPreconnected s) (h0 : 0 ∈ s) (hx : γ 0 = x) (hγ : IsMIntegralCurveOn γ v s) :
    IsMIntegralCurveOn (maximalIntegralCurve v x) v s :=
  hγ.congr (eqOn_maximalIntegralCurve hv hs h0 hx hγ).2

/-- To the right of a time `t` of the domain which is not its supremum, the maximal integral curve
is an integral curve on a closed interval `[t, b]`, `t < b`. -/
lemma exists_isMIntegralCurveOn_Icc_maximalIntegralCurve_right (hv : CMDiff 1 (T% v)) {x : M}
    {t b : ℝ} (ht : t ∈ maximalIntegralCurveDomain v x) (hb : b ∈ maximalIntegralCurveDomain v x)
    (htb : t < b) : ∃ b' > t, IsMIntegralCurveOn (maximalIntegralCurve v x) v (Icc t b') := by
  obtain ⟨γt, st, hst, h0t, htt, hxt, hγt⟩ := ht
  obtain ⟨γb, sb, hsb, h0b, hbb, hxb, hγb⟩ := hb
  rcases le_or_gt 0 t with h0 | h0
  · exact ⟨b, htb, (isMIntegralCurveOn_maximalIntegralCurve_of_isMIntegralCurveOn hv hsb h0b hxb
      hγb).mono ((isPreconnected_iff_ordConnected.1 hsb).out h0b hbb |>.trans' <|
        Icc_subset_Icc_left h0)⟩
  · refine ⟨min b 0, lt_min htb h0, (isMIntegralCurveOn_maximalIntegralCurve_of_isMIntegralCurveOn
      hv hst h0t hxt hγt).mono ?_⟩
    exact (Icc_subset_Icc_right (min_le_right b 0)).trans
      ((isPreconnected_iff_ordConnected.1 hst).out htt h0t)

/-- To the left of a time `t` of the domain which is not its infimum, the maximal integral curve
is an integral curve on a closed interval `[a, t]`, `a < t`. -/
lemma exists_isMIntegralCurveOn_Icc_maximalIntegralCurve_left (hv : CMDiff 1 (T% v)) {x : M}
    {t a : ℝ} (ht : t ∈ maximalIntegralCurveDomain v x) (ha : a ∈ maximalIntegralCurveDomain v x)
    (hat : a < t) : ∃ a' < t, IsMIntegralCurveOn (maximalIntegralCurve v x) v (Icc a' t) := by
  obtain ⟨γt, st, hst, h0t, htt, hxt, hγt⟩ := ht
  obtain ⟨γa, sa, hsa, h0a, haa, hxa, hγa⟩ := ha
  rcases le_or_gt t 0 with h0 | h0
  · exact ⟨a, hat, (isMIntegralCurveOn_maximalIntegralCurve_of_isMIntegralCurveOn hv hsa h0a hxa
      hγa).mono ((isPreconnected_iff_ordConnected.1 hsa).out haa h0a |>.trans' <|
        Icc_subset_Icc_right h0)⟩
  · refine ⟨max a 0, max_lt hat h0, (isMIntegralCurveOn_maximalIntegralCurve_of_isMIntegralCurveOn
      hv hst h0t hxt hγt).mono ?_⟩
    exact (Icc_subset_Icc_left (le_max_right a 0)).trans
      ((isPreconnected_iff_ordConnected.1 hst).out h0t htt)

/-- The maximal integral curve of a `C¹` field is an integral curve on its whole domain (Lang IV
§2, Theorem 2.1), corners allowed: the domain may be closed at an end where the curve meets the
boundary. -/
lemma isMIntegralCurveOn_maximalIntegralCurve (hv : CMDiff 1 (T% v)) (x : M) :
    IsMIntegralCurveOn (maximalIntegralCurve v x) v (maximalIntegralCurveDomain v x) := by
  set D := maximalIntegralCurveDomain v x with hD
  intro t ht
  have hright : HasMFDerivWithinAt 𝓘(ℝ) I (maximalIntegralCurve v x) (D ∩ Ici t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (maximalIntegralCurve v x t))) := by
    by_cases h : ∃ b ∈ D, t < b
    · obtain ⟨b, hb, htb⟩ := h
      obtain ⟨b', hb', hγ⟩ := exists_isMIntegralCurveOn_Icc_maximalIntegralCurve_right hv ht hb htb
      refine (hγ t ⟨le_rfl, hb'.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
        ⟨Iio b', isOpen_Iio, hb', fun z ⟨hz, _, hzt⟩ ↦ ⟨hzt, (mem_Iio.1 hz).le⟩⟩)
    · push Not at h
      refine (isMIntegralCurveOn_singleton (v := v) _ t t rfl).mono fun z ⟨hzD, hzt⟩ ↦ ?_
      exact le_antisymm (h z hzD) hzt
  have hleft : HasMFDerivWithinAt 𝓘(ℝ) I (maximalIntegralCurve v x) (D ∩ Iic t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (maximalIntegralCurve v x t))) := by
    by_cases h : ∃ a ∈ D, a < t
    · obtain ⟨a, ha, hat⟩ := h
      obtain ⟨a', ha', hγ⟩ := exists_isMIntegralCurveOn_Icc_maximalIntegralCurve_left hv ht ha hat
      refine (hγ t ⟨ha'.le, le_rfl⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
        ⟨Ioi a', isOpen_Ioi, ha', fun z ⟨hz, _, hzt⟩ ↦ ⟨(mem_Ioi.1 hz).le, hzt⟩⟩)
    · push Not at h
      refine (isMIntegralCurveOn_singleton (v := v) _ t t rfl).mono fun z ⟨hzD, hzt⟩ ↦ ?_
      exact le_antisymm hzt (h z hzD)
  have hunion : D = D ∩ Iic t ∪ D ∩ Ici t := by
    rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]
  rw [hunion]
  exact hleft.union hright

/-- The maximal integral curve through a point of an orbit is a time translate of the orbit, and
its domain is the translated domain (Lang IV §2, Theorem 2.2): for `s` in the domain of the
maximal integral curve through `x`, the curve through `γₓ s` is `t ↦ γₓ (t + s)`. -/
lemma maximalIntegralCurveDomain_maximalIntegralCurve (hv : CMDiff 1 (T% v)) {x : M} {s : ℝ}
    (hs : s ∈ maximalIntegralCurveDomain v x) :
    maximalIntegralCurveDomain v (maximalIntegralCurve v x s) =
      {t | t + s ∈ maximalIntegralCurveDomain v x} ∧
    ∀ t ∈ maximalIntegralCurveDomain v (maximalIntegralCurve v x s),
      maximalIntegralCurve v (maximalIntegralCurve v x s) t = maximalIntegralCurve v x (t + s) := by
  set D := maximalIntegralCurveDomain v x with hD
  set γ := maximalIntegralCurve v x with hγdef
  set y := γ s with hy
  have hDo : D.OrdConnected := ordConnected_maximalIntegralCurveDomain v x
  have hγ : IsMIntegralCurveOn γ v D := isMIntegralCurveOn_maximalIntegralCurve hv x
  -- the translated orbit is an integral curve through `y` on the translated domain
  have hT : IsPreconnected {t | t + s ∈ D} := isPreconnected_iff_ordConnected.2
    ⟨fun a ha b hb c hc ↦ hDo.out ha hb ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩
  have hT0 : (0 : ℝ) ∈ {t | t + s ∈ D} := by simpa using hs
  have hγT : IsMIntegralCurveOn (γ ∘ (· + s)) v {t | t + s ∈ D} := hγ.comp_add s
  have hsupset := eqOn_maximalIntegralCurve (x := y) hv hT hT0 (by simp [hy]) hγT
  -- every time of the domain through `y`, shifted by `s`, is in `D`
  have hsub : maximalIntegralCurveDomain v y ⊆ {t | t + s ∈ D} := by
    rintro t ⟨β, sβ, hsβ, h0β, htβ, hβy, hβ⟩
    classical
    set B : Set ℝ := {τ | τ - s ∈ sβ} with hB
    have hBo : B.OrdConnected := ⟨fun a ha b hb c hc ↦
      (isPreconnected_iff_ordConnected.1 hsβ).out ha hb ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩
    have hβB : IsMIntegralCurveOn (β ∘ (· - s)) v B := isMIntegralCurveOn_comp_sub.2 hβ
    have hsB : s ∈ B := by simpa [hB] using h0β
    have hDB : IsPreconnected (D ∩ B) := isPreconnected_iff_ordConnected.2 (hDo.inter hBo)
    have heq : EqOn γ (β ∘ (· - s)) (D ∩ B) :=
      isMIntegralCurveOn_eqOn_of_contMDiffAt hDB ⟨hs, hsB⟩ (fun _ _ ↦ hv _)
        (hγ.mono inter_subset_left) (hβB.mono inter_subset_right)
        (by simp only [comp_apply, sub_self, hβy, hy])
    have hglue := hγ.piecewise hDo hBo hβB ⟨s, hs, hsB⟩ heq
    have hDB' : IsPreconnected (D ∪ B) := (isPreconnected_maximalIntegralCurveDomain v x).union s
      hs hsB (isPreconnected_iff_ordConnected.2 hBo)
    have h0 : (0 : ℝ) ∈ D := zero_mem_maximalIntegralCurveDomain v x
    have hts : t + s ∈ D ∪ B := Or.inr (by simpa [hB] using htβ)
    exact (eqOn_maximalIntegralCurve hv hDB' (Or.inl h0)
      (by rw [D.piecewise_eq_of_mem _ _ h0, hγdef, maximalIntegralCurve_zero]) hglue).1 hts
  refine ⟨hsub.antisymm hsupset.1, fun t ht ↦ ?_⟩
  exact hsupset.2 (hsub ht)


/-- The *group law* of the maximal integral curves (Lang IV §2, Theorem 2.2), for a `C¹` field on
a Hausdorff manifold, corners allowed: if `s` is a time of the curve through `x` and `t` a time of
the curve through `γₓ s`, then `s + t` is a time of the curve through `x`, and
`γ_{γₓ s} t = γₓ (s + t)`. -/
lemma maximalIntegralCurve_add (hv : CMDiff 1 (T% v)) {s t : ℝ} {x : M}
    (hs : s ∈ maximalIntegralCurveDomain v x)
    (ht : t ∈ maximalIntegralCurveDomain v (maximalIntegralCurve v x s)) :
    s + t ∈ maximalIntegralCurveDomain v x ∧
      maximalIntegralCurve v (maximalIntegralCurve v x s) t = maximalIntegralCurve v x (s + t) := by
  obtain ⟨hD, hγ⟩ := maximalIntegralCurveDomain_maximalIntegralCurve hv hs
  have ht' : t + s ∈ maximalIntegralCurveDomain v x := by
    rw [hD] at ht
    exact ht
  exact ⟨add_comm s t ▸ ht', by rw [hγ t ht, add_comm]⟩

/-- For a `C¹` field on a Hausdorff manifold, corners allowed, completeness says that every
maximal integral curve is defined for all time. -/
lemma isMComplete_iff_forall_maximalIntegralCurveDomain_eq_univ (hv : CMDiff 1 (T% v)) :
    IsMComplete v ↔ ∀ x, maximalIntegralCurveDomain v x = univ :=
  ⟨fun hc ↦ hc.maximalIntegralCurveDomain_eq_univ, fun h x ↦ ⟨maximalIntegralCurve v x,
    maximalIntegralCurve_zero v x, isMIntegralCurve_iff_isMIntegralCurveOn.2
      (h x ▸ isMIntegralCurveOn_maximalIntegralCurve hv x)⟩⟩

/-- Through a zero of a `C¹` field, the maximal integral curve is constant. -/
lemma maximalIntegralCurve_eq_self_of_eq_zero (hv : CMDiff 1 (T% v)) {x : M} (h : v x = 0)
    (t : ℝ) : maximalIntegralCurve v x t = x :=
  (eqOn_maximalIntegralCurve hv isPreconnected_univ (mem_univ 0) rfl
    ((isMIntegralCurve_const h).isMIntegralCurveOn _)).2 (mem_univ t)

/-- **Rescaling time**: the maximal integral curve of `a • v` is that of `v` with time scaled by
`a`; for `a = 0` both are constant. -/
lemma maximalIntegralCurve_smul (hv : CMDiff 1 (T% v)) (a : ℝ) (x : M) (t : ℝ) :
    maximalIntegralCurve (a • v) x t = maximalIntegralCurve v x (t * a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [mul_zero, maximalIntegralCurve_zero, maximalIntegralCurve_eq_self_of_eq_zero (x := x)
      (hv.const_smul_section (a := 0)) (by rw [zero_smul]; rfl)]
  have hD := maximalIntegralCurveDomain_smul (v := v) a x
  by_cases ht : t * a ∈ maximalIntegralCurveDomain v x
  · have hγ : IsMIntegralCurveOn (maximalIntegralCurve v x ∘ (· * a)) (a • v)
        (maximalIntegralCurveDomain (a • v) x) := by
      rw [hD]
      exact (isMIntegralCurveOn_maximalIntegralCurve hv x).comp_mul a
    have ht' : t ∈ maximalIntegralCurveDomain (a • v) x := by
      rw [hD]
      exact ht
    exact (eqOn_maximalIntegralCurve (hv.const_smul_section (a := a))
      (isPreconnected_maximalIntegralCurveDomain _ x) (zero_mem_maximalIntegralCurveDomain _ x)
      (by simp) hγ).2 ht'
  · have ht' : t ∉ maximalIntegralCurveDomain (a • v) x := by
      rw [hD]
      exact ht
    rw [maximalIntegralCurve_of_notMem ht', maximalIntegralCurve_of_notMem ht]

/-- **Reversing time**: the maximal integral curve of `-v` is that of `v` run backwards. -/
lemma maximalIntegralCurve_neg (hv : CMDiff 1 (T% v)) (x : M) (t : ℝ) :
    maximalIntegralCurve (-v) x t = maximalIntegralCurve v x (-t) := by
  have h := maximalIntegralCurve_smul hv (-1) x t
  rwa [neg_one_smul, mul_neg_one] at h

end Maximal

/-!
## E. Tangency to the boundary
-/

namespace Manifold

/-- `v` is *tangent to the boundary*: at every point, `v` and `-v` read in the chart lie in the
positive tangent cone of the model range. It is vacuous at interior points; at the corner of a
quadrant it forces `v = 0`. The positive cone is forced: Mathlib's `tangentConeAt ℝ` is symmetric,
and at the boundary point of `[0, ∞)` it is all of `ℝ`, so `∂ₓ`, which has no backward integral
curve there, would count as tangent. -/
def IsTangentToBoundary (v : (x : M) → TangentSpace I x) : Prop :=
  ∀ x : M, (v x : E) ∈ posTangentConeAt (range I) (extChartAt I x x) ∧
    -(v x : E) ∈ posTangentConeAt (range I) (extChartAt I x x)

/-- On a manifold without boundary every field is tangent to the boundary. -/
lemma isTangentToBoundary_of_boundaryless [BoundarylessManifold I M]
    (v : (x : M) → TangentSpace I x) : IsTangentToBoundary v := fun x ↦ by
  have h : range I ∈ 𝓝 (extChartAt I x x) :=
    range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint
  rw [posTangentConeAt, tangentConeAt_of_mem_nhds h]
  exact ⟨mem_univ _, mem_univ _⟩

lemma isTangentToBoundary_iff : IsTangentToBoundary v ↔ ∀ x : M,
    (v x : E) ∈ posTangentConeAt (range I) (extChartAt I x x) ∧
      -(v x : E) ∈ posTangentConeAt (range I) (extChartAt I x x) :=
  Iff.rfl

/-- The zero field is tangent to the boundary. -/
lemma isTangentToBoundary_zero : IsTangentToBoundary (0 : (x : M) → TangentSpace I x) :=
  fun x ↦ by
    have h : (0 : E) ∈ posTangentConeAt (range I) (extChartAt I x x) :=
      zero_mem_tangentConeAt
        (subset_closure (extChartAt_target_subset_range x (mem_extChartAt_target x)))
    have h' : -(0 : E) ∈ posTangentConeAt (range I) (extChartAt I x x) := by
      rw [neg_zero]
      exact h
    exact ⟨h, h'⟩

/-- The opposite of a field tangent to the boundary is tangent to the boundary. -/
lemma IsTangentToBoundary.neg (h : IsTangentToBoundary v) : IsTangentToBoundary (-v) :=
  fun x ↦ ⟨(h x).2, by simpa only [Pi.neg_apply, neg_neg] using (h x).1⟩

@[simp]
lemma isTangentToBoundary_neg_iff : IsTangentToBoundary (-v) ↔ IsTangentToBoundary v :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsTangentToBoundary.neg⟩

/-- The sum of two fields tangent to the boundary is tangent to the boundary: the positive tangent
cone of the convex model range is a convex cone. -/
lemma IsTangentToBoundary.add {w : (x : M) → TangentSpace I x} (hv : IsTangentToBoundary v)
    (hw : IsTangentToBoundary w) : IsTangentToBoundary (v + w) := fun x ↦ by
  have e : -((v + w) x : E) = -(v x : E) + -(w x : E) := neg_add _ _
  exact ⟨I.convex_range.add_mem_posTangentConeAt (hv x).1 (hw x).1,
    e ▸ I.convex_range.add_mem_posTangentConeAt (hv x).2 (hw x).2⟩

/-- A constant multiple of a field tangent to the boundary is tangent to the boundary: the positive
tangent cone is a cone. -/
lemma IsTangentToBoundary.smul (h : IsTangentToBoundary v) (a : ℝ) :
    IsTangentToBoundary (a • v) := fun x ↦ by
  have hs (c : ℝ) (hc : 0 ≤ c) {w : E} (hw : w ∈ posTangentConeAt (range I) (extChartAt I x x)) :
      c • w ∈ posTangentConeAt (range I) (extChartAt I x x) :=
    smul_mem_tangentConeAt hw (⟨c, hc⟩ : NNReal)
  have e₁ : ((a • v) x : E) = (-a) • -(v x : E) := (neg_smul_neg a (v x : E)).symm
  have e₂ : -((a • v) x : E) = a • -(v x : E) := (smul_neg a (v x : E)).symm
  have e₃ : -((a • v) x : E) = (-a) • (v x : E) := (neg_smul a (v x : E)).symm
  rcases le_total 0 a with ha | ha
  · exact ⟨hs a ha (h x).1, e₂ ▸ hs a ha (h x).2⟩
  · exact ⟨e₁ ▸ hs (-a) (neg_nonneg.2 ha) (h x).2, e₃ ▸ hs (-a) (neg_nonneg.2 ha) (h x).1⟩

end Manifold

open Manifold

/-!
## F. Smoothness of the flow along orbits in the interior
-/

section Smooth

variable [IsManifold I 1 M] [T2Space M] [CompleteSpace E] {n : ℕ∞} [IsManifold I n M]

/-- Near every interior point the maximal flow of a `C^n` field is a `C^n` local flow, defined on a
product neighbourhood `(-ε, ε) × U`. -/
lemma exists_contMDiffOn_maximalIntegralCurve (hn : 1 ≤ n) (hv : CMDiff n (T% v)) {y : M}
    (hy : I.IsInteriorPoint y) :
    ∃ ε > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ y ∈ U ∧
      Ioo (-ε) ε ×ˢ U ⊆ {q : ℝ × M | q.1 ∈ maximalIntegralCurveDomain v q.2} ∧
      ContMDiffOn (𝓘(ℝ).prod I) I n (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1)
        (Ioo (-ε) ε ×ˢ U) := by
  have hv1 : CMDiff 1 (T% v) := hv.of_le (by exact_mod_cast hn)
  obtain ⟨ε, hε, U, hUo, hyU, F, hF, hF0, hFc⟩ :=
    exists_contMDiffOn_isMIntegralCurveOn hn hy (Eventually.of_forall fun z ↦ hv z)
  have hmax (z : M) (hz : z ∈ U) := eqOn_maximalIntegralCurve hv1 isPreconnected_Ioo
    ⟨neg_lt_zero.2 hε, hε⟩ (hF0 z) (hFc z hz)
  refine ⟨ε, hε, U, hUo, hyU, fun q hq ↦ (hmax q.2 hq.2).1 hq.1, hF.congr fun q hq ↦ ?_⟩
  exact (hmax q.2 hq.2).2 hq.1

/-- The maximal flow of a `C^n` field (`1 ≤ n ≤ ∞`) on a Hausdorff Banach manifold with corners:
near every point `(t, x)` of the flow domain whose orbit stays in the interior of `M` between the
times `0` and `t`, the domain contains a neighbourhood and the flow is `C^n` (Lang IV §2, Theorem
2.6, which assumes no boundary). The proof runs along the orbit: the set of times near which this
holds is open and closed in the interval of times whose orbit segment is interior, by the group
law and the local flow. -/
lemma eventually_contMDiffAt_maximalIntegralCurve (hn : 1 ≤ n) (hv : CMDiff n (T% v))
    {p : ℝ × M} (hp : p.1 ∈ maximalIntegralCurveDomain v p.2)
    (hint : ∀ t ∈ uIcc 0 p.1, I.IsInteriorPoint (maximalIntegralCurve v p.2 t)) :
    ∀ᶠ q in 𝓝 p, q.1 ∈ maximalIntegralCurveDomain v q.2 ∧
      ContMDiffAt (𝓘(ℝ).prod I) I n (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1) q := by
  have hv1 : CMDiff 1 (T% v) := hv.of_le (by exact_mod_cast hn)
  obtain ⟨t₀, x₀⟩ := p
  set J := maximalIntegralCurveDomain v x₀ with hJ
  -- the times whose orbit segment from time `0` lies in the interior
  set K := {t ∈ J | ∀ s ∈ uIcc 0 t, I.IsInteriorPoint (maximalIntegralCurve v x₀ s)} with hK
  have hKc : IsPreconnected K := by
    refine isPreconnected_iff_ordConnected.2 ⟨fun a ha b hb t ht ↦ ⟨?_, fun s hs ↦ ?_⟩⟩
    · exact (ordConnected_maximalIntegralCurveDomain v x₀).out ha.1 hb.1 ht
    · rcases le_total 0 t with h0 | h0
      · exact hb.2 s (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le h0 ht.2) hs)
      · exact ha.2 s (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_ge ht.1 h0) hs)
  set P : ℝ → Prop := fun t ↦ ∀ᶠ q in 𝓝 ((t, x₀) : ℝ × M),
    q.1 ∈ maximalIntegralCurveDomain v q.2 ∧
      ContMDiffAt (𝓘(ℝ).prod I) I n (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1) q with hP
  have hPopen : IsOpen {t | P t} := by
    refine isOpen_iff_mem_nhds.2 fun t ht ↦ ?_
    have hcont : Continuous fun τ : ℝ ↦ ((τ, x₀) : ℝ × M) := continuous_id.prodMk continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (eventually_eventually_nhds.2 ht)
  -- the step: from a good time `t₁` near `t` to every time near `t`
  have key : ∀ t ∈ K, ∃ η > (0 : ℝ), ∀ t₁, |t₁ - t| < η → P t₁ → P t := by
    intro t htK
    have ht : t ∈ J := htK.1
    obtain ⟨ε, hε, U, hUo, hyU, hUD, hF⟩ :=
      exists_contMDiffOn_maximalIntegralCurve hn hv (htK.2 t right_mem_uIcc)
    have hγ : ContinuousWithinAt (maximalIntegralCurve v x₀) J t :=
      (isMIntegralCurveOn_maximalIntegralCurve hv1 x₀).continuousWithinAt ht
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.1 (hγ.eventually_mem (hUo.mem_nhds hyU))
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun t₁ ht₁ hP₁ ↦ ?_⟩
    -- `t₁ ∈ J`, and the orbit at `t₁` is in `U`
    have ht₁J : t₁ ∈ J := (hP₁.self_of_nhds).1
    have ht₁U : maximalIntegralCurve v x₀ t₁ ∈ U :=
      hδU ⟨Metric.mem_ball.2 (by rw [Real.dist_eq]; exact ht₁.trans_le (min_le_left _ _)), ht₁J⟩
    -- near `x₀`, `(t₁, x)` is good and `φ_{t₁} x ∈ U`
    have hslice : ∀ᶠ x in 𝓝 x₀, (t₁, x) ∈ {q : ℝ × M | q.1 ∈ maximalIntegralCurveDomain v q.2} ∧
        ContMDiffAt (𝓘(ℝ).prod I) I n (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1) (t₁, x) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hP₁
    have hcont₁ : ContinuousAt (fun x ↦ maximalIntegralCurve v x t₁) x₀ :=
      (hP₁.self_of_nhds.2.continuousAt).comp (f := fun x : M ↦ ((t₁, x) : ℝ × M))
        (continuous_const.prodMk continuous_id).continuousAt
    obtain ⟨N, hN, hNo, hx₀N⟩ := mem_nhds_iff.1 (hslice.and (hcont₁.eventually_mem
      (hUo.mem_nhds ht₁U)))
    -- on `(t₁ - ε, t₁ + ε) × N` the flow is the local flow after `φ_{t₁}`
    have hrep : ∀ q ∈ Ioo (t₁ - ε) (t₁ + ε) ×ˢ N, q.1 ∈ maximalIntegralCurveDomain v q.2 ∧
        maximalIntegralCurve v q.2 q.1 =
          maximalIntegralCurve v (maximalIntegralCurve v q.2 t₁) (q.1 - t₁) := by
      rintro ⟨τ, x⟩ ⟨hτ, hx⟩
      have hxN := hN hx
      have hτ' : τ - t₁ ∈ Ioo (-ε) ε := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h := maximalIntegralCurve_add (t := τ - t₁) hv1 hxN.1.1 (hUD (mk_mem_prod hτ' hxN.2))
      rw [add_sub_cancel] at h
      exact ⟨h.1, h.2.symm⟩
    have hG : ∀ q ∈ Ioo (t₁ - ε) (t₁ + ε) ×ˢ N, ContMDiffAt (𝓘(ℝ).prod I) I n
        (fun q : ℝ × M ↦ maximalIntegralCurve v (maximalIntegralCurve v q.2 t₁) (q.1 - t₁)) q := by
      rintro ⟨τ, x⟩ ⟨hτ, hx⟩
      have hxN := hN hx
      have hτ' : τ - t₁ ∈ Ioo (-ε) ε := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hin : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) n
          (fun q : ℝ × M ↦ ((q.1 - t₁, maximalIntegralCurve v q.2 t₁) : ℝ × M)) (τ, x) := by
        refine ContMDiffAt.prodMk ?_ ?_
        · have hsub : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n (fun τ : ℝ ↦ τ - t₁) :=
            (contDiff_id.sub contDiff_const).contMDiff
          exact hsub.contMDiffAt.comp _ contMDiffAt_fst
        · have hsl : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) n
              (fun q : ℝ × M ↦ ((t₁, q.2) : ℝ × M)) (τ, x) :=
            contMDiffAt_const.prodMk contMDiffAt_snd
          exact hxN.1.2.comp (τ, x) hsl
      have hout : ContMDiffAt (𝓘(ℝ).prod I) I n (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1)
          (τ - t₁, maximalIntegralCurve v x t₁) :=
        hF.contMDiffAt ((isOpen_Ioo.prod hUo).mem_nhds ⟨hτ', hxN.2⟩)
      exact hout.comp (τ, x) hin
    have hNt : Ioo (t₁ - ε) (t₁ + ε) ×ˢ N ∈ 𝓝 ((t, x₀) : ℝ × M) := by
      refine (isOpen_Ioo.prod hNo).mem_nhds ⟨⟨?_, ?_⟩, hx₀N⟩
      · have := ht₁.trans_le (min_le_right _ _)
        rw [abs_lt] at this
        linarith [this.2]
      · have := ht₁.trans_le (min_le_right _ _)
        rw [abs_lt] at this
        linarith [this.1]
    filter_upwards [eventually_mem_nhds_iff.2 hNt] with q hq
    refine ⟨(hrep q (mem_of_mem_nhds hq)).1, ?_⟩
    exact (hG q (mem_of_mem_nhds hq)).congr_of_eventuallyEq
      (eventually_of_mem hq fun q' hq' ↦ (hrep q' hq').2)
  -- the good times form a nonempty open and closed subset of `K`
  have hx₀ : I.IsInteriorPoint x₀ := by
    simpa using hint 0 left_mem_uIcc
  have h0K : (0 : ℝ) ∈ K := ⟨zero_mem_maximalIntegralCurveDomain v x₀, fun s hs ↦ by
    rw [uIcc_self, mem_singleton_iff] at hs
    rw [hs, maximalIntegralCurve_zero]
    exact hx₀⟩
  have hsub : K ⊆ {t | P t} := by
    refine hKc.subset_of_closure_inter_subset hPopen ⟨0, h0K, ?_⟩ fun t ⟨htc, htK⟩ ↦ ?_
    · obtain ⟨ε, hε, U, hUo, hyU, hUD, hF⟩ := exists_contMDiffOn_maximalIntegralCurve hn hv hx₀
      have hmem : Ioo (-ε) ε ×ˢ U ∈ 𝓝 (((0 : ℝ), x₀) : ℝ × M) :=
        (isOpen_Ioo.prod hUo).mem_nhds ⟨⟨neg_lt_zero.2 hε, hε⟩, hyU⟩
      have hP0 : P 0 := by
        filter_upwards [eventually_mem_nhds_iff.2 hmem] with q hq
        exact ⟨hUD (mem_of_mem_nhds hq), hF.contMDiffAt hq⟩
      exact hP0
    · obtain ⟨η, hη, h⟩ := key t htK
      obtain ⟨t₁, ht₁, hP₁⟩ := mem_closure_iff_nhds.1 htc _ (Metric.ball_mem_nhds t hη)
      exact h t₁ (by rw [← Real.dist_eq]; exact ht₁) hP₁
  exact hsub ⟨hp, hint⟩

/-- The maximal flow of a `C^n` field (`1 ≤ n ≤ ∞`) on a Hausdorff Banach manifold without
boundary is `C^n` on its domain (Lang IV §2, Theorem 2.6). -/
lemma contMDiffOn_maximalIntegralCurve [BoundarylessManifold I M] (hn : 1 ≤ n)
    (hv : CMDiff n (T% v)) :
    ContMDiffOn (𝓘(ℝ).prod I) I n (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1)
      {q : ℝ × M | q.1 ∈ maximalIntegralCurveDomain v q.2} := fun _ hp ↦
  (eventually_contMDiffAt_maximalIntegralCurve hn hv hp
    fun _ _ ↦ BoundarylessManifold.isInteriorPoint).self_of_nhds.2.contMDiffWithinAt

end Smooth

/-!
## G. Boundary and corners: openness of the flow domain and continuity of the flow
-/

section Boundary

variable [IsManifold I 1 M]

/-- For a field tangent to the boundary, the chart field at `y` and its negative lie in the positive
tangent cone of the model range at every chart point: the tangent coordinate change is the
differential within the model range of a map into the model range. -/
lemma Manifold.IsTangentToBoundary.writtenInExtChartAt_mem (htan : IsTangentToBoundary v)
    {y x : M} (hx : x ∈ (extChartAt I y).source) :
    VectorField.writtenInExtChartAt I y v (extChartAt I y x) ∈
        posTangentConeAt (range I) (extChartAt I y x) ∧
      -VectorField.writtenInExtChartAt I y v (extChartAt I y x) ∈
        posTangentConeAt (range I) (extChartAt I y x) := by
  rw [VectorField.writtenInExtChartAt_extChartAt hx]
  have hd : HasFDerivWithinAt (extChartAt I y ∘ (extChartAt I x).symm)
      (tangentCoordChange I x y x) (range I) (extChartAt I x x) :=
    hasFDerivWithinAt_tangentCoordChange ⟨mem_extChartAt_source x, hx⟩
  have hmem : ∀ᶠ z in 𝓝[range I] (extChartAt I x x),
      (extChartAt I y ∘ (extChartAt I x).symm) z ∈ range I :=
    Eventually.of_forall fun z ↦ by
      rw [comp_apply, extChartAt_coe, comp_apply]
      exact mem_range_self _
  have hpt : (extChartAt I y ∘ (extChartAt I x).symm) (extChartAt I x x) = extChartAt I y x := by
    rw [comp_apply, (extChartAt I x).left_inv (mem_extChartAt_source x)]
  have h1 := hd.mapsTo_posTangentConeAt hmem (htan x).1
  have h2 := hd.mapsTo_posTangentConeAt hmem (htan x).2
  rw [hpt] at h1 h2
  refine ⟨h1, ?_⟩
  convert h2 using 1
  exact (map_neg _ _).symm

/-- **Chart independence**: `v` is tangent to the boundary exactly when its reading in the
preferred chart at every point `y` lies, with its negative, in the positive tangent cone of the
model range at every point of the chart. -/
lemma Manifold.isTangentToBoundary_iff_writtenInExtChartAt :
    IsTangentToBoundary v ↔ ∀ y x : M, x ∈ (extChartAt I y).source →
      VectorField.writtenInExtChartAt I y v (extChartAt I y x) ∈
          posTangentConeAt (range I) (extChartAt I y x) ∧
        -VectorField.writtenInExtChartAt I y v (extChartAt I y x) ∈
          posTangentConeAt (range I) (extChartAt I y x) := by
  refine ⟨fun h _ _ hx ↦ h.writtenInExtChartAt_mem hx, fun h x ↦ ?_⟩
  have hx := h x x (mem_extChartAt_source x)
  rwa [VectorField.writtenInExtChartAt_extChartAt (mem_extChartAt_source x),
    tangentCoordChange_self (I := I) (x := x) (z := x) (v := v x) (mem_extChartAt_source x)] at hx

/-- A solution of the chart equation that stays in the chart target near `t`, possibly on the
boundary of the model range, is carried by the inverse chart to a curve tangent to `v` at `t`. -/
lemma hasMFDerivAt_extChartAt_symm_comp_of_eventually_mem {g : ℝ → E} {p : M} {t : ℝ}
    (hg : HasDerivAt g (VectorField.writtenInExtChartAt I p v (g t)) t)
    (hmem : ∀ᶠ s in 𝓝 t, g s ∈ (extChartAt I p).target) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I ((extChartAt I p).symm ∘ g) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt I p).symm (g t)))) := by
  have htgt : g t ∈ (extChartAt I p).target := hmem.self_of_nhds
  have hsrc : (extChartAt I p).symm (g t) ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target htgt
  set w := VectorField.writtenInExtChartAt I p v (g t) with hw
  have hg' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) g t ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hg.hasFDerivAt
  have hsymm := ((mdifferentiableWithinAt_extChartAt_symm htgt).hasMFDerivWithinAt).mono
    (extChartAt_target_subset_range p)
  have hcomp := (hsymm.comp t hg'.hasMFDerivWithinAt
    (subset_refl (g ⁻¹' (extChartAt I p).target))).hasMFDerivAt hmem
  refine hcomp.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) htgt
  rw [(hasMFDerivAt_extChartAt hsrc).mfderiv, mfderiv_chartAt_eq_tangentCoordChange hsrc] at hinv
  have h1 := congrArg (fun L ↦ L (v ((extChartAt I p).symm (g t)))) hinv
  calc ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (g t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight w)) 1
      = mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (g t) ((1 : ℝ) • w) := rfl
    _ = mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (g t) w :=
        congrArg _ (one_smul ℝ w)
    _ = v ((extChartAt I p).symm (g t)) := h1
    _ = (1 : ℝ) • v ((extChartAt I p).symm (g t)) := (one_smul ℝ _).symm
    _ = ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt I p).symm (g t)))) 1 := rfl

variable [T2Space M] [CompleteSpace E]

/-- Near every point, the maximal flow of a `C¹` field tangent to the boundary is defined and
continuous on a product neighbourhood `(-ε, ε) × U`, corners allowed: in a chart the field is
Lipschitz within the convex model range and tangent to it, and the model range is invariant
(`exists_continuousOn_forall_mem_hasDerivAt_of_mem_posTangentConeAt`). -/
lemma exists_continuousOn_maximalIntegralCurve (hv : CMDiff 1 (T% v))
    (htan : IsTangentToBoundary v) (y : M) :
    ∃ ε > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ y ∈ U ∧
      Ioo (-ε) ε ×ˢ U ⊆ {q : ℝ × M | q.1 ∈ maximalIntegralCurveDomain v q.2} ∧
      ContinuousOn (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1) (Ioo (-ε) ε ×ˢ U) := by
  obtain ⟨L, W₀, hW₀, hlip⟩ :=
    (VectorField.contDiffWithinAt_writtenInExtChartAt (hv y)).exists_lipschitzOnWith I.convex_range
  have hW : W₀ ∩ (extChartAt I y).target ∈ 𝓝[range I] (extChartAt I y y) :=
    inter_mem hW₀ (extChartAt_target_mem_nhdsWithin y)
  have htan' : ∀ z ∈ range I ∩ (W₀ ∩ (extChartAt I y).target),
      VectorField.writtenInExtChartAt I y v z ∈ posTangentConeAt (range I) z ∧
        -VectorField.writtenInExtChartAt I y v z ∈ posTangentConeAt (range I) z := by
    rintro z ⟨-, -, hz⟩
    have h := htan.writtenInExtChartAt_mem ((extChartAt I y).map_target hz)
    rwa [(extChartAt I y).right_inv hz] at h
  obtain ⟨ε, hε, δ, hδ, α, hαc, hα⟩ :=
    exists_continuousOn_forall_mem_hasDerivAt_of_mem_posTangentConeAt I.convex_range
      I.isClosed_range I.nonempty_interior (extChartAt_target_subset_range y
        (mem_extChartAt_target y)) hW (hlip.mono fun z hz ↦ hz.2.1) htan'
  set U : Set M := (extChartAt I y).source ∩ extChartAt I y ⁻¹' ball (extChartAt I y y) δ
    with hU
  have hUo : IsOpen U := isOpen_extChartAt_preimage' y isOpen_ball
  have hyU : y ∈ U := ⟨mem_extChartAt_source y, mem_ball_self hδ⟩
  have hcU {x : M} (hx : x ∈ U) :
      extChartAt I y x ∈ range I ∩ closedBall (extChartAt I y y) δ :=
    ⟨extChartAt_target_subset_range y ((extChartAt I y).map_source hx.1),
      ball_subset_closedBall hx.2⟩
  -- the chart preimages of the local solutions are integral curves
  have hcurve {x : M} (hx : x ∈ U) :
      IsMIntegralCurveOn (fun t ↦ (extChartAt I y).symm (α (extChartAt I y x, t))) v
        (Ioo (-ε) ε) ∧ (extChartAt I y).symm (α (extChartAt I y x, 0)) = x := by
    obtain ⟨h0, hsol⟩ := hα (extChartAt I y x) (hcU hx)
    refine ⟨fun t ht ↦ ?_, by rw [h0, (extChartAt I y).left_inv hx.1]⟩
    have hmem : ∀ᶠ s in 𝓝 t, α (extChartAt I y x, s) ∈ (extChartAt I y).target :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hsol s hs).1.2.2
    exact (hasMFDerivAt_extChartAt_symm_comp_of_eventually_mem (v := v) (p := y)
      (g := fun s ↦ α (extChartAt I y x, s)) (hsol t ht).2 hmem).hasMFDerivWithinAt
  have hmax {x : M} (hx : x ∈ U) := eqOn_maximalIntegralCurve hv isPreconnected_Ioo
    ⟨neg_lt_zero.2 hε, hε⟩ (hcurve hx).2 (hcurve hx).1
  refine ⟨ε, hε, U, hUo, hyU, fun q hq ↦ (hmax hq.2).1 hq.1, ?_⟩
  have h1 : ContinuousOn (fun q : ℝ × M ↦ ((extChartAt I y q.2, q.1) : E × ℝ))
      (Ioo (-ε) ε ×ˢ U) :=
    ((continuousOn_extChartAt y).comp continuousOn_snd
      (fun q hq ↦ hq.2.1 : MapsTo (Prod.snd : ℝ × M → M) (Ioo (-ε) ε ×ˢ U)
        (extChartAt I y).source)).prodMk continuousOn_fst
  have hm1 : MapsTo (fun q : ℝ × M ↦ ((extChartAt I y q.2, q.1) : E × ℝ)) (Ioo (-ε) ε ×ˢ U)
      (closedBall (extChartAt I y y) δ ×ˢ Icc (-ε) ε) := fun q hq ↦
    ⟨ball_subset_closedBall hq.2.2, Ioo_subset_Icc_self hq.1⟩
  have h2 : ContinuousOn (fun q : ℝ × M ↦ α (extChartAt I y q.2, q.1)) (Ioo (-ε) ε ×ˢ U) :=
    hαc.comp h1 hm1
  have hm2 : MapsTo (fun q : ℝ × M ↦ α (extChartAt I y q.2, q.1)) (Ioo (-ε) ε ×ˢ U)
      (extChartAt I y).target := fun q hq ↦
    ((hα (extChartAt I y q.2) (hcU hq.2)).2 q.1 hq.1).1.2.2
  have h3 : ContinuousOn (fun q : ℝ × M ↦ (extChartAt I y).symm (α (extChartAt I y q.2, q.1)))
      (Ioo (-ε) ε ×ˢ U) :=
    (continuousOn_extChartAt_symm y).comp h2 hm2
  exact h3.congr fun q hq ↦ (hmax hq.2).2 hq.1

/-- The maximal flow of a `C¹` field tangent to the boundary of a Hausdorff Banach manifold with
corners: near every point of the flow domain, the domain contains a neighbourhood and the flow is
continuous (Lang IV §2, Theorem 2.6, corners allowed). -/
lemma eventually_continuousAt_maximalIntegralCurve (hv : CMDiff 1 (T% v))
    (htan : IsTangentToBoundary v) {p : ℝ × M} (hp : p.1 ∈ maximalIntegralCurveDomain v p.2) :
    ∀ᶠ q in 𝓝 p, q.1 ∈ maximalIntegralCurveDomain v q.2 ∧
      ContinuousAt (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1) q := by
  obtain ⟨t₀, x₀⟩ := p
  set J := maximalIntegralCurveDomain v x₀ with hJ
  set P : ℝ → Prop := fun t ↦ ∀ᶠ q in 𝓝 ((t, x₀) : ℝ × M),
    q.1 ∈ maximalIntegralCurveDomain v q.2 ∧
      ContinuousAt (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1) q with hP
  have hPopen : IsOpen {t | P t} := by
    refine isOpen_iff_mem_nhds.2 fun t ht ↦ ?_
    have hcont : Continuous fun τ : ℝ ↦ ((τ, x₀) : ℝ × M) := continuous_id.prodMk continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (eventually_eventually_nhds.2 ht)
  have key : ∀ t ∈ J, ∃ η > (0 : ℝ), ∀ t₁, |t₁ - t| < η → P t₁ → P t := by
    intro t ht
    obtain ⟨ε, hε, U, hUo, hyU, hUD, hF⟩ :=
      exists_continuousOn_maximalIntegralCurve hv htan (maximalIntegralCurve v x₀ t)
    have hγ : ContinuousWithinAt (maximalIntegralCurve v x₀) J t :=
      (isMIntegralCurveOn_maximalIntegralCurve hv x₀).continuousWithinAt ht
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.1 (hγ.eventually_mem (hUo.mem_nhds hyU))
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun t₁ ht₁ hP₁ ↦ ?_⟩
    have ht₁J : t₁ ∈ J := (hP₁.self_of_nhds).1
    have ht₁U : maximalIntegralCurve v x₀ t₁ ∈ U :=
      hδU ⟨Metric.mem_ball.2 (by rw [Real.dist_eq]; exact ht₁.trans_le (min_le_left _ _)), ht₁J⟩
    have hslice : ∀ᶠ x in 𝓝 x₀, (t₁, x) ∈ {q : ℝ × M | q.1 ∈ maximalIntegralCurveDomain v q.2} ∧
        ContinuousAt (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1) (t₁, x) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hP₁
    have hcont₁ : ContinuousAt (fun x ↦ maximalIntegralCurve v x t₁) x₀ :=
      (hP₁.self_of_nhds.2).comp_of_eq (f := fun x : M ↦ ((t₁, x) : ℝ × M))
        (continuous_const.prodMk continuous_id).continuousAt rfl
    obtain ⟨N, hN, hNo, hx₀N⟩ := mem_nhds_iff.1 (hslice.and (hcont₁.eventually_mem
      (hUo.mem_nhds ht₁U)))
    have hrep : ∀ q ∈ Ioo (t₁ - ε) (t₁ + ε) ×ˢ N, q.1 ∈ maximalIntegralCurveDomain v q.2 ∧
        maximalIntegralCurve v q.2 q.1 =
          maximalIntegralCurve v (maximalIntegralCurve v q.2 t₁) (q.1 - t₁) := by
      rintro ⟨τ, x⟩ ⟨hτ, hx⟩
      have hxN := hN hx
      have hτ' : τ - t₁ ∈ Ioo (-ε) ε := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h := maximalIntegralCurve_add (t := τ - t₁) hv hxN.1.1 (hUD (mk_mem_prod hτ' hxN.2))
      rw [add_sub_cancel] at h
      exact ⟨h.1, h.2.symm⟩
    have hG : ∀ q ∈ Ioo (t₁ - ε) (t₁ + ε) ×ˢ N, ContinuousAt
        (fun q : ℝ × M ↦ maximalIntegralCurve v (maximalIntegralCurve v q.2 t₁) (q.1 - t₁)) q := by
      rintro ⟨τ, x⟩ ⟨hτ, hx⟩
      have hxN := hN hx
      have hτ' : τ - t₁ ∈ Ioo (-ε) ε := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hsl : ContinuousAt (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 t₁) (τ, x) :=
        (hxN.1.2).comp_of_eq (f := fun q : ℝ × M ↦ ((t₁, q.2) : ℝ × M))
          (continuous_const.prodMk continuous_snd).continuousAt rfl
      have hin : ContinuousAt
          (fun q : ℝ × M ↦ ((q.1 - t₁, maximalIntegralCurve v q.2 t₁) : ℝ × M)) (τ, x) :=
        ((continuous_fst.sub continuous_const).continuousAt).prodMk hsl
      have hout : ContinuousAt (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1)
          (τ - t₁, maximalIntegralCurve v x t₁) :=
        hF.continuousAt ((isOpen_Ioo.prod hUo).mem_nhds ⟨hτ', hxN.2⟩)
      exact hout.comp_of_eq hin rfl
    have hNt : Ioo (t₁ - ε) (t₁ + ε) ×ˢ N ∈ 𝓝 ((t, x₀) : ℝ × M) := by
      have h := ht₁.trans_le (min_le_right _ _)
      rw [abs_lt] at h
      exact (isOpen_Ioo.prod hNo).mem_nhds ⟨⟨by linarith [h.2], by linarith [h.1]⟩, hx₀N⟩
    filter_upwards [eventually_mem_nhds_iff.2 hNt] with q hq
    refine ⟨(hrep q (mem_of_mem_nhds hq)).1, ?_⟩
    exact (hG q (mem_of_mem_nhds hq)).congr_of_eventuallyEq
      (eventually_of_mem hq fun q' hq' ↦ (hrep q' hq').2)
  have hsub : J ⊆ {t | P t} := by
    refine (isPreconnected_maximalIntegralCurveDomain v x₀).subset_of_closure_inter_subset hPopen
      ⟨0, zero_mem_maximalIntegralCurveDomain v x₀, ?_⟩ fun t ⟨htc, htJ⟩ ↦ ?_
    · obtain ⟨ε, hε, U, hUo, hyU, hUD, hF⟩ :=
        exists_continuousOn_maximalIntegralCurve hv htan x₀
      have hmem : Ioo (-ε) ε ×ˢ U ∈ 𝓝 (((0 : ℝ), x₀) : ℝ × M) :=
        (isOpen_Ioo.prod hUo).mem_nhds ⟨⟨neg_lt_zero.2 hε, hε⟩, hyU⟩
      filter_upwards [eventually_mem_nhds_iff.2 hmem] with q hq
      exact ⟨hUD (mem_of_mem_nhds hq), hF.continuousAt hq⟩
    · obtain ⟨η, hη, h⟩ := key t htJ
      obtain ⟨t₁, ht₁, hP₁⟩ := mem_closure_iff_nhds.1 htc _ (Metric.ball_mem_nhds t hη)
      exact h t₁ (by rw [← Real.dist_eq]; exact ht₁) hP₁
  exact hsub hp

/-- The flow domain of a `C¹` field tangent to the boundary of a Hausdorff Banach manifold with
corners is open (Lang IV §2, Theorem 2.6). Beats Lang (no boundary) by allowing corners: tangency to
the boundary replaces the absence of boundary. -/
lemma isOpen_maximalIntegralCurveDomain (hv : CMDiff 1 (T% v)) (htan : IsTangentToBoundary v) :
    IsOpen {q : ℝ × M | q.1 ∈ maximalIntegralCurveDomain v q.2} :=
  isOpen_iff_mem_nhds.2 fun _ hp ↦
    (eventually_continuousAt_maximalIntegralCurve hv htan hp).mono fun _ h ↦ h.1

/-- The maximal flow of a `C¹` field tangent to the boundary of a Hausdorff Banach manifold with
corners is continuous on its domain. -/
lemma continuousOn_maximalIntegralCurve (hv : CMDiff 1 (T% v)) (htan : IsTangentToBoundary v) :
    ContinuousOn (fun q : ℝ × M ↦ maximalIntegralCurve v q.2 q.1)
      {q : ℝ × M | q.1 ∈ maximalIntegralCurveDomain v q.2} := fun _ hp ↦
  (eventually_continuousAt_maximalIntegralCurve hv htan hp).self_of_nhds.2.continuousWithinAt

end Boundary

/-- A complete field points into the model range in both directions at every point: tangency to
the boundary is forced by completeness, each orbit being a curve in the model range through the
point in both time directions. -/
lemma Manifold.isTangentToBoundary_of_isMComplete [IsManifold I 1 M] [T2Space M]
    (hv : CMDiff 1 (T% v)) (hc : IsMComplete v) : IsTangentToBoundary v := fun x ↦ by
  set γ := maximalIntegralCurve v x with hγdef
  have hD : maximalIntegralCurveDomain v x = univ := hc.maximalIntegralCurveDomain_eq_univ x
  have hγ : IsMIntegralCurveAt γ v 0 :=
    (isMIntegralCurveOn_maximalIntegralCurve hv x).isMIntegralCurveAt (hD ▸ univ_mem)
  have hγ0 : γ 0 = x := maximalIntegralCurve_zero v x
  have hd := hγ.eventually_hasDerivAt.self_of_nhds
  rw [hγ0, tangentCoordChange_self (I := I) (x := x) (z := x) (v := v x)
    (mem_extChartAt_source x)] at hd
  set g : ℝ → E := extChartAt I x ∘ γ with hg
  have hd' : HasDerivAt g (@id E (v x)) 0 := hd
  have hgI (s : ℝ) : g s ∈ range I := by
    rw [hg, comp_apply, extChartAt_coe, comp_apply]
    exact mem_range_self _
  have hg0 : g 0 = extChartAt I x x := by rw [hg, comp_apply, hγ0]
  have hone : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    have h := sub_mem_posTangentConeAt_of_openSegment_subset (s := Ici (0 : ℝ)) (x := 0) (y := 1)
      (by rw [openSegment_eq_Ioo zero_lt_one]; exact Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self)
    rwa [sub_zero] at h
  have hneg : (-1 : ℝ) ∈ posTangentConeAt (Iic (0 : ℝ)) 0 := by
    have h := sub_mem_posTangentConeAt_of_openSegment_subset (s := Iic (0 : ℝ)) (x := 0) (y := -1)
      (by
        rw [openSegment_symm, openSegment_eq_Ioo (by norm_num : (-1 : ℝ) < 0)]
        exact Ioo_subset_Iio_self.trans Iio_subset_Iic_self)
    rwa [sub_zero] at h
  have h1 := hd'.hasFDerivAt.hasFDerivWithinAt.mapsTo_posTangentConeAt (s := Ici 0)
    (Eventually.of_forall hgI) hone
  have h2 := hd'.hasFDerivAt.hasFDerivWithinAt.mapsTo_posTangentConeAt (s := Iic 0)
    (Eventually.of_forall hgI) hneg
  have e1 : ContinuousLinearMap.toSpanSingleton ℝ (@id E (v x)) 1 = @id E (v x) := by
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have e2 : ContinuousLinearMap.toSpanSingleton ℝ (@id E (v x)) (-1) = -@id E (v x) := by
    rw [ContinuousLinearMap.toSpanSingleton_apply, neg_smul, one_smul]
  rw [hg0, e1] at h1
  rw [hg0, e2] at h2
  exact ⟨h1, h2⟩

/-!
## H. Completeness of compactly supported fields
-/

section Complete

variable [IsManifold I 1 M] [T2Space M]

/-- If every maximal integral curve is defined on `(-ε, ε)` for one `ε > 0`, the field is complete:
the group law extends the domain of every orbit by `ε` at each of its times. Beats Mathlib's
`exists_isMIntegralCurve_of_isMIntegralCurveOn` (no boundary) by allowing corners. -/
lemma isMComplete_of_forall_Ioo_subset (hv : CMDiff 1 (T% v)) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : M, Ioo (-ε) ε ⊆ maximalIntegralCurveDomain v x) : IsMComplete v := by
  refine (isMComplete_iff_forall_maximalIntegralCurveDomain_eq_univ hv).2 fun x ↦
    eq_univ_of_forall fun t ↦ ?_
  have hstep : ∀ τ ∈ maximalIntegralCurveDomain v x, ∀ σ ∈ Ioo (-ε) ε,
      τ + σ ∈ maximalIntegralCurveDomain v x := fun τ hτ σ hσ ↦
    (maximalIntegralCurve_add hv hτ (h (maximalIntegralCurve v x τ) hσ)).1
  have hnat : ∀ k : ℕ, k * (ε / 2) ∈ maximalIntegralCurveDomain v x ∧
      -(k * (ε / 2)) ∈ maximalIntegralCurveDomain v x := by
    intro k
    induction k with
    | zero => simpa using zero_mem_maximalIntegralCurveDomain v x
    | succ k ih =>
      have hσ : ε / 2 ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
      have hσ' : -(ε / 2) ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
      refine ⟨?_, ?_⟩
      · have := hstep _ ih.1 _ hσ
        rwa [Nat.cast_succ, add_mul, one_mul]
      · have := hstep _ ih.2 _ hσ'
        rwa [Nat.cast_succ, add_mul, one_mul, neg_add]
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / (ε / 2))
  have hk' : |t| ≤ k * (ε / 2) := ((div_lt_iff₀ (half_pos hε)).1 hk).le
  exact (ordConnected_maximalIntegralCurveDomain v x).out (hnat k).2 (hnat k).1
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- A compactly supported `C¹` field tangent to the boundary of a Hausdorff Banach manifold with
corners is complete (Lang IV §2, Corollary 2.4, with compact support in place of a compact
manifold, corners allowed): the local flows of finitely many points cover the support with one
time `ε`, and outside the support the field vanishes. Beats Mathlib PR #26395 (compact manifold
without boundary) by compact support and corners. -/
lemma isMComplete_of_hasCompactSupport [CompleteSpace E] (hv : CMDiff 1 (T% v))
    (htan : IsTangentToBoundary v) {K : Set M} (hK : IsCompact K) (hvK : ∀ x ∉ K, v x = 0) :
    IsMComplete v := by
  have hloc : ∀ y : M, ∃ ε > (0 : ℝ), ∃ U ∈ 𝓝 y, ∀ z ∈ U,
      Ioo (-ε) ε ⊆ maximalIntegralCurveDomain v z := fun y ↦ by
    obtain ⟨ε, hε, U, hUo, hyU, hUD, -⟩ :=
      exists_continuousOn_maximalIntegralCurve hv htan y
    exact ⟨ε, hε, U, hUo.mem_nhds hyU, fun z hz t ht ↦ hUD (mk_mem_prod ht hz)⟩
  choose ε hε U hU hUε using hloc
  obtain ⟨T, -, hTK⟩ := hK.elim_nhds_subcover U fun y _ ↦ hU y
  obtain ⟨ε₀, hε₀, hε₀T⟩ : ∃ ε₀ > (0 : ℝ), ∀ y ∈ T, ε₀ ≤ ε y := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · exact ⟨1, one_pos, by simp [hT]⟩
    · exact ⟨T.inf' hT ε, (Finset.lt_inf'_iff hT).2 fun y _ ↦ hε y,
        fun y hy ↦ Finset.inf'_le ε hy⟩
  refine isMComplete_of_forall_Ioo_subset hv hε₀ fun x ↦ ?_
  by_cases hx : x ∈ K
  · obtain ⟨y, hyT, hxy⟩ := mem_iUnion₂.1 (hTK hx)
    exact (Ioo_subset_Ioo (neg_le_neg (hε₀T y hyT)) (hε₀T y hyT)).trans (hUε y x hxy)
  · exact (subset_univ _).trans (eqOn_maximalIntegralCurve hv isPreconnected_univ (mem_univ 0) rfl
      ((isMIntegralCurve_const (hvK x hx)).isMIntegralCurveOn _)).1

end Complete
