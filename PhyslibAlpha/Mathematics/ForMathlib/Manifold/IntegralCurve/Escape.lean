/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Maximal

/-!
# Escape at a finite endpoint of the maximal flow

A compact set admits a common time of existence in both directions.

## i. Overview

If times on an orbit
approach an excluded time, the orbit must therefore eventually miss every compact set.
The estimate is uniform over the initial points, even on a Banach manifold with corners.

For a compact set of initial points, this characterizes compactness of the points reached
in bounded time while staying in a closed set. If every orbit leaves that set, compactness
holds without a time bound.

## ii. Key results

* `eventually_mem_maximalIntegralCurveDomain_and_mem`
* `exists_maximalIntegralCurve_endpoint_of_notMem`
* `isCompact_image_maximalIntegralCurve_iff`
* `isCompact_image_maximalIntegralCurve_of_forall_exit`

## iii. Table of contents

- A. Escape at a finite endpoint of the maximal flow

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Maximal`
-/

/-!
## A. Escape at a finite endpoint of the maximal flow
-/

public section

open Set Filter Manifold
open scoped Manifold Topology ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} [IsManifold I 1 M] [T2Space M] [CompleteSpace E]

/-- The maximal flow is defined and stays in an open set near a point of its domain: if `a` is a
time of the curve through `x` and its value lies in an open set `P`, the same holds near `x`. -/
lemma eventually_mem_maximalIntegralCurveDomain_and_mem (hv : CMDiff 1 (T% v))
    (htan : Manifold.IsTangentToBoundary v) {x : M} {a : ℝ}
    (ha : a ∈ maximalIntegralCurveDomain v x) {P : Set M} (hP : IsOpen P)
    (hx : maximalIntegralCurve v x a ∈ P) :
    ∀ᶠ z in 𝓝 x, a ∈ maximalIntegralCurveDomain v z ∧ maximalIntegralCurve v z a ∈ P := by
  have h := eventually_continuousAt_maximalIntegralCurve hv htan (p := (a, x)) ha
  have hc : Tendsto (fun z : M ↦ ((a, z) : ℝ × M)) (𝓝 x) (𝓝 (a, x)) :=
    (continuous_const.prodMk continuous_id).tendsto x
  exact (hc.eventually h).and
    ((h.self_of_nhds.2.tendsto.comp hc).eventually (hP.mem_nhds hx)) |>.mono fun _ h ↦ ⟨h.1.1, h.2⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {v : (x : M) → TangentSpace I x}

/-- **Uniform escape lemma.** If the time between a point of an orbit and an excluded
time tends to zero, the orbit points leave every compact set. Both times and even the
initial point may vary along the filter. -/
lemma tendsto_maximalIntegralCurve_cocompact (hv : CMDiff 1 (T% v))
    (htan : IsTangentToBoundary v) {α : Type*} {l : Filter α} {x : α → M} {s t : α → ℝ}
    (hs : ∀ᶠ a in l, s a ∈ maximalIntegralCurveDomain v (x a))
    (ht : ∀ᶠ a in l, t a ∉ maximalIntegralCurveDomain v (x a))
    (hst : Tendsto (fun a ↦ t a - s a) l (𝓝 0)) :
    Tendsto (fun a ↦ maximalIntegralCurve v (x a) (s a)) l (cocompact M) := by
  refine hasBasis_cocompact.tendsto_right_iff.mpr fun K hK ↦ ?_
  obtain ⟨U, V, hU, -, h0, hV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hK (isOpen_maximalIntegralCurveDomain hv htan)
    (by
      rintro ⟨_, y⟩ ⟨rfl : _ = (0 : ℝ), _⟩
      exact zero_mem_maximalIntegralCurveDomain v y)
  filter_upwards [hs, ht, hst.eventually (hU.eventually_mem (h0 rfl))] with a ha hb hu
  intro hk
  have hm : t a - s a ∈ maximalIntegralCurveDomain v (maximalIntegralCurve v (x a) (s a)) :=
    hUV (a := (t a - s a, maximalIntegralCurve v (x a) (s a))) ⟨hu, hV hk⟩
  rw [(maximalIntegralCurveDomain_maximalIntegralCurve hv ha).1, mem_ofPred, sub_add_cancel] at hm
  exact hb hm

/-- At a finite time the maximal integral curve escapes every compact set exactly when that
time is excluded. Approaching within the domain excludes the arbitrary value off the orbit. -/
lemma tendsto_maximalIntegralCurve_cocompact_iff (hv : CMDiff 1 (T% v))
    (htan : IsTangentToBoundary v) {x : M} {b : ℝ} :
    Tendsto (maximalIntegralCurve v x) (𝓝[maximalIntegralCurveDomain v x] b) (cocompact M) ↔
      b ∉ maximalIntegralCurveDomain v x := by
  constructor
  · intro h hb
    have he := hasBasis_cocompact.tendsto_right_iff.mp h {maximalIntegralCurve v x b}
      isCompact_singleton
    exact he.self_of_nhdsWithin hb rfl
  · intro hb
    refine tendsto_maximalIntegralCurve_cocompact hv htan (x := fun _ ↦ x)
      (s := id) (t := fun _ ↦ b) self_mem_nhdsWithin (Eventually.of_forall fun _ ↦ hb) ?_
    simpa only [sub_self] using (tendsto_const_nhds (x := b)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := b) (s := maximalIntegralCurveDomain v x)))

/-- A missed positive time gives a finite right endpoint. The maximal forward interval
is exactly half-open and the trajectory leaves every compact set as it approaches the end. -/
lemma exists_maximalIntegralCurve_endpoint_of_notMem (hv : CMDiff 1 (T% v))
    (htan : IsTangentToBoundary v) {x : M} {T : ℝ} (hT : 0 < T)
    (ht : T ∉ maximalIntegralCurveDomain v x) :
    ∃ b ∈ Ioc (0 : ℝ) T, maximalIntegralCurveDomain v x ∩ Ici 0 = Ico 0 b ∧
      Tendsto (maximalIntegralCurve v x) (𝓝[<] b) (cocompact M) := by
  let D := maximalIntegralCurveDomain v x
  have ho : IsOpen D := (isOpen_maximalIntegralCurveDomain hv htan).preimage
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ x))
  have h0 := zero_mem_maximalIntegralCurveDomain v x
  have hc := ordConnected_maximalIntegralCurveDomain v x
  have hle : T ∈ upperBounds D := fun _ ha ↦ le_of_not_gt fun h ↦
    ht (hc.out h0 ha ⟨hT.le, h.le⟩)
  have hlt : ∀ a ∈ D, a < sSup D := by
    intro a ha
    obtain ⟨u, hu, hau⟩ := ((ho.eventually_mem ha).filter_mono
      (nhdsWithin_le_nhds (s := Ioi a))).and self_mem_nhdsWithin |>.exists
    exact lt_of_lt_of_le hau (le_csSup ⟨T, hle⟩ hu)
  have he : D ∩ Ici 0 = Ico 0 (sSup D) := by
    ext a
    refine ⟨fun h ↦ ⟨h.2, hlt a h.1⟩, fun h ↦ ⟨?_, h.1⟩⟩
    obtain ⟨u, hu, hau⟩ := exists_lt_of_lt_csSup (s := D) ⟨0, h0⟩ h.2
    exact hc.out h0 hu ⟨h.1, hau.le⟩
  refine ⟨sSup D, ⟨hlt 0 h0, csSup_le ⟨0, h0⟩ hle⟩, he, ?_⟩
  have hm : D ∈ 𝓝[<] (sSup D) :=
    mem_of_superset (Ico_mem_nhdsLT (hlt 0 h0)) (he ▸ inter_subset_left)
  exact ((tendsto_maximalIntegralCurve_cocompact_iff hv htan).mpr
    (fun hb ↦ (hlt _ hb).false)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hm))

/-- The points reached from a compact set in bounded forward time without leaving a
closed set form a compact set exactly when no such orbit runs out of time while still
inside. The endpoint counts as a failure even if it equals the time bound. -/
lemma isCompact_image_maximalIntegralCurve_iff (hv : CMDiff 1 (T% v))
    (htan : IsTangentToBoundary v) {K A : Set M} (hK : IsCompact K) (hA : IsClosed A) (T : ℝ) :
    IsCompact ((fun p : ℝ × M ↦ maximalIntegralCurve v p.2 p.1) ''
      {p | p ∈ Icc 0 T ×ˢ K ∧ p.1 ∈ maximalIntegralCurveDomain v p.2 ∧
        MapsTo (maximalIntegralCurve v p.2) (Icc 0 p.1) A}) ↔
      ∀ x ∈ K, ∀ b ∈ Ioc (0 : ℝ) T, maximalIntegralCurveDomain v x ∩ Ici 0 = Ico 0 b →
        ¬ MapsTo (maximalIntegralCurve v x) (Ico 0 b) A := by
  let G := fun p : ℝ × M ↦ maximalIntegralCurve v p.2 p.1
  let D := {p : ℝ × M | p.1 ∈ maximalIntegralCurveDomain v p.2}
  let R := {p : ℝ × M | p ∈ Icc 0 T ×ˢ K ∧ p ∈ D ∧
    MapsTo (maximalIntegralCurve v p.2) (Icc 0 p.1) A}
  constructor
  · intro hc x hx b hb he hstay
    have hm : maximalIntegralCurveDomain v x ∈ 𝓝[<] b :=
      mem_of_superset (Ico_mem_nhdsLT hb.1) (he ▸ inter_subset_left)
    have hlim : Tendsto (maximalIntegralCurve v x) (𝓝[<] b) (cocompact M) := by
      refine ((tendsto_maximalIntegralCurve_cocompact_iff hv htan).mpr ?_).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hm))
      intro hd
      exact (he.subset ⟨hd, hb.1.le⟩).2.false
    obtain ⟨t, havoid, ht⟩ := ((hasBasis_cocompact.tendsto_right_iff.mp hlim _ hc).and
      (eventually_mem_set.mpr (Ico_mem_nhdsLT hb.1))).exists
    exact havoid ⟨(t, x), ⟨⟨⟨ht.1, ht.2.le.trans hb.2⟩, hx⟩, (he.symm.subset ht).1,
      hstay.mono_left (Icc_subset_Ico_right ht.2)⟩, rfl⟩
  intro h
  have hc : ContinuousOn G D := continuousOn_maximalIntegralCurve hv htan
  have ho : IsOpen D := isOpen_maximalIntegralCurveDomain hv htan
  have hR : IsClosed R := by
    refine isClosed_of_closure_subset fun p hp ↦ ?_
    have hp' : p ∈ Icc 0 T ×ˢ K :=
      closure_minimal (s := R) (fun _ hz ↦ hz.1) (isClosed_Icc.prod hK.isClosed) hp
    -- Truncate at the varying final time so the same argument includes the endpoint.
    have hstay (s : ℝ) (hs : s ∈ Icc 0 p.1) (hd : s ∈ maximalIntegralCurveDomain v p.2) :
        maximalIntegralCurve v p.2 s ∈ A := by
      let f := fun q : ℝ × M ↦ (min s q.1, q.2)
      have hf : Continuous f := (continuous_const.min continuous_fst).prodMk continuous_snd
      have he : f p = (s, p.2) := Prod.ext (min_eq_left hs.2) rfl
      have hfp : f p ∈ D := he.symm ▸ (hd : (s, p.2) ∈ D)
      have hlim := (hc.continuousAt (ho.mem_nhds hfp)).tendsto.comp (hf.tendsto p)
      rw [he] at hlim
      have hfreq := mem_closure_iff_frequently.mp hp
      refine hA.mem_of_frequently_of_tendsto (hfreq.mono ?_) hlim
      exact fun q hq ↦ hq.2.2 ⟨le_min hs.1 hq.1.1.1, min_le_right _ _⟩
    have hd : p.1 ∈ maximalIntegralCurveDomain v p.2 := by
      by_contra hn
      have h0 := zero_mem_maximalIntegralCurveDomain v p.2
      have hpos := lt_of_le_of_ne hp'.1.1 (fun e ↦ hn (e ▸ h0))
      obtain ⟨b, hb, he, -⟩ :=
        exists_maximalIntegralCurve_endpoint_of_notMem hv htan hpos hn
      exact h p.2 hp'.2 b ⟨hb.1, hb.2.trans hp'.1.2⟩ he fun s hs ↦
        hstay s ⟨hs.1, hs.2.le.trans hb.2⟩ (he.symm.subset hs).1
    exact ⟨hp', hd, fun s hs ↦ hstay s hs
      ((ordConnected_maximalIntegralCurveDomain v p.2).out
        (zero_mem_maximalIntegralCurveDomain v p.2) hd hs)⟩
  exact ((isCompact_Icc.prod hK).of_isClosed_subset hR fun _ hz ↦ hz.1).image_of_continuousOn
    (hc.mono fun _ hz ↦ hz.2.1)

/-- If every orbit from a compact set leaves a closed set at some forward time of
existence, all points reached before the first exit form a compact set. There is no
a priori time bound and the field need not be complete. -/
lemma isCompact_image_maximalIntegralCurve_of_forall_exit (hv : CMDiff 1 (T% v))
    (htan : IsTangentToBoundary v) {K A : Set M} (hK : IsCompact K) (hA : IsClosed A)
    (hex : ∀ x ∈ K, ∃ t ∈ maximalIntegralCurveDomain v x, 0 ≤ t ∧
      maximalIntegralCurve v x t ∉ A) :
    IsCompact ((fun p : ℝ × M ↦ maximalIntegralCurve v p.2 p.1) ''
      {p | p ∈ Ici 0 ×ˢ K ∧ p.1 ∈ maximalIntegralCurveDomain v p.2 ∧
        MapsTo (maximalIntegralCurve v p.2) (Icc 0 p.1) A}) := by
  let U := fun T : ℝ ↦ {x | ∃ t ∈ maximalIntegralCurveDomain v x, t ∈ Icc 0 T ∧
    maximalIntegralCurve v x t ∉ A}
  have ho (T : ℝ) : IsOpen (U T) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨t, ht, ht', hx⟩
    filter_upwards [eventually_mem_maximalIntegralCurveDomain_and_mem hv htan ht
      hA.isOpen_compl hx] with y hy
    exact ⟨t, hy.1, ht', hy.2⟩
  have hm : Monotone U := by
    rintro a b hab x ⟨t, ht, ht', hx⟩
    exact ⟨t, ht, ⟨ht'.1, ht'.2.trans hab⟩, hx⟩
  have hcov : K ⊆ ⋃ T, U T := by
    intro x hx
    obtain ⟨t, ht, h0, hn⟩ := hex x hx
    exact mem_iUnion.mpr ⟨t, t, ht, ⟨h0, le_rfl⟩, hn⟩
  obtain ⟨T, hT⟩ := hK.elim_directed_cover U ho hcov hm.directed_le
  have hc := (isCompact_image_maximalIntegralCurve_iff hv htan hK hA T).mpr (by
    intro x hx b _ he hstay
    obtain ⟨t, ht, h0, hn⟩ := hex x hx
    exact hn (hstay (he.subset ⟨ht, h0⟩)))
  refine Eq.mp (congrArg IsCompact (congrArg (Set.image _) ?_)) hc
  ext p
  refine ⟨fun h ↦ ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, fun h ↦ ⟨⟨⟨h.1.1, ?_⟩, h.1.2⟩, h.2⟩⟩
  obtain ⟨t, -, ht, hn⟩ := hT h.1.2
  exact le_of_not_gt fun hlt ↦ hn (h.2.2 ⟨ht.1, ht.2.trans hlt.le⟩)
