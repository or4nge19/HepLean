/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.CausalCompactness
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.GeodesicEscape
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Projection
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullGenerator
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Variation.Horismos
public import PhyslibAlpha.Mathematics.ForMathlib.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# The Penrose singularity theorem

In a connected spacetime with a noncompact Cauchy hypersurface, every nonempty compact
source has noncompact future horismos.

## i. Overview

The normalized future null normals of a trapped
surface form a compact family even for a non-Hausdorff parameter manifold. If they all entered
the chronological future, the geodesic spray would sweep out a compact set up to first entry.
Thus some normal generates the horismos throughout its maximal forward domain. This part of
the argument needs no curvature condition.

For a compact source in a globally hyperbolic spacetime the causal future is closed,
so its boundary equals the future horismos. Null convergence on this boundary alone
bounds the forward lifetime by one after normalization to initial expansion minus the
surface dimension. The right endpoint is excluded. The tangent lift escapes compact sets
and the geodesic eventually leaves the causal past of every compact set
(`PseudoRiemannian.TimeOrientation.exists_futureNullNormal_generating_frontier`).

The integral criteria also apply to disconnected spacetimes. It suffices that the
Cauchy slice in one component meeting the trapped surface be noncompact.
A weighted Ricci bound near a prescribed endpoint gives a lifetime bound. For incompleteness,
each complete generator need only admit one test function violating the inequality.
Two integrations of the curvature along the generator show that an eventual lower
bound on its ordinary integral, strictly above the initial expansion, suffices.
Einstein's equation transfers the pointwise theorem to null energy on the frontier
for every cosmological constant.

## ii. Key results

* `exists_normal_expAt_of_notMem_chronoFuture`
* `penrose`
* `penrose_of_not_isProperTimeFunction`
* `penrose_of_nullEnergy`

## iii. Table of contents

- A. The Penrose singularity theorem

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.CausalCompactness`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.GeodesicEscape`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Projection`
-/

/-!
## A. The Penrose singularity theorem
-/

public section

open Bundle Set Filter MeasureTheory Manifold
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace PseudoRiemannian.TimeOrientation

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ι : N → M} {o : TimeOrientation I M} {p q : M}

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "C" => TimeOrientation.coneStructure o

/-- At every interior preimage of a source point causally related to a distinct
event outside the chronological future of the source, there is a normal generator
to that event. Differentiability at that preimage suffices. -/
lemma exists_normal_expAt_of_notMem_chronoFuture [IsManifold J 1 N] {x : N}
    (hi : MDifferentiableAt J I ι x) (hx : J.IsInteriorPoint x)
    {P : Set M} (hP : ∀ᶠ z in 𝓝 x, ι z ∈ P)
    (hc : (C).CausalLE (ι x) q) (hn : q ∉ (C).chronoFuture P) (hne : ι x ≠ q) :
    ∃ k : TangentSpace I (ι x), o.IsFutureNullNormal J ι x k ∧
      k ∈ (Dg).expDomainAt (ι x) ∧ (Dg).expAt (ι x) k = q := by
  have hh : (C).Horismos (ι x) q := ⟨hc, fun h ↦ hn ⟨_, hP.self_of_nhds, h⟩⟩
  obtain ⟨k, hk, hnull, hd, he⟩ := exists_null_expAt_of_horismos hh hne
  obtain ⟨hg, h0⟩ := (Dg).isGeodesicOn_maximalGeodesic_Icc (v := ⟨ι x, k⟩) zero_lt_one hd
  refine ⟨k, ?_, hd, he⟩
  exact isFutureNullNormal_of_notMem_chronoFuture
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) hi hx hP
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hg hk hnull h0
    ((congrArg (· ∉ (C).chronoFuture P) he).mpr hn)

variable [IsManifold J 2 N]

/-- Every event on the future horismos off the immersed source is reached
normally by a maximal null geodesic. -/
lemma exists_normal_maximalGeodesic_of_mem_horismosFuture
    (hi : IsSpacelikeImmersion J I 2 ι) [BoundarylessManifold J N]
    (hq : q ∈ (C).horismosFuture (range ι)) (hne : q ∉ range ι) :
    ∃ (x : N) (k : TangentSpace I (ι x)) (b : ℝ),
      o.IsFutureNullNormal J ι x k ∧ 0 < b ∧ b ∈ (Dg).geodesicDomain ⟨ι x, k⟩ ∧
        (Dg).maximalGeodesic ⟨ι x, k⟩ b = q := by
  obtain ⟨_, ⟨x, rfl⟩, hc⟩ := hq.1
  obtain ⟨k, hk, hd, he⟩ := exists_normal_expAt_of_notMem_chronoFuture
    ((hi.contMDiff x).mdifferentiableAt two_ne_zero) BoundarylessManifold.isInteriorPoint
    (P := range ι) (Eventually.of_forall fun z ↦ ⟨z, rfl⟩) hc hq.2 (fun h ↦ hne ⟨x, h⟩)
  exact ⟨x, k, 1, hk, zero_lt_one, hd, he⟩

variable [FiniteDimensional ℝ F]

/-- For a trapped surface the same generator can be parametrized by the normal
whose initial expansion is minus the dimension of the surface. -/
lemma exists_normalized_generator_of_mem_horismosFuture
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hq : q ∈ (C).horismosFuture (range ι)) (hne : q ∉ range ι) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg,
      ∃ b : ℝ, 0 < b ∧ b ∈ (Dg).geodesicDomain ⟨ι z.proj, z.2⟩ ∧
        (Dg).maximalGeodesic ⟨ι z.proj, z.2⟩ b = q := by
  let _ := hP.boundarylessManifold
  obtain ⟨x, k, b, hk, hb, hdom, he⟩ :=
    exists_normal_maximalGeodesic_of_mem_horismosFuture hi hq hne
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  obtain ⟨z, hz, t, ht, hdom', he'⟩ := hP.exists_normalized_generator hi hk hb hdom
  exact ⟨z, hz, t, ht, hdom', he'.trans he⟩

/-- A noncompact future horismos of a trapped surface contains a whole maximal
forward normal geodesic. No curvature, Cauchy or completeness hypothesis is needed.
If every normal entered the chronological future, compactness of the normal data
would make the union of all their initial segments up to entry compact. -/
lemma exists_normalizedFutureNullNormal_mapsTo_horismosFuture
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hnc : ¬ IsCompact ((C).horismosFuture (range ι))) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg,
      MapsTo ((Dg).maximalGeodesic ⟨ι z.proj, z.2⟩)
        ((Dg).geodesicDomain ⟨ι z.proj, z.2⟩ ∩ Ici 0) ((C).horismosFuture (range ι)) := by
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  let K := o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg
  let L : Set (TangentBundle I M) := Pullback.lift ι '' K
  let A := (TotalSpace.proj : TangentBundle I M → M) ⁻¹' ((C).chronoFuture (range ι))ᶜ
  have hK : IsCompact K := hP.isCompact_normalizedFutureNullNormals hi
  have hL : IsCompact L := hK.image (Pullback.continuous_lift E (TangentSpace I) ι)
  have hc := FiberBundle.continuous_proj E (TangentSpace I : M → Type _)
  have ho := (C).isOpen_chronoFuture (range ι)
  have hA : IsClosed A := ho.isClosed_compl.preimage hc
  have hγ (v : TangentBundle I M) (hv : v ∈ L) :
      (C).IsCausalCurveOn ((Dg).maximalGeodesic v) ((Dg).geodesicDomain v) := by
    obtain ⟨z, hz, rfl⟩ := hv
    exact (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).isCausalCurveOn_maximalGeodesic
      ((mem_normalizedFutureNullNormals _ _).mp hz).1.mem_cone
  have hJ (v : TangentBundle I M) (hv : v ∈ L) {t : ℝ} (hd : t ∈ (Dg).geodesicDomain v)
      (ht : 0 ≤ t) : (Dg).maximalGeodesic v t ∈ (C).causalFuture (range ι) := by
    have hr := (hγ v hv).causalLE_of_le ((Dg).zero_mem_geodesicDomain v) hd ht
    rw [maximalGeodesic_zero] at hr
    obtain ⟨z, -, rfl⟩ := hv
    exact ⟨_, ⟨z.proj, rfl⟩, hr⟩
  by_contra hn
  have hex (v : TangentBundle I M) (hv : v ∈ L) :
      ∃ t ∈ (Dg).geodesicDomain v, 0 ≤ t ∧ maximalIntegralCurve (Dg).geodesicSpray v t ∉ A := by
    by_contra! hstay
    apply hn
    obtain ⟨z, hz, rfl⟩ := hv
    exact ⟨z, hz, fun t ht ↦ ⟨hJ _ (mem_image_of_mem _ hz) ht.1 ht.2, hstay t ht.1 ht.2⟩⟩
  have hR := isCompact_image_maximalIntegralCurve_of_forall_exit
    (Dg).contMDiff_geodesicSpray_one (isTangentToBoundary_of_boundaryless _) hL hA hex
  apply hnc
  refine Eq.mp (congrArg IsCompact ?_) ((hP.isCompact_range.diff ho).union (hR.image hc))
  apply Subset.antisymm
  · rintro y (⟨hy, hn⟩ | ⟨_, ⟨⟨t, v⟩, ⟨⟨ht, hv⟩, hd, hs⟩, rfl⟩, rfl⟩)
    · exact ⟨⟨_, hy, (C).causalLE_refl _⟩, hn⟩
    · exact ⟨hJ v hv hd ht, hs (right_mem_Icc.mpr ht)⟩
  intro y hy
  by_cases h : y ∈ range ι
  · exact Or.inl ⟨h, hy.2⟩
  obtain ⟨z, hz, t, ht, hd, rfl⟩ :=
    exists_normalized_generator_of_mem_horismosFuture hP hi hy h
  let v : TangentBundle I M := Pullback.lift ι z
  have hv : v ∈ L := mem_image_of_mem _ hz
  refine Or.inr ⟨_, ⟨(t, v), ⟨⟨ht.le, hv⟩, hd, ?_⟩, rfl⟩, rfl⟩
  intro s hs
  have hdom := ((Dg).ordConnected_geodesicDomain v).out
    ((Dg).zero_mem_geodesicDomain v) hd hs
  rintro ⟨x, hx, hxs⟩
  exact hy.2 ⟨x, hx, hxs.trans_causalLE o.isCausallyPlain_coneStructure
    ((hγ v hv).causalLE_of_le hdom hd hs.2)⟩

/-- A normalized generator staying on the horismos cannot reach time one if
null convergence holds there. Otherwise its open domain would include a later time. -/
lemma notMem_expDomain_of_mapsTo_horismosFuture
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    {z : TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))}
    (hz : letI := (hi.metric one_le_two).toPseudoInnerProductSpace
          z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg)
    (hγ : MapsTo ((Dg).maximalGeodesic ⟨ι z.proj, z.2⟩)
      ((Dg).geodesicDomain ⟨ι z.proj, z.2⟩ ∩ Ici 0) ((C).horismosFuture (range ι)))
    (hRic : ∀ y ∈ (C).horismosFuture (range ι), NonnegOnNullCone ((Dg).ricci y)) :
    (⟨ι z.proj, z.2⟩ : TangentBundle I M) ∉ (Dg).expDomain := by
  let v : TangentBundle I M := ⟨ι z.proj, z.2⟩
  intro hd
  have h1 : (1 : ℝ) ∈ (Dg).geodesicDomain v := hd
  obtain ⟨b, hb, ht⟩ := ((((Dg).isOpen_geodesicDomain v).eventually_mem h1).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 1))).and self_mem_nhdsWithin |>.exists
  have hlt : 1 < b := ht
  apply hlt.not_ge
  refine affine_time_le_one_of_nonnegOnNullCone hP hi hz hb
    (hγ ⟨hb, zero_le_one.trans hlt.le⟩) fun t h ↦ hRic _ (hγ ⟨?_, h.1.le⟩)
  exact ((Dg).ordConnected_geodesicDomain v).out ((Dg).zero_mem_geodesicDomain v) hb
    (Ioo_subset_Icc_self h)

/-- Under null convergence on the future horismos, it is compact if the
normalized null normals exist up to affine time one. No causality assumption
or completeness away from those segments enters. -/
lemma isCompact_horismosFuture_of_normalizedFutureNullNormals_subset_expDomain
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hRic : ∀ y ∈ (C).horismosFuture (range ι), NonnegOnNullCone ((Dg).ricci y))
    (hd : letI := (hi.metric one_le_two).toPseudoInnerProductSpace
          Pullback.lift ι '' o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg
            ⊆ (Dg).expDomain) :
    IsCompact ((C).horismosFuture (range ι)) := by
  by_contra hn
  obtain ⟨z, hz, hγ⟩ := exists_normalizedFutureNullNormal_mapsTo_horismosFuture hP hi hn
  exact notMem_expDomain_of_mapsTo_horismosFuture hP hi hz hγ hRic
    (hd (mem_image_of_mem _ hz))

section Incompleteness

variable {S : Set M}

/-- A compact source has noncompact future horismos if it meets even one
ambient component in which the Cauchy slice is noncompact. No connectedness
of the spacetime or the source is required. -/
lemma not_isCompact_horismosFuture (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S) {A : Set M}
    (hnc : ∃ x ∈ A, ¬ IsCompact (S ∩ connectedComponent x)) (hA : IsCompact A) :
    ¬ IsCompact (o.coneStructure.horismosFuture A) := by
  intro hE
  obtain ⟨x, hx, hn⟩ := hnc
  have : ParacompactSpace M := (Dg).paracompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hGH := hS.isGloballyHyperbolic o.isContinuous_coneStructure.toIsProper
    o.isCausallyPlain_coneStructure
  have hJ := hGH.isCausallySimple.isClosed_causalFuture hA
  have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  obtain ⟨T, hT⟩ := o.exists_contMDiffSection_mem_timecone 1
  apply hn
  exact hS.isCompact_inter_connectedComponent_of_isFutureTrapped T.contMDiff
    (isTangentToBoundary_of_boundaryless _) (fun y ↦ o.timecone_subset_timelike _ (hT y))
    hx hA (closure_minimal (o.coneStructure.chronoFuture_subset_causalFuture _) hJ) hE.closure

/-- Even completeness restricted to normalized trapped normals up to time one
is incompatible with a noncompact Cauchy hypersurface under null convergence. -/
lemma exists_normalizedFutureNullNormal_notMem_expDomain [PreconnectedSpace M]
    (hS : (C).IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hRic : ∀ y ∈ (C).horismosFuture (range ι), NonnegOnNullCone ((Dg).ricci y)) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg,
      (⟨ι z.proj, z.2⟩ : TangentBundle I M) ∉ (Dg).expDomain := by
  obtain ⟨x, hx⟩ := hP.nonempty_range
  obtain ⟨z, hz, hγ⟩ := exists_normalizedFutureNullNormal_mapsTo_horismosFuture hP hi
    (o.not_isCompact_horismosFuture hS ⟨x, hx, by simpa using hnc⟩ hP.isCompact_range)
  exact ⟨z, hz, notMem_expDomain_of_mapsTo_horismosFuture hP hi hz hγ hRic⟩

/-- Some future null normal to the trapped surface fails to reach affine time one. -/
lemma exists_futureNullNormal_notMem_expDomain [PreconnectedSpace M]
    (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι)
    (hRic : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      NonnegOnNullCone ((Dg).ricci y)) :
    ∃ x k, o.IsFutureNullNormal J ι x k ∧
      (⟨ι x, k⟩ : TangentBundle I M) ∉ (Dg).expDomain := by
  have hi := hP.isSpacelikeImmersion
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  obtain ⟨z, hz, hd⟩ :=
    exists_normalizedFutureNullNormal_notMem_expDomain hS hnc hP hi fun y hy ↦ hRic y (by
      rw [o.coneStructure.horismosFuture_eq_frontier_inter o.isCausallyPlain_coneStructure
        o.isContinuous_coneStructure.toIsProper.mem_closure_chronoPast] at hy
      exact hy.1)
  exact ⟨z.proj, z.2, ((mem_normalizedFutureNullNormals _ _).mp hz).1, hd⟩

/-- **Penrose with a weighted Ricci bound.** For a surface of dimension `d` with
initial expansion normalized to `-d`, a weighted Ricci integral of at least `d/B - d`
forces a forward lifetime of at most `B`. Only generators that stay on the boundary
need to be tested, and only at lengths arbitrarily close to `B` from above. -/
lemma exists_futureNullNormal_generating_frontier_of_integral_ricci_ge
    (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S)
    (hnc : ∃ x ∈ range ι, ¬ IsCompact (S ∩ connectedComponent x))
    (hP : o.IsClosedFutureTrappedSurface J ι)
    {B : ℝ} (hB : 0 < B)
    (hRic : let hi := hP.isSpacelikeImmersion
      letI := (hi.metric one_le_two).toPseudoInnerProductSpace
      ∀ z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg,
        let v : TangentBundle I M := ⟨ι z.proj, z.2⟩
        let γ := (Dg).maximalGeodesic v
        MapsTo γ ((Dg).geodesicDomain v ∩ Ici 0)
          (frontier (o.coneStructure.causalFuture (range ι))) →
        ∃ᶠ b in 𝓝[>] B, b ∈ (Dg).geodesicDomain v →
          let d : ℝ := Module.finrank ℝ F
          let T := fun t ↦ (velocityWithin I γ (Icc 0 b) t).2
          d / B - d ≤ ∫ t in (0 : ℝ)..b, (1 - t / b)^2 * (Dg).ricci (γ t) (T t) (T t)) :
    let hi := hP.isSpacelikeImmersion
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ x k, o.IsFutureNullNormal J ι x k ∧
      (hi.isIsometricImmersion one_le_two).nullExpansion Dg x k = -(Module.finrank ℝ F : ℝ) ∧
      ∃ b ∈ Ioc (0 : ℝ) B, (Dg).geodesicDomain ⟨ι x, k⟩ ∩ Ici 0 = Ico 0 b ∧
        MapsTo ((Dg).maximalGeodesic ⟨ι x, k⟩) (Ico 0 b)
          (frontier (o.coneStructure.causalFuture (range ι))) ∧
        Tendsto (velocity I ((Dg).maximalGeodesic ⟨ι x, k⟩)) (𝓝[<] b)
          (cocompact (TangentBundle I M)) ∧
        ∀ K : Set M, IsCompact K →
          ∀ᶠ t in 𝓝[<] b, (Dg).maximalGeodesic ⟨ι x, k⟩ t ∉ o.coneStructure.causalPast K := by
  let hi := hP.isSpacelikeImmersion
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  have : ParacompactSpace M := (Dg).paracompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hc := o.isContinuous_coneStructure.toIsProper
  have hGH := hS.isGloballyHyperbolic hc o.isCausallyPlain_coneStructure
  have hfront := o.coneStructure.horismosFuture_eq_frontier o.isCausallyPlain_coneStructure
    hc.mem_closure_chronoPast (hGH.isCausallySimple.isClosed_causalFuture hP.isCompact_range)
  obtain ⟨z, hz, hγ⟩ := exists_normalizedFutureNullNormal_mapsTo_horismosFuture hP hi
    (o.not_isCompact_horismosFuture hS hnc hP.isCompact_range)
  obtain ⟨hk, hθ⟩ := (mem_normalizedFutureNullNormals _ _).mp hz
  let v : TangentBundle I M := ⟨ι z.proj, z.2⟩
  have hd : B ∉ (Dg).geodesicDomain v := by
    intro hmem
    have htest := hRic z hz (by rwa [← hfront])
    have hopen := ((Dg).isOpen_geodesicDomain v).eventually_mem hmem
    obtain ⟨t, ht, hdom, hlt⟩ := (htest.and_eventually
      ((hopen.filter_mono (nhdsWithin_le_nhds (s := Ioi B))).and self_mem_nhdsWithin)).exists
    have hp : 0 < t := hB.trans hlt
    let _ := hP.boundarylessManifold
    obtain ⟨hg, h0⟩ := (Dg).isGeodesicOn_maximalGeodesic_Icc hp hdom
    let d : ℝ := Module.finrank ℝ F
    have hneg := hP.nullExpansion_neg hi hk
    rw [hθ] at hneg
    have hpos : 0 < d := neg_lt_zero.mp hneg
    have hle := affine_time_le_of_integral_ricci_ge (hi.isIsometricImmersion one_le_two)
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I)
      BoundarylessManifold.isInteriorPoint (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      hg hk h0 hP.finrank_eq (hγ ⟨hdom, hp.le⟩) (ε := d - d / B)
      (by
        rw [hθ, neg_neg]
        exact sub_lt_self _ (div_pos hpos hB))
      (by
        rw [neg_sub]
        exact ht hdom)
    rw [hθ, neg_neg, sub_sub_cancel, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _
      hpos.ne'] at hle
    exact (not_lt_of_ge hle) hlt
  obtain ⟨b, hb, he, hlim⟩ :=
    (Dg).exists_geodesicDomain_endpoint_of_notMem (v := v) hB hd
  refine ⟨z.proj, z.2, hk, hθ, b, hb, he, ?_, hlim, fun K hK ↦ ?_⟩
  · rw [← he, ← hfront]
    exact hγ
  refine hGH.eventually_notMem_causalPast_of_geodesic hb.1 he ?_ hK
  exact ((isPseudoMetricCompatible_pseudoLeviCivitaConnection I).isCausalCurveOn_maximalGeodesic
    (o := o) (v := v) hk.mem_cone).mono (he ▸ inter_subset_left) ordConnected_Ico

/-- **Quantitative Penrose theorem.** Normalize the initial expansion to minus the
dimension of the immersed surface. Null convergence on the boundary of its causal
future suffices. Some normal generates this boundary for its whole forward
affine lifetime at most one. Its tangent lift escapes every compact set at that endpoint.
The geodesic itself eventually leaves the causal past of every compact set. -/
lemma exists_futureNullNormal_generating_frontier [PreconnectedSpace M]
    (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι)
    (hRic : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      NonnegOnNullCone ((Dg).ricci y)) :
    let hi := hP.isSpacelikeImmersion
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ x k, o.IsFutureNullNormal J ι x k ∧
      (hi.isIsometricImmersion one_le_two).nullExpansion Dg x k = -(Module.finrank ℝ F : ℝ) ∧
      ∃ b ∈ Ioc (0 : ℝ) 1, (Dg).geodesicDomain ⟨ι x, k⟩ ∩ Ici 0 = Ico 0 b ∧
        MapsTo ((Dg).maximalGeodesic ⟨ι x, k⟩) (Ico 0 b)
          (frontier (o.coneStructure.causalFuture (range ι))) ∧
        Tendsto (velocity I ((Dg).maximalGeodesic ⟨ι x, k⟩)) (𝓝[<] b)
          (cocompact (TangentBundle I M)) ∧
        ∀ K : Set M, IsCompact K →
          ∀ᶠ t in 𝓝[<] b, (Dg).maximalGeodesic ⟨ι x, k⟩ t ∉ o.coneStructure.causalPast K := by
  obtain ⟨x, hx⟩ := hP.nonempty_range
  refine o.exists_futureNullNormal_generating_frontier_of_integral_ricci_ge hS
    ⟨x, hx, by simpa using hnc⟩ hP zero_lt_one ?_
  let hi := hP.isSpacelikeImmersion
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  dsimp only
  intro z hz hγ
  let v : TangentBundle I M := ⟨ι z.proj, z.2⟩
  have hk := ((mem_normalizedFutureNullNormals _ _).mp hz).1
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with b hb
  intro hdom
  have hp : 0 < b := zero_lt_one.trans hb
  obtain ⟨hg, h0⟩ := (Dg).isGeodesicOn_maximalGeodesic_Icc hp hdom
  rw [div_one, sub_self, intervalIntegral.integral_of_le hp.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ mul_nonneg (sq_nonneg _) ?_
  have hdt := ((Dg).ordConnected_geodesicDomain v).out ((Dg).zero_mem_geodesicDomain v)
    hdom (Ioo_subset_Icc_self ht)
  have hT := hg.isParallelOn_velocityWithin
  exact hRic _ (hγ ⟨hdt, ht.1.le⟩) _
    (((isPseudoMetricCompatible_pseudoLeviCivitaConnection I).inner_eq_of_isParallelOn
      ordConnected_Icc hT hT (left_mem_Icc.mpr hp.le) (Ioo_subset_Icc_self ht)).trans
        ((pseudoInner_eq_of_tangentBundle_eq h0 h0).trans hk.pseudoInner_self))

/-- **Quantitative Penrose theorem for Einstein's equation.** Both the field equation
and the null energy condition are needed only on the boundary of the causal future.
The cosmological term vanishes on the null cone. -/
lemma exists_futureNullNormal_generating_frontier_of_nullEnergy [PreconnectedSpace M]
    (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι)
    {Λ κ : ℝ} {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (he : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      (Dg).einsteinTensor y +
        (Λ • pseudoInnerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) = κ • T y)
    (hκ : 0 ≤ κ) (hT : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      NonnegOnNullCone (T y)) :
    let hi := hP.isSpacelikeImmersion
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ∃ x k, o.IsFutureNullNormal J ι x k ∧
      (hi.isIsometricImmersion one_le_two).nullExpansion Dg x k = -(Module.finrank ℝ F : ℝ) ∧
      ∃ b ∈ Ioc (0 : ℝ) 1, (Dg).geodesicDomain ⟨ι x, k⟩ ∩ Ici 0 = Ico 0 b ∧
        MapsTo ((Dg).maximalGeodesic ⟨ι x, k⟩) (Ico 0 b)
          (frontier (o.coneStructure.causalFuture (range ι))) ∧
        Tendsto (velocity I ((Dg).maximalGeodesic ⟨ι x, k⟩)) (𝓝[<] b)
          (cocompact (TangentBundle I M)) ∧
        ∀ K : Set M, IsCompact K →
          ∀ᶠ t in 𝓝[<] b, (Dg).maximalGeodesic ⟨ι x, k⟩ t ∉ o.coneStructure.causalPast K := by
  exact o.exists_futureNullNormal_generating_frontier hS hnc hP
    fun y hy ↦ CovariantDerivative.nullConvergence_of_nullEnergy (he y hy) hκ (hT y hy)

/-- **Penrose with a variable test function.** Each complete normalized generator of
the future horismos need only admit a single segment and a scalar test field violating
the index bound. Neither the length nor the test function has to be chosen uniformly. -/
lemma penrose_of_integral_ricci_gt (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S)
    (hnc : ∃ x ∈ range ι, ¬ IsCompact (S ∩ connectedComponent x))
    (hP : o.IsClosedFutureTrappedSurface J ι)
    (hRic : let hi := hP.isSpacelikeImmersion
      letI := (hi.metric one_le_two).toPseudoInnerProductSpace
      ∀ z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg,
        let v : TangentBundle I M := ⟨ι z.proj, z.2⟩
        let γ := (Dg).maximalGeodesic v
        Ici (0 : ℝ) ⊆ (Dg).geodesicDomain v →
        MapsTo γ (Ici 0) (o.coneStructure.horismosFuture (range ι)) →
        ∃ b : ℝ, 0 < b ∧ ∃ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc 0 b) ∧ f b = 0 ∧
          let d : ℝ := Module.finrank ℝ F
          let T := fun t ↦ (velocityWithin I γ (Icc 0 b) t).2
          (f 0)^2 * -d + d * (∫ t in (0 : ℝ)..b, (derivWithin f (Icc 0 b) t)^2) <
            ∫ t in (0 : ℝ)..b, (f t)^2 * (Dg).ricci (γ t) (T t) (T t)) :
    ¬ o.IsFutureNullComplete := by
  intro hc
  let hi := hP.isSpacelikeImmersion
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  let _ := hP.boundarylessManifold
  obtain ⟨z, hz, hγ⟩ := exists_normalizedFutureNullNormal_mapsTo_horismosFuture hP hi
    (o.not_isCompact_horismosFuture hS hnc hP.isCompact_range)
  obtain ⟨hk, hθ⟩ := (mem_normalizedFutureNullNormals _ _).mp hz
  have hd := hc ⟨ι z.proj, z.2⟩ hk.mem_cone ⟨hk.pseudoInner_self, hk.ne_zero⟩
  obtain ⟨b, hb, f, hf, hfb, hlt⟩ := hRic z hz hd (fun _ ht ↦ hγ ⟨hd ht, ht⟩)
  obtain ⟨hg, h0⟩ := (Dg).isGeodesicOn_maximalGeodesic_Icc hb (hd hb.le)
  have hle := integral_ricci_le_of_horismos (hi.isIsometricImmersion one_le_two)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I)
    BoundarylessManifold.isInteriorPoint (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    hg hk h0 hP.finrank_eq (hγ ⟨hd hb.le, hb.le⟩) f hf hfb
  rw [hθ] at hle
  exact hlt.not_ge hle

/-- **Penrose with averaged null convergence.** Along each complete normalized
generator of the horismos, suppose the unweighted integral of null Ricci curvature
eventually stays above some number strictly greater than the initial expansion.
The lower bound may depend on the generator. No limit of the integral is required. -/
lemma penrose_of_eventually_le_integral_ricci (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S)
    (hnc : ∃ x ∈ range ι, ¬ IsCompact (S ∩ connectedComponent x))
    (hP : o.IsClosedFutureTrappedSurface J ι)
    (hRic : let hi := hP.isSpacelikeImmersion
      letI := (hi.metric one_le_two).toPseudoInnerProductSpace
      ∀ z ∈ o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg,
        let v : TangentBundle I M := ⟨ι z.proj, z.2⟩
        let γ := (Dg).maximalGeodesic v
        Ici (0 : ℝ) ⊆ (Dg).geodesicDomain v →
        MapsTo γ (Ici 0) (o.coneStructure.horismosFuture (range ι)) →
        let T := fun t ↦ (velocity I γ t).2
        ∃ c : ℝ, -(Module.finrank ℝ F : ℝ) < c ∧
          ∀ᶠ b in atTop, c ≤ ∫ t in (0 : ℝ)..b, (Dg).ricci (γ t) (T t) (T t)) :
    ¬ o.IsFutureNullComplete := by
  apply o.penrose_of_integral_ricci_gt hS hnc hP
  dsimp only
  intro z hz hd hγ
  let v : TangentBundle I M := ⟨ι z.proj, z.2⟩
  let γ := (Dg).maximalGeodesic v
  let R (t : ℝ) := (Dg).ricci (γ t) (velocity I γ t).2 (velocity I γ t).2
  have hR : ContinuousOn R (Ici 0) := by
    have hopen := (Dg).isOpen_geodesicDomain v
    have hg := ((Dg).isGeodesicOn_maximalGeodesic v
      ⟨0, hd le_rfl, 1, hd zero_le_one, zero_ne_one⟩).1
    have hs := hg.contMDiffOn_one hopen.uniqueDiffOn
    intro t ht
    have hv : ContMDiffAt 𝓘(ℝ) I.tangent 0 (velocity I γ) t :=
      (hs.contMDiffAt (hopen.mem_nhds (hd ht))).velocity (by norm_num)
    exact (Dg).continuousWithinAt_ricci_apply_apply (J := 𝓘(ℝ)) (f := γ)
      hv.contMDiffWithinAt hv.contMDiffWithinAt
  obtain ⟨c, hc, h⟩ := hRic z hz hd hγ
  obtain ⟨K, hK⟩ := intervalIntegral.exists_le_integral_one_sub_div_sq_mul hR h
  let d : ℝ := Module.finrank ℝ F
  have hpos : 0 < c + d := neg_lt_iff_pos_add.mp hc
  obtain ⟨b, hb, hgt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_gt_atTop ((K + d) / (c + d)))).exists
  refine ⟨b, hb, fun t ↦ 1 - t / b, by fun_prop, by simp [hb.ne'], ?_⟩
  dsimp only
  rw [zero_div, sub_zero, one_pow, one_mul, integral_sq_derivWithin_one_sub_div hb,
    ← mul_div_assoc, mul_one]
  refine lt_of_lt_of_le ?_ ((hK b hb).trans_eq ?_)
  · have hlt : (K + d) / b < c + d := by
      rw [div_lt_iff₀ hb, mul_comm]
      exact (div_lt_iff₀ hpos).mp hgt
    rw [add_div] at hlt
    unfold d at hlt
    linarith
  rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [velocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

variable [PreconnectedSpace M]

/-- The quantitative singularity theorem for either a noncompact Cauchy hypersurface
or Cauchy levels of a time function that fails to be proper into its image.
The same normal witnesses both incompleteness and escape at the finite endpoint. -/
lemma penrose_quantitative (o : TimeOrientation I M)
    (hP : o.IsClosedFutureTrappedSurface J ι)
    (hRic : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      NonnegOnNullCone ((pseudoLeviCivitaConnection I M).ricci y))
    (hglobal : (∃ S, o.coneStructure.IsCauchyHypersurface S ∧ ¬ IsCompact S) ∨
      ∃ T, o.coneStructure.IsTimeFunction T ∧ o.coneStructure.HasCauchyLevels T ∧
        ¬ o.coneStructure.IsProperTimeFunction T) :
    let D := pseudoLeviCivitaConnection I M
    let hi := hP.isSpacelikeImmersion
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    ¬ o.IsFutureNullComplete ∧
      ∃ x k, o.IsFutureNullNormal J ι x k ∧
        (hi.isIsometricImmersion one_le_two).nullExpansion D x k = -(Module.finrank ℝ F : ℝ) ∧
        (⟨ι x, k⟩ : TangentBundle I M) ∉ D.expDomain ∧
        ∃ b ∈ Ioc (0 : ℝ) 1, D.geodesicDomain ⟨ι x, k⟩ ∩ Ici 0 = Ico 0 b ∧
          MapsTo (D.maximalGeodesic ⟨ι x, k⟩) (Ico 0 b)
            (frontier (o.coneStructure.causalFuture (range ι))) ∧
          Tendsto (velocity I (D.maximalGeodesic ⟨ι x, k⟩)) (𝓝[<] b)
            (cocompact (TangentBundle I M)) ∧
          ∀ K : Set M, IsCompact K →
            ∀ᶠ t in 𝓝[<] b, D.maximalGeodesic ⟨ι x, k⟩ t ∉ o.coneStructure.causalPast K := by
  let D := pseudoLeviCivitaConnection I M
  have : SigmaCompactSpace M := D.sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hc := o.isContinuous_coneStructure.toIsProper
  obtain ⟨S, hS, hnc⟩ := hglobal.elim id fun ⟨_, ht, hl, hn⟩ ↦
    (ht.not_isProperTimeFunction_iff_exists_noncompact_cauchy hc.isClosedConeBundle
      (fun y ↦ ⟨closure_nonempty_iff.mp ⟨y, hc.mem_closure_chronoPast y⟩,
        closure_nonempty_iff.mp ⟨y, hc.mem_closure_chronoFuture y⟩⟩)
      o.isCausallyPlain_coneStructure hl).mp hn
  obtain ⟨x, k, hk, hθ, b, hb, he, hfront, hlim, hpast⟩ :=
    o.exists_futureNullNormal_generating_frontier hS hnc hP hRic
  have hd : (⟨ι x, k⟩ : TangentBundle I M) ∉ D.expDomain := by
    intro hm
    have h1 : (1 : ℝ) ∈ D.geodesicDomain ⟨ι x, k⟩ ∩ Ici 0 := ⟨hm, zero_le_one⟩
    rw [he] at h1
    exact hb.2.not_gt h1.2
  refine ⟨fun h ↦ hd ?_, x, k, hk, hθ, hd, b, hb, he, hfront, hlim, hpast⟩
  exact h ⟨ι x, k⟩ hk.mem_cone ⟨hk.pseudoInner_self, hk.ne_zero⟩ zero_le_one

/-- **Penrose singularity theorem.** Null convergence on the boundary of the causal
future of a closed future trapped surface and a noncompact Cauchy hypersurface
force future null geodesic incompleteness. -/
lemma penrose (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι)
    (hRic : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      NonnegOnNullCone ((Dg).ricci y)) :
    ¬ o.IsFutureNullComplete :=
  (o.penrose_quantitative hP hRic (.inl ⟨S, hS, hnc⟩)).1

/-- Penrose's conclusion for a time function with Cauchy levels. Properness is
tested in the image so that a bounded reparametrization cannot create a spurious
noncompact slice. The time coordinate need not be smooth or surjective. -/
lemma penrose_of_not_isProperTimeFunction (o : TimeOrientation I M) {T : M → ℝ}
    (ht : o.coneStructure.IsTimeFunction T) (hl : o.coneStructure.HasCauchyLevels T)
    (hn : ¬ o.coneStructure.IsProperTimeFunction T)
    (hP : o.IsClosedFutureTrappedSurface J ι)
    (hRic : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      NonnegOnNullCone ((Dg).ricci y)) :
    ¬ o.IsFutureNullComplete :=
  (o.penrose_quantitative hP hRic (.inr ⟨T, ht, hl, hn⟩)).1

/-- A solution of Einstein's equation with nonnegative coupling and null energy
on the boundary of the causal future of the trapped surface is future null incomplete. -/
lemma penrose_of_nullEnergy (o : TimeOrientation I M)
    (hS : o.coneStructure.IsCauchyHypersurface S) (hnc : ¬ IsCompact S)
    (hP : o.IsClosedFutureTrappedSurface J ι)
    {Λ κ : ℝ} {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (he : SatisfiesEinstein I M Λ κ T)
    (hκ : 0 ≤ κ) (hT : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      NonnegOnNullCone (T y)) :
    ¬ o.IsFutureNullComplete :=
  o.penrose hS hnc hP fun y hy ↦ he.nullConvergence_of_nullEnergy hκ (hT y hy)

end Incompleteness

end PseudoRiemannian.TimeOrientation
