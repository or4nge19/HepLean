/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.SubmanifoldExpansion
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeOrientation
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# Spacelike immersions, future null normals and trapped surfaces

A **spacelike immersion** `ι : N → M` into a pseudo-Riemannian manifold is a map whose pullback
form `ι^* g` is negative definite: every nonzero tangent vector of `N` goes to a spacelike vector
(`⟪v, v⟫ < 0` in the signature `(+, -, …, -)`).

## i. Overview

The pullback form is then a metric on `N`
(`IsSpacelikeImmersion.metric`), for which `ι` is an isometric immersion.

For a time orientation of a Lorentzian `M`, a **future null normal** of `ι` at `p` is a vector of
`T_{ι p} M` in the future causal cone, null, and orthogonal to `dι (T_p N)`. A **closed future
trapped surface** (O'Neill, Definition 14.60) is a compact, nonempty, boundaryless `N` of
codimension two, immersed spacelike, whose expansion `θ_p(k)`
(`PseudoRiemannian.IsIsometricImmersion.nullExpansion`) for the induced metric and the
Levi-Civita connection of `M` is negative along every future null normal.

For a connection `∇` on `TM`, the future null normals normalized by `θ_p(k) = -dim N` project
properly to `N` if expansion never vanishes on future null normals. The target `M` is Hausdorff.
The parameter manifold `N` can be non-Hausdorff, have boundary, and have any codimension.
In particular, compactness of `N` gives the compactness used by Penrose's theorem.

* `PseudoRiemannian.IsSpacelikeImmersion J I r ι`: a `C^r` map with negative definite `ι^* g`.
* `PseudoRiemannian.IsSpacelikeImmersion.metric`: the induced metric `ι^* g`.
* `PseudoRiemannian.TimeOrientation.IsFutureNullNormal`: a future null normal at a point.
* `PseudoRiemannian.TimeOrientation.IsClosedFutureTrappedSurface`: a closed future trapped
  surface.
* `PseudoRiemannian.TimeOrientation.normalizedFutureNullNormals`: the future null normals with
  `θ_p(k) = -dim N`, a subset of the pullback bundle `ι^* TM`.

**Conventions**

The signature is `(+, -, …, -)`: timelike vectors have `0 < ⟪v, v⟫`, spacelike ones `⟪v, v⟫ < 0`.
O'Neill uses `(-, +, …, +)`; his statements transfer by `g ↦ -g`.

## ii. Key results

* `PseudoRiemannian.IsSpacelikeImmersion.isIsometricImmersion`: `ι` is an isometric immersion
  for the induced metric.
* `TimeOrientation.isClosed_setOf_isFutureNullNormal_or_eq_zero`: closedness for any `C¹` map.
* `TimeOrientation.isProperMap_proj_normalizedFutureNullNormals`: properness over the source.
* `PseudoRiemannian.TimeOrientation.existsUnique_pos_smul_mem_normalizedFutureNullNormals`: every
  future null normal of negative expansion has a unique normalized positive multiple.
* `PseudoRiemannian.TimeOrientation.isCompact_normalizedFutureNullNormals`: **the normalized
  future null normals of a compact immersion with negative expansion form a compact set.**
* `TimeOrientation.IsClosedFutureTrappedSurface.isCompact_normalizedFutureNullNormals`: the case of
  a closed future trapped surface.

Differs from PaperLib's `IsClosedTrappedSurface` in fixing the Levi-Civita connection where theirs
takes an arbitrary connection, in quantifying over pointwise future null normals where theirs takes
an ordered global null pair, and in allowing immersions where theirs requires an embedding; the
compactness theorem needs neither codimension two nor a boundaryless source.

## iii. Table of contents

- A. Spacelike immersions
- B. Future null normals
- C. Closed future trapped surfaces
- D. Normalized future null normals

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 14 (Definition 14.60 and Theorem 14.61).
* Michael Kunzinger, Roland Steinbauer, James A. Vickers, *The Penrose singularity theorem in
  regularity C^{1,1}*, Classical Quantum Gravity 32 (2015).
-/

public section

open Bundle Set Filter Module PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {ι : N → M} {r : ℕ∞ω}

/-!
## A. Spacelike immersions
-/

variable (J I) in
/-- A `C^r` **spacelike immersion**: a `C^r` map whose pullback form is negative definite, so that
`dι` sends every nonzero tangent vector to a spacelike vector (`⟪v, v⟫ < 0`). The differential is
then injective and the pullback form nondegenerate. -/
@[expose] def IsSpacelikeImmersion (r : ℕ∞ω) (ι : N → M) : Prop :=
  ContMDiff J I r ι ∧ ∀ p (u : TangentSpace J p), u ≠ 0 → pullbackForm J I ι p u u < 0

lemma isSpacelikeImmersion_iff : IsSpacelikeImmersion J I r ι ↔
    ContMDiff J I r ι ∧ ∀ p (u : TangentSpace J p), u ≠ 0 →
      pseudoInner ℝ (mfderiv J I ι p u) (mfderiv J I ι p u) < 0 := by
  simp only [IsSpacelikeImmersion, pullbackForm_apply]

namespace IsSpacelikeImmersion

lemma contMDiff (hi : IsSpacelikeImmersion J I r ι) : ContMDiff J I r ι :=
  And.left hi

/-- A spacelike immersion sends nonzero vectors to spacelike vectors. -/
lemma pseudoInner_mfderiv_neg (hi : IsSpacelikeImmersion J I r ι) {p : N}
    {u : TangentSpace J p} (hu : u ≠ 0) :
    pseudoInner ℝ (mfderiv J I ι p u) (mfderiv J I ι p u) < 0 :=
  (isSpacelikeImmersion_iff.1 hi).2 p u hu

lemma of_le {s : ℕ∞ω} (hi : IsSpacelikeImmersion J I r ι) (hsr : s ≤ r) :
    IsSpacelikeImmersion J I s ι :=
  ⟨hi.contMDiff.of_le hsr, And.right hi⟩

/-- The pullback form of a spacelike immersion is nondegenerate. -/
lemma nondegenerate (hi : IsSpacelikeImmersion J I r ι) (p : N) (u : TangentSpace J p)
    (hu : ∀ w, pullbackForm J I ι p u w = 0) : u = 0 := by
  by_contra h
  exact (And.right hi p u h).ne (hu u)

/-- The differential of a spacelike immersion is injective. -/
lemma injective_mfderiv (hi : IsSpacelikeImmersion J I r ι) (p : N) :
    Function.Injective (mfderiv J I ι p) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ hi.nondegenerate p u fun w ↦ ?_
  rw [pullbackForm_apply, hu, pseudoInner_zero_left]

variable [FiniteDimensional ℝ F] [IsManifold J 1 N] [IsManifold I 1 M]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]

/-- The metric `ι^* g` induced by a spacelike immersion of class `C^r`, `1 ≤ r`, a `C⁰` metric
on `N`; it is negative definite (`pseudoInner_metric_neg`). -/
@[expose] noncomputable def metric (hi : IsSpacelikeImmersion J I r ι) (hr : 1 ≤ r) :
    PseudoRiemannianMetric J 0 N :=
  haveI : IsManifold J (0 + 1) N := by norm_num; infer_instance
  Bundle.ContMDiffPseudoRiemannianMetric.pullback ι (hi.contMDiff.of_le (by simpa using hr))
    hi.nondegenerate

lemma pseudoInner_metric (hi : IsSpacelikeImmersion J I r ι) (hr : 1 ≤ r) (p : N)
    (u v : TangentSpace J p) :
    letI := (hi.metric hr).toPseudoInnerProductSpace
    pseudoInner ℝ u v = pseudoInner ℝ (mfderiv J I ι p u) (mfderiv J I ι p v) :=
  haveI : IsManifold J (0 + 1) N := by norm_num; infer_instance
  Bundle.ContMDiffPseudoRiemannianMetric.inner_pullback (n := 0) _ _ p u v

/-- The induced metric of a spacelike immersion is negative definite. -/
lemma pseudoInner_metric_neg (hi : IsSpacelikeImmersion J I r ι) (hr : 1 ≤ r) {p : N}
    {u : TangentSpace J p} (hu : u ≠ 0) :
    letI := (hi.metric hr).toPseudoInnerProductSpace
    pseudoInner ℝ u u < 0 := by
  rw [hi.pseudoInner_metric hr]
  exact hi.pseudoInner_mfderiv_neg hu

/-- A spacelike immersion is an isometric immersion for its induced metric. -/
lemma isIsometricImmersion (hi : IsSpacelikeImmersion J I r ι) (hr : 1 ≤ r) :
    letI := (hi.metric hr).toPseudoInnerProductSpace
    IsIsometricImmersion J I r ι :=
  letI := (hi.metric hr).toPseudoInnerProductSpace
  ⟨hi.contMDiff, fun p ↦ isIsometricAt_iff.2 fun u v ↦ (hi.pseudoInner_metric hr p u v).symm⟩

end IsSpacelikeImmersion

/-- An isometric immersion of a negative definite metric is a spacelike immersion. -/
lemma IsIsometricImmersion.isSpacelikeImmersion
    [∀ p : N, PseudoInnerProductSpace ℝ (TangentSpace J p)] (h : IsIsometricImmersion J I r ι)
    (hneg : ∀ (p : N) (u : TangentSpace J p), u ≠ 0 → pseudoInner ℝ u u < 0) :
    IsSpacelikeImmersion J I r ι :=
  ⟨h.contMDiff, fun p u hu ↦ by rw [pullbackForm_apply, h.inner_mfderiv]; exact hneg p u hu⟩

/-!
## B. Future null normals
-/

namespace TimeOrientation

variable [IsManifold I 1 M] [IsLorentzian I M] (o : TimeOrientation I M)

variable (J) in
/-- A **future null normal** of `ι` at `p`: a vector of `T_{ι p} M` in the future causal cone,
null, and orthogonal to `dι (T_p N)`. -/
def IsFutureNullNormal (ι : N → M) (p : N) (k : (ι *ᵖ (TangentSpace I : M → Type _)) p) : Prop :=
  k ∈ o.coneStructure.cone (ι p) ∧ pseudoInner ℝ k k = 0 ∧
    ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderivAlong J I ι p u) = 0

variable {o} {p : N} {k : (ι *ᵖ (TangentSpace I : M → Type _)) p}

lemma isFutureNullNormal_iff : o.IsFutureNullNormal J ι p k ↔
    k ∈ o.coneStructure.cone (ι p) ∧ pseudoInner ℝ k k = 0 ∧
      ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderivAlong J I ι p u) = 0 :=
  Iff.rfl

namespace IsFutureNullNormal

lemma mem_cone (hk : o.IsFutureNullNormal J ι p k) : k ∈ o.coneStructure.cone (ι p) :=
  hk.1

lemma pseudoInner_self (hk : o.IsFutureNullNormal J ι p k) : pseudoInner ℝ k k = 0 :=
  hk.2.1

lemma pseudoInner_mfderiv (hk : o.IsFutureNullNormal J ι p k) (u : TangentSpace J p) :
    pseudoInner ℝ k (mfderivAlong J I ι p u) = 0 :=
  hk.2.2 u

lemma ne_zero (hk : o.IsFutureNullNormal J ι p k) : k ≠ 0 := by
  rintro rfl
  exact o.coneStructure.blunt (ι p) hk.1

/-- A positive multiple of a future null normal is one. -/
lemma smul (hk : o.IsFutureNullNormal J ι p k) {c : ℝ} (hc : 0 < c) :
    o.IsFutureNullNormal J ι p (c • k) :=
  ⟨(o.coneStructure.cone (ι p)).smul_mem hc hk.1, by
    simp [pseudoInner_smul_left, pseudoInner_smul_right, hk.2.1],
    fun u ↦ by simp [pseudoInner_smul_left, hk.2.2 u]⟩

end IsFutureNullNormal

/-- The future null normals together with the zero section form a closed subset
of the pullback bundle. The differential may have variable rank. -/
lemma isClosed_setOf_isFutureNullNormal_or_eq_zero [IsManifold J 1 N]
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    (o : TimeOrientation I M) (hι : ContMDiff J I 1 ι) :
    IsClosed {z : TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _)) |
      o.IsFutureNullNormal J ι z.proj z.2 ∨ z.2 = 0} := by
  let f : C^1⟮J, N; I, M⟯ := ⟨ι, hι⟩
  let B := TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))
  let S := {z : B | o.IsFutureNullNormal J ι z.proj z.2 ∨ z.2 = 0}
  let : FiberBundle E (ι *ᵖ (TangentSpace I : M → Type _)) :=
    inferInstanceAs (FiberBundle E ((f : N → M) *ᵖ (TangentSpace I : M → Type _)))
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hl := Pullback.continuous_lift E (TangentSpace I : M → Type _) ι
  have hc := hl.continuousWithinAt (x := z) (s := S)
  have he : ∀ᶠ y : B in 𝓝[S] z, y ∈ S := self_mem_nhdsWithin
  have hzero (y : B) (h0 : y.2 = 0) (v : TangentSpace I (ι y.proj)) :
      pseudoInner ℝ (y.2 : TangentSpace I (ι y.proj)) v = 0 := by
    have hz' : (y.2 : TangentSpace I (ι y.proj)) = 0 := h0
    exact (congrArg (fun u ↦ pseudoInner ℝ u v) hz').trans (pseudoInner_zero_left v)
  have hcone := IsClosed.mem_of_tendsto o.isClosedConeBundle_coneStructure hc
    (he.mono fun _ hy ↦ hy.elim (fun h ↦ .inl h.mem_cone) (fun h ↦ .inr h))
  refine or_iff_not_imp_right.mpr fun hn ↦ ⟨hcone.resolve_right hn, ?_, fun a ↦ ?_⟩
  · have hself :=
      (continuous_pseudoInner_self_tangentBundle (I := I) (M := M)).comp hl
    refine tendsto_nhds_unique_of_eventuallyEq (hself.continuousWithinAt (x := z) (s := S))
      tendsto_const_nhds (he.mono fun y hy ↦ ?_)
    exact hy.elim (fun h ↦ h.pseudoInner_self) fun h0 ↦ hzero y h0 _
  · let e := trivializationAt F (TangentSpace J : N → Type _) z.proj
    let c := (e ⟨z.proj, a⟩).2
    have hz' : z.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F _ _
    have hb := Pullback.continuous_proj E (TangentSpace I : M → Type _) ι
    let U := {y : B | y.proj ∈ e.baseSet}
    have hU : IsOpen U := e.open_baseSet.preimage hb
    have hm : ContinuousOn (fun y : B ↦ (⟨ι y.proj,
        mfderiv J I ι y.proj (e.symm y.proj c)⟩ : TangentBundle I M)) U :=
      (hι.continuous_tangentMap le_rfl).comp_continuousOn
        (e.continuousOn_symm.comp (hb.prodMk (continuous_const (y := c))).continuousOn
          fun y (hy : y ∈ U) ↦ ⟨hy, mem_univ c⟩)
    have hpair := (ContMDiffOn.pseudoInner_bundle (IB := I) (n := 0)
      (IM := J.prod 𝓘(ℝ, E)) (b := fun y : B ↦ ι y.proj)
      (v := fun y ↦ y.2) (w := fun y ↦ mfderiv J I ι y.proj (e.symm y.proj c))
      (contMDiffOn_zero_iff.mpr hl.continuousOn)
      (contMDiffOn_zero_iff.mpr hm)).continuousOn
    rw [← e.symm_apply_apply_mk hz' a]
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hpair.continuousAt (hU.mem_nhds (x := z) hz')).continuousWithinAt (s := S))
      tendsto_const_nhds (he.mono fun y hy ↦ ?_)
    exact hy.elim (fun h ↦ h.pseudoInner_mfderiv _) fun h0 ↦ hzero y h0 _

/-!
## C. Closed future trapped surfaces
-/

variable [IsManifold I 2 M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J 2 N]

variable (o J) in
/-- A **closed future trapped surface** (O'Neill, Definition 14.60): a compact, nonempty,
boundaryless `N` of codimension two, immersed spacelike of class `C²`, whose expansion for the
induced metric and the Levi-Civita connection of `M` is negative along every future null normal.
No embedding, global normal frame, extension of the normals or achronality is required. -/
@[expose] def IsClosedFutureTrappedSurface
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] (ι : N → M) : Prop :=
  Nonempty N ∧ CompactSpace N ∧ BoundarylessManifold J N ∧ finrank ℝ E = finrank ℝ F + 2 ∧
    ∃ hi : IsSpacelikeImmersion J I 2 ι,
      letI := (hi.metric (by decide)).toPseudoInnerProductSpace
      ∀ p k, o.IsFutureNullNormal J ι p k →
        (hi.isIsometricImmersion (by decide)).nullExpansion
          (CovariantDerivative.pseudoLeviCivitaConnection I M) p k < 0

/-- The spacelike immersion underlying a closed future trapped surface. -/
lemma IsClosedFutureTrappedSurface.isSpacelikeImmersion
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) : IsSpacelikeImmersion J I 2 ι :=
  hP.2.2.2.2.choose

/-- A closed future trapped surface has nonempty image. -/
lemma IsClosedFutureTrappedSurface.nonempty_range
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) : (range ι).Nonempty :=
  have := hP.1
  Set.range_nonempty _

/-- The image of a closed future trapped surface is compact, including at self-intersections. -/
lemma IsClosedFutureTrappedSurface.isCompact_range
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) : IsCompact (range ι) :=
  have := hP.2.1
  _root_.isCompact_range hP.isSpacelikeImmersion.contMDiff.continuous

/-- Unpack strict trapping for any proof of spacelikeness of the given immersion. -/
lemma IsClosedFutureTrappedSurface.nullExpansion_neg
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hk : o.IsFutureNullNormal J ι p k) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    (hi.isIsometricImmersion one_le_two).nullExpansion
      (CovariantDerivative.pseudoLeviCivitaConnection I M) p k < 0 := by
  obtain ⟨-, -, -, -, _, hθ⟩ := hP
  exact hθ p k hk

/-- The parameter manifold of a closed future trapped surface has no boundary. -/
lemma IsClosedFutureTrappedSurface.boundarylessManifold
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) : BoundarylessManifold J N :=
  hP.2.2.1

/-- A closed future trapped surface has codimension two. -/
lemma IsClosedFutureTrappedSurface.finrank_eq
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) : finrank ℝ E = finrank ℝ F + 2 :=
  hP.2.2.2.1

/-!
## D. Normalized future null normals
-/

section Normalized

variable [∀ p : N, PseudoInnerProductSpace ℝ (TangentSpace J p)]
  (h : IsIsometricImmersion J I 2 ι) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

variable (o) in
/-- The future null normals normalized by `θ_p(k) = -dim N`, a subset of the pullback bundle
`ι^* TM`. For a trapped surface it is compact and meets every future normal null ray once. -/
@[expose] def normalizedFutureNullNormals :
    Set (TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))) :=
  {z | o.IsFutureNullNormal J ι z.proj z.2 ∧ h.nullExpansion cov z.proj z.2 = -(finrank ℝ F : ℝ)}

@[simp]
lemma mem_normalizedFutureNullNormals {z : TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))} :
    z ∈ o.normalizedFutureNullNormals h cov ↔
      o.IsFutureNullNormal J ι z.proj z.2 ∧
        h.nullExpansion cov z.proj z.2 = -(finrank ℝ F : ℝ) :=
  Iff.rfl

/-- Every future null normal of negative expansion has a unique positive multiple in the
normalized set: `r = dim N / (-θ_p(k))`. -/
lemma existsUnique_pos_smul_mem_normalizedFutureNullNormals
    (hk : o.IsFutureNullNormal J ι p k) (hθ : h.nullExpansion cov p k < 0) :
    ∃! r : ℝ, 0 < r ∧
      (⟨p, r • k⟩ : TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))) ∈
        o.normalizedFutureNullNormals h cov := by
  have hd : (0 : ℝ) < finrank ℝ F :=
    Nat.cast_pos.2 (h.finrank_pos_of_nullExpansion_ne_zero cov hθ.ne)
  refine ⟨(finrank ℝ F : ℝ) / -h.nullExpansion cov p k,
    ⟨div_pos hd (neg_pos.2 hθ), hk.smul (div_pos hd (neg_pos.2 hθ)), ?_⟩, ?_⟩
  · simp only [IsIsometricImmersion.nullExpansion_smul]
    field_simp [hθ.ne]
  · rintro r ⟨-, -, hr⟩
    simp only [IsIsometricImmersion.nullExpansion_smul] at hr
    field_simp [hθ.ne]
    linarith

/-- The normalized future null normals project properly to the parameter manifold when
expansion is nonzero on future null normals. Given an ultrafilter and a limit of its
base points, the unit directions converge in a local frame. Expansion recovers the scale.
This lifts the prescribed limit even on a non-Hausdorff source. -/
lemma isProperMap_proj_normalizedFutureNullNormals [T2Space M]
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    [CovariantDerivative.ContMDiffCovariantDerivative cov 0]
    (hθ : ∀ p k, o.IsFutureNullNormal J ι p k → h.nullExpansion cov p k ≠ 0) :
    IsProperMap fun z : o.normalizedFutureNullNormals h cov ↦ z.val.proj := by
  let K := o.normalizedFutureNullNormals h cov
  let b : K → N := fun z ↦ z.val.proj
  refine isProperMap_iff_ultrafilter.mpr
    ⟨(Pullback.continuous_proj E (TangentSpace I) ι).comp continuous_subtype_val, ?_⟩
  intro 𝒰 p₀ hp
  have hιc := h.contMDiff.continuous
  let e := trivializationAt E (TangentSpace I : M → Type _) (ι p₀)
  let U := ι ⁻¹' e.baseSet
  have hp₀ : p₀ ∈ U := FiberBundle.mem_baseSet_trivializationAt E _ (ι p₀)
  have hmem : ∀ᶠ z : K in 𝒰, b z ∈ U :=
    hp.eventually ((e.open_baseSet.preimage hιc).eventually_mem hp₀)
  -- Take a limit of unit directions before reconstructing the affine scale.
  let w : K → E := fun z ↦ (e (Pullback.lift ι z.val)).2
  let u : K → E := fun z ↦ ‖w z‖⁻¹ • w z
  have hvec (z : K) (hz : b z ∈ U) :
      e.symm (ι (b z)) (w z) = z.val.2 := e.symm_apply_apply_mk hz z.val.2
  have hpos (z : K) (hz : b z ∈ U) : 0 < ‖w z‖ := by
    refine norm_pos_iff.mpr fun hw ↦ z.property.1.ne_zero ?_
    rw [← hvec z hz, hw, ← e.symmL_apply (R := ℝ) hz, map_zero]
    rfl
  have hu : Metric.sphere (0 : E) 1 ∈ Ultrafilter.map u 𝒰 := by
    apply Ultrafilter.mem_map.mpr
    filter_upwards [hmem] with z hz
    exact mem_sphere_zero_iff_norm.mpr (by
      simp only [u, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos z hz).ne'])
  obtain ⟨v, hv, hl⟩ := (isCompact_sphere (0 : E) 1).ultrafilter_le_nhds' _ hu
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  let q : K → N × E := fun z ↦ (b z, u z)
  have hq : Tendsto q (𝒰 : Filter K) (𝓝 (p₀, v)) := hp.prodMk_nhds hl
  have hqU : Tendsto q (𝒰 : Filter K) (𝓝[U ×ˢ univ] (p₀, v)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq, hmem.mono fun _ hz ↦ ⟨hz, mem_univ _⟩⟩
  let k : N × E → TangentBundle I M := fun y ↦ ⟨ι y.1, e.symm (ι y.1) y.2⟩
  have hk : ContinuousOn k (U ×ˢ univ) :=
    e.continuousOn_symm.comp (hιc.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      fun _ hy ↦ ⟨hy.1, mem_univ _⟩
  have hkz (z : K) (hz : b z ∈ U) :
      e.symm (ι (b z)) (u z) = ‖w z‖⁻¹ • z.val.2 := by
    dsimp only [u]
    rw [← e.symmL_apply (R := ℝ) hz, map_smul, e.symmL_apply (R := ℝ) hz, hvec z hz]
    rfl
  have hn : ∀ᶠ z : K in 𝒰, o.IsFutureNullNormal J ι (b z) (e.symm (ι (b z)) (u z)) := by
    refine hmem.mono fun z hz ↦ ?_
    rw [hkz z hz]
    exact z.property.1.smul (inv_pos.mpr (hpos z hz))
  have hk₀ : o.IsFutureNullNormal J ι p₀ (e.symm (ι p₀) v) := by
    let L : K → TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _)) :=
      fun z ↦ ⟨b z, e.symm (ι (b z)) (u z)⟩
    have hlk : Tendsto L (𝒰 : Filter K) (𝓝 ⟨p₀, e.symm (ι p₀) v⟩) := by
      rw [(inducing_pullbackTotalSpaceEmbedding E (TangentSpace I : M → Type _) ι).tendsto_nhds_iff]
      exact hp.prodMk_nhds ((hk (p₀, v) ⟨hp₀, mem_univ _⟩).tendsto.comp hqU)
    have hlim := (o.isClosed_setOf_isFutureNullNormal_or_eq_zero
      (h.contMDiff.of_le one_le_two)).mem_of_tendsto hlk (hn.mono fun _ hz ↦ Or.inl hz)
    refine hlim.resolve_right fun he ↦ hv0 ?_
    have h1 := congrArg Prod.snd (e.apply_mk_symm hp₀ v)
    have he' : e.symm (ι p₀) v = 0 := he
    rw [he'] at h1
    exact h1.symm.trans (map_zero (e.continuousLinearEquivAt ℝ _ hp₀))
  -- Nonvanishing prevents the limit direction from having zero expansion.
  let θ : N × E → ℝ := fun y ↦ h.nullExpansion cov y.1 (e.symm (ι y.1) y.2)
  have hθc : ContinuousOn θ (U ×ˢ univ) :=
    h.continuousOn_nullExpansion_symm cov e
  have ht := (hθc (p₀, v) ⟨hp₀, mem_univ _⟩).tendsto.comp hqU
  let d : ℝ := finrank ℝ F
  have hd : 0 < d := Nat.cast_pos.mpr (h.finrank_pos_of_nullExpansion_ne_zero cov (hθ _ _ hk₀))
  have htz (z : K) (hz : b z ∈ U) : θ (q z) = ‖w z‖⁻¹ * -d := by
    simp only [θ, q, hkz z hz, IsIsometricImmersion.nullExpansion_smul]
    exact congrArg (‖w z‖⁻¹ * ·) z.property.2
  have ht₀ : θ (p₀, v) < 0 := lt_of_le_of_ne (le_of_tendsto ht <| by
    refine hmem.mono fun z hz ↦ ?_
    rw [Function.comp_apply, htz z hz]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hd.le)) (hθ _ _ hk₀)
  obtain ⟨r, ⟨_, hrK⟩, _⟩ :=
    existsUnique_pos_smul_mem_normalizedFutureNullNormals h cov hk₀ ht₀
  have hrθ : r * θ (p₀, v) = -d :=
    (h.nullExpansion_smul cov r (e.symm (ι p₀) v)).symm.trans hrK.2
  have hr : Tendsto (fun z ↦ ‖w z‖) (𝒰 : Filter K) (𝓝 r) := by
    have hr : r = d / -θ (p₀, v) := by
      rw [eq_div_iff (neg_pos.mpr ht₀).ne', mul_neg, hrθ, neg_neg]
    rw [hr]
    refine (tendsto_const_nhds.div ht.neg (neg_pos.mpr ht₀).ne').congr' ?_
    refine hmem.mono fun z hz ↦ ?_
    simp only [Pi.div_apply, Function.comp_apply, htz z hz]
    have := hpos z hz
    field_simp
  have hw : Tendsto w (𝒰 : Filter K) (𝓝 (r • v)) := by
    have huv : Tendsto u (𝒰 : Filter K) (𝓝 v) := hl
    refine (hr.smul huv).congr' ?_
    filter_upwards [hmem] with z hz
    exact smul_inv_smul₀ (hpos z hz).ne' (w z)
  have he : e.symm (ι p₀) (r • v) = r • e.symm (ι p₀) v := by
    rw [← e.symmL_apply (R := ℝ) hp₀, map_smul, e.symmL_apply (R := ℝ) hp₀]
  have hz : (⟨p₀, e.symm (ι p₀) (r • v)⟩ : TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))) ∈
      K := by
    rw [he]
    exact hrK
  refine ⟨⟨_, hz⟩, rfl, ?_⟩
  apply tendsto_id'.mp
  rw [tendsto_subtype_rng,
    (inducing_pullbackTotalSpaceEmbedding E (TangentSpace I : M → Type _) ι).tendsto_nhds_iff]
  refine hp.prodMk_nhds ?_
  have hkw := (hk (p₀, r • v) ⟨hp₀, mem_univ _⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hp.prodMk_nhds hw, hmem.mono fun _ hz ↦ ⟨hz, mem_univ _⟩⟩)
  exact hkw.congr' (hmem.mono fun z hz ↦ congrArg (TotalSpace.mk (ι (b z))) (hvec z hz))

/-- The normalized future null normals of a compact immersion form a compact set if
the expansion does not vanish on future null normals. -/
lemma isCompact_normalizedFutureNullNormals [CompactSpace N] [T2Space M]
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    [CovariantDerivative.ContMDiffCovariantDerivative cov 0]
    (hθ : ∀ p k, o.IsFutureNullNormal J ι p k → h.nullExpansion cov p k ≠ 0) :
    IsCompact (o.normalizedFutureNullNormals h cov) := by
  have hp := isProperMap_proj_normalizedFutureNullNormals h cov hθ
  exact isCompact_iff_compactSpace.mpr (isCompact_univ_iff.mp
    (by simpa only [preimage_univ] using hp.isCompact_preimage isCompact_univ))

end Normalized

/-- **The normalized future null normals of a closed future trapped surface are compact**, for
the metric induced by any of its spacelike-immersion proofs and the Levi-Civita connection. -/
lemma IsClosedFutureTrappedSurface.isCompact_normalizedFutureNullNormals [T2Space M]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    IsCompact (o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two)
      (CovariantDerivative.pseudoLeviCivitaConnection I M)) := by
  obtain ⟨-, hc, -, -, hi', hθ⟩ := hP
  let _i := (hi.metric one_le_two).toPseudoInnerProductSpace
  have : IsManifold I (0 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  have : CovariantDerivative.ContMDiffCovariantDerivative
      (CovariantDerivative.pseudoLeviCivitaConnection I M) 0 :=
    CovariantDerivative.contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M
  exact _root_.PseudoRiemannian.TimeOrientation.isCompact_normalizedFutureNullNormals _ _
    fun p k hk ↦ (hθ p k hk).ne

end TimeOrientation

end PseudoRiemannian
