/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.InverseFunctionTheorem.Convex
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.InverseFunctionTheorem.Corner
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.LocalExtr.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.TangentCone.Real
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Atlas
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.LocalDiffeomorph
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.ContinuousOn
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.OrientationOn
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.DensityLocal

/-!
# Locally polyhedral sets and their regular boundary

A set `A` in a real manifold `M` with corners is *locally polyhedral* at `x` when a local
straightening, a map `φ : M → E` of class `C^n`, injective near `x` with invertible derivative at
`x`, carries the germ of `A` at `x` onto the germ at `φ x` of a finite union of finite
intersections of closed half-spaces; `x` is a *regular boundary point* of `A` when it carries it
onto the germ of a closed half-space whose bounding hyperplane passes through `φ x`.

## i. Overview

The frontier
of a locally polyhedral set is chart-null, so densities integrate alike over `A` and its interior.

**Implementation notes**

The germ is read in `E` rather than in the chart image of `M`, so the model range contributes its
own faces: the corner of a quadrant is not a regular boundary point of `Set.univ`. At interior
points of `M` this is the preimage reading `A =ᶠ[𝓝 x] φ ⁻¹' P`
(`Manifold.map_nhdsWithin_eq_iff_eventuallyEq_preimage`). Bourbaki defines locally polyhedral
sets and their regular boundary on a Hausdorff manifold of class `C^r`, `r ≥ 2`, without boundary
(11.3); here `M` may have corners, need not be Hausdorff, and every class is allowed.

## ii. Key results

* `Manifold.mem_regularBoundary_of_isLocallyPolyhedralAt`: the regular boundary does not depend
  on the class at which `A` is polyhedral, `0` and `ω` included.
* `Manifold.posTangentConeAt_extChartAt_image_of_mem_regularBoundary`,
  `Manifold.exists_outward_of_mem_regularBoundary`: at a regular boundary point the inward cone is
  a closed half-space, and there are outward vectors (Bourbaki 11.1.4).
* `Manifold.isLocallyPolyhedralAt_of_linearIndependent`,
  `Manifold.mem_regularBoundary_iff_of_linearIndependent`: finitely many transverse `C^r`
  constraints cut a set locally polyhedral at class `r`, whose regular boundary is the stratum of
  exactly one active constraint.
* `Manifold.densityIntegral_ite_mem_eq_of_interior_subset`: every set between the interior of `A`
  and `A` integrates a density alike (Bourbaki 11.3.4).

## iii. Table of contents

- A. Locally polyhedral sets and their regular boundary
- B. Transversal constraint families are locally polyhedral

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.1 and 11.3.
-/

/-!
## A. Locally polyhedral sets and their regular boundary
-/

@[expose] public section

open Set Filter Function
open scoped Manifold Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A straightening of higher class is one of lower class. -/
lemma Manifold.IsLocallyPolyhedralAt.mono {m n : WithTop ℕ∞} (hmn : m ≤ n) {A : Set M} {x : M}
    (h : Manifold.IsLocallyPolyhedralAt I n A x) : Manifold.IsLocallyPolyhedralAt I m A x :=
  let ⟨U, hU, φ, hφ, hi, hd, hA⟩ := h
  ⟨U, hU, φ, hφ.of_le hmn, hi, hd, hA⟩

/-- A straightening of higher class is one of lower class. -/
lemma Manifold.regularBoundary_mono {m n : WithTop ℕ∞} (hmn : m ≤ n) (A : Set M) :
    Manifold.regularBoundary I n A ⊆ Manifold.regularBoundary I m A :=
  fun _ ⟨U, hU, φ, hφ, hi, hd, hA⟩ ↦ ⟨U, hU, φ, hφ.of_le hmn, hi, hd, hA⟩

/-- The regular boundary of `A` lies in `A`. -/
lemma Manifold.regularBoundary_subset (n : WithTop ℕ∞) (A : Set M) :
    Manifold.regularBoundary I n A ⊆ A := by
  rintro x ⟨U, hU, φ, -, hi, -, ℓ, -, h⟩
  obtain ⟨z, ⟨hzA, hzU⟩, hzx⟩ := mem_of_mem_nhdsWithin (s := {y | ℓ y ≤ ℓ (φ x)})
    (le_refl (ℓ (φ x))) (h.ge (image_mem_map (inter_mem_nhdsWithin A hU)))
  rwa [← hi hzU (mem_of_mem_nhds hU) hzx]

/-- A chart of the maximal atlas in which the germ of `A` is polyhedral makes `A` locally
polyhedral. -/
lemma Manifold.IsLocallyPolyhedralAt.of_mem_maximalAtlas {n : WithTop ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] {A : Set M} {x : M} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) (hx : x ∈ e.source) {a b : ℕ}
    {ℓ : Fin a → Fin b → E →L[ℝ] ℝ} {c : Fin a → Fin b → ℝ}
    (h : e.extend I '' (A ∩ e.source) =ᶠ[𝓝 (e.extend I x)] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) :
    Manifold.IsLocallyPolyhedralAt I n A x :=
  ⟨e.source, e.open_source.mem_nhds hx, e.extend I, e.contMDiffOn_extend he,
    fun _ hy _ hz hyz ↦ (e.extend I).injOn (by rwa [OpenPartialHomeomorph.extend_source])
      (by rwa [OpenPartialHomeomorph.extend_source]) hyz,
    OpenPartialHomeomorph.isInvertible_mfderiv_extend I hn he hx, a, b, ℓ, c,
    (e.map_extend_nhdsWithin_eq_image (I := I) hx).trans (nhdsWithin_eq_iff_eventuallyEqSet.2 (by
      rwa [OpenPartialHomeomorph.extend_source, inter_comm]))⟩

/-- A chart of the maximal atlas in which the germ of `A` is a half-space gives a regular point. -/
lemma Manifold.mem_regularBoundary_of_mem_maximalAtlas {n : WithTop ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] {A : Set M} {x : M} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) (hx : x ∈ e.source) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (h : e.extend I '' (A ∩ e.source) =ᶠ[𝓝 (e.extend I x)] {y | ℓ y ≤ ℓ (e.extend I x)}) :
    x ∈ Manifold.regularBoundary I n A :=
  ⟨e.source, e.open_source.mem_nhds hx, e.extend I, e.contMDiffOn_extend he,
    fun _ hy _ hz hyz ↦ (e.extend I).injOn (by rwa [OpenPartialHomeomorph.extend_source])
      (by rwa [OpenPartialHomeomorph.extend_source]) hyz,
    OpenPartialHomeomorph.isInvertible_mfderiv_extend I hn he hx, ℓ, hℓ,
    (e.map_extend_nhdsWithin_eq_image (I := I) hx).trans (nhdsWithin_eq_iff_eventuallyEqSet.2 (by
      rwa [OpenPartialHomeomorph.extend_source, inter_comm]))⟩

/-- `M` is locally polyhedral at `x` as soon as the model range is, near the chart image of
`x`. -/
lemma Manifold.isLocallyPolyhedralAt_univ_of_range {n : WithTop ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] (x : M) {a b : ℕ} {ℓ : Fin a → Fin b → E →L[ℝ] ℝ}
    {c : Fin a → Fin b → ℝ} (h : range I =ᶠ[𝓝 (extChartAt I x x)] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) :
    Manifold.IsLocallyPolyhedralAt I n univ x :=
  Manifold.IsLocallyPolyhedralAt.of_mem_maximalAtlas I hn (IsManifold.chart_mem_maximalAtlas x)
    (mem_chart_source H x) (by
      refine Filter.EventuallyEqSet.trans ?_ h
      filter_upwards [mem_nhdsWithin_iff_eventually.1 (extChartAt_target_mem_nhdsWithin x)]
        with y hy
      exact ⟨fun ⟨z, _, hz⟩ ↦ ⟨chartAt H x z, hz⟩, fun h' ↦ ⟨(extChartAt I x).symm y,
        ⟨trivial, by rw [← extChartAt_source I x]; exact (extChartAt I x).map_target (hy h')⟩,
        (extChartAt I x).right_inv (hy h')⟩⟩)

/-- A manifold without boundary is locally polyhedral everywhere (the empty intersection). -/
lemma Manifold.isLocallyPolyhedralAt_univ [BoundarylessManifold I M] {n : WithTop ℕ∞}
    (hn : 1 ≤ n) [IsManifold I n M] (x : M) : Manifold.IsLocallyPolyhedralAt I n univ x :=
  Manifold.isLocallyPolyhedralAt_univ_of_range I hn x (a := 1) (b := 0)
    (ℓ := fun _ ↦ finZeroElim) (c := fun _ ↦ finZeroElim)
    (Filter.mem_of_superset (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)
      fun _ hy ↦ iff_of_true hy (mem_iUnion.2 ⟨0, mem_iInter.2 fun j ↦ j.elim0⟩))

/-- If `φ`, differentiable at `x`, carries `A` near `x` into `{ℓ ≤ ℓ (φ x)}`, every `u` with
`ℓ (dφ u) > 0` points out of `A` in the chart at `x`, uniformly in nearby directions (outward
vectors, Bourbaki 11.1.4). -/
lemma Manifold.outward_of_eventually_le {A : Set M} {x : M} {φ : M → E}
    (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ x) {ℓ : E →L[ℝ] ℝ}
    (h : ∀ᶠ y in 𝓝[A] x, ℓ (φ y) ≤ ℓ (φ x)) {u : E}
    (hu : 0 < ℓ (mfderiv I 𝓘(ℝ, E) φ x u)) :
    ∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      extChartAt I x x + t • v ∉ extChartAt I x '' (A ∩ (extChartAt I x).source) := by
  have hD : HasFDerivWithinAt (φ ∘ (extChartAt I x).symm) (mfderiv I 𝓘(ℝ, E) φ x : E →L[ℝ] E)
      (range I) (extChartAt I x x) :=
    hφ.hasMFDerivAt.2
  have hψx : (φ ∘ (extChartAt I x).symm) (extChartAt I x x) = φ x := by
    rw [comp_apply, (extChartAt I x).left_inv (mem_extChartAt_source x)]
  set ex := extChartAt I x x
  set ψ := φ ∘ (extChartAt I x).symm with hψ
  set D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) φ x
  set ε := ℓ (D u) / (4 * ((‖ℓ‖ + 1) * (‖u‖ + 1))) with hεdef
  have hu' : 0 < ℓ (D u) := hu
  have hε : 0 < ε := by positivity
  have h3 := ((continuousOn_extChartAt_symm (I := I) x) _ (mem_extChartAt_target x)).tendsto
  rw [(extChartAt I x).left_inv (mem_extChartAt_source x)] at h3
  have hall : ∀ᶠ w in 𝓝 ex, w ∈ range I → ‖ψ w - ψ ex - D (w - ex)‖ ≤ ε * ‖w - ex‖ :=
    eventually_nhdsWithin_iff.1 (hD.isLittleO.def hε)
  have hallA : ∀ᶠ w in 𝓝 ex, w ∈ (extChartAt I x).target →
      (extChartAt I x).symm w ∈ A → ℓ (ψ w) ≤ ℓ (φ x) :=
    eventually_nhdsWithin_iff.1 (h3.eventually (eventually_nhdsWithin_iff.1 h))
  have hv : ∀ᶠ v in 𝓝 u, ℓ (D u) / 2 < ℓ (D v) ∧ ‖v‖ < ‖u‖ + 1 :=
    ((ℓ.comp D).continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self hu'))).and
      (continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))
  filter_upwards [hv] with v ⟨hvc, hvn⟩
  have ht : Tendsto (fun t : ℝ ↦ ex + t • v) (𝓝[>] 0) (𝓝 ex) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ ex + t • v).tendsto 0).mono_left
      nhdsWithin_le_nhds
  filter_upwards [ht.eventually (hall.and hallA), self_mem_nhdsWithin] with t ⟨hQ, hQA⟩ htpos
  rintro ⟨p, ⟨hpA, hps⟩, hpw⟩
  have hwt : ex + t • v ∈ (extChartAt I x).target := hpw ▸ (extChartAt I x).map_source hps
  have hpe : (extChartAt I x).symm (ex + t • v) = p := by
    rw [← hpw, (extChartAt I x).left_inv hps]
  have ha := hQ (extChartAt_target_subset_range x hwt)
  have hle : ℓ (ψ (ex + t • v)) ≤ ℓ (φ x) := hQA hwt (hpe ▸ hpA)
  have hw : ex + t • v - ex = t • v := add_sub_cancel_left ex _
  rw [hw, norm_smul, Real.norm_of_nonneg (le_of_lt htpos)] at ha
  have hl1 : ℓ (ψ (ex + t • v)) - ℓ (φ x) =
      t * ℓ (D v) + ℓ (ψ (ex + t • v) - ψ ex - D (t • v)) := by
    rw [← hψx, map_sub, map_sub, map_smul, map_smul, smul_eq_mul]
    ring
  have hl2 : |ℓ (ψ (ex + t • v) - ψ ex - D (t • v))| ≤ ‖ℓ‖ * (ε * (t * ‖v‖)) := by
    rw [← Real.norm_eq_abs]
    exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg ℓ))
  have hl3 : ‖ℓ‖ * ‖v‖ ≤ (‖ℓ‖ + 1) * (‖u‖ + 1) :=
    mul_le_mul (le_add_of_nonneg_right zero_le_one) hvn.le (norm_nonneg v) (by positivity)
  have hl4 : ε * ((‖ℓ‖ + 1) * (‖u‖ + 1)) = ℓ (D u) / 4 := by
    rw [hεdef]
    field_simp
  have hl5 : ‖ℓ‖ * (ε * (t * ‖v‖)) ≤ t * (ℓ (D u) / 4) := by
    rw [← hl4]
    nlinarith [mul_le_mul_of_nonneg_left hl3 (mul_nonneg hε.le (le_of_lt htpos))]
  have hl6 := neg_abs_le (ℓ (ψ (ex + t • v) - ψ ex - D (t • v)))
  have htp : 0 < t := htpos
  have hl7 := mul_lt_mul_of_pos_left hvc htp
  have hl8 := mul_pos htp hu'
  linarith

/-- At `x ∈ ∂A` there is a nonzero linear form `λ` on the model such that every `u` with
`λ u > 0` points out of `A` in the chart at `x` (Bourbaki 11.1.4): nearby rays
`extChartAt I x x + t • v`, `t > 0` small, leave the reading of `A`. `λ` is the half-space form of
the straightening composed with its derivative. -/
lemma Manifold.exists_outward_of_mem_regularBoundary {A : Set M} {x : M}
    (hx : x ∈ Manifold.regularBoundary I 1 A) :
    ∃ l : E →L[ℝ] ℝ, l ≠ 0 ∧ ∀ u, 0 < l u → ∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      extChartAt I x x + t • v ∉ extChartAt I x '' (A ∩ (extChartAt I x).source) := by
  obtain ⟨U, hU, φ, hφ, -, ⟨e, he⟩, ℓ, hℓ, h⟩ := hx
  refine ⟨ℓ.comp (mfderiv I 𝓘(ℝ, E) φ x), fun h0 ↦ hℓ ?_, fun u hu ↦
    Manifold.outward_of_eventually_le I ((hφ.contMDiffAt hU).mdifferentiableAt one_ne_zero)
      (mem_map.1 (h.le self_mem_nhdsWithin)) hu⟩
  ext v
  rw [← he] at h0
  exact (congrArg ℓ (e.apply_symm_apply v)).symm.trans (DFunLike.congr_fun h0 (e.symm v))

/-- A regular boundary point is adherent to the interior of `A` (Bourbaki 11.1.2: the interior
of a pièce is dense in it): near `x`, `A` contains the preimage of the straightened open
half-space, which meets every neighbourhood of `x`. -/
lemma Manifold.mem_closure_interior_of_mem_regularBoundary {n : WithTop ℕ∞} {A : Set M}
    {x : M} (hx : x ∈ Manifold.regularBoundary I n A) : x ∈ closure (interior A) := by
  obtain ⟨U, hU, φ, hφ, hi, -, ℓ, hℓ, h⟩ := hx
  obtain ⟨v, hv⟩ := not_forall.1 fun h0 : ∀ v, ℓ v = 0 ↦ hℓ (ContinuousLinearMap.ext h0)
  refine mem_closure_iff_nhds.2 fun V hV ↦ ?_
  obtain ⟨u, hu, hxu, huW⟩ := mem_nhdsWithin.1 (h.ge (image_mem_map
    (inter_mem_nhdsWithin A (interior_mem_nhds.2 (inter_mem hV hU)))))
  have ht : Tendsto (fun t : ℝ ↦ φ x - t • (ℓ v)⁻¹ • v) (𝓝[>] 0) (𝓝 (φ x)) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ φ x - t • (ℓ v)⁻¹ • v).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, htu, htpos⟩ := ((ht.eventually (hu.mem_nhds hxu)).and self_mem_nhdsWithin).exists
  have hlt : ℓ (φ x - t • (ℓ v)⁻¹ • v) < ℓ (φ x) := by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hv, mul_one]
    linarith [(htpos : (0 : ℝ) < t)]
  obtain ⟨a, ⟨haA, haW⟩, hay⟩ := huW ⟨htu, hlt.le⟩
  refine ⟨a, (interior_subset haW).1, interior_maximal
    (t := interior (V ∩ U) ∩ φ ⁻¹' (u ∩ {y | ℓ y < ℓ (φ x)})) (fun p ⟨hpW, hpu, hpl⟩ ↦ ?_)
    ((hφ.continuousOn.mono (interior_subset.trans inter_subset_right)).isOpen_inter_preimage
      isOpen_interior (hu.inter (isOpen_lt ℓ.continuous continuous_const)))
    ⟨haW, hay ▸ htu, hay ▸ hlt⟩⟩
  obtain ⟨q, ⟨hqA, hqW⟩, hqp⟩ := huW ⟨hpu, (le_of_lt hpl : ℓ (φ p) ≤ ℓ (φ x))⟩
  exact hi (interior_subset hqW).2 (interior_subset hpW).2 hqp ▸ hqA

/-- A regular boundary point is not isolated in `A`: the straightened open half-space meets every
neighbourhood of `φ x`, and its points come from points of `A` other than `x`. -/
lemma Manifold.mem_closure_diff_singleton_of_mem_regularBoundary {n : WithTop ℕ∞} {A : Set M}
    {x : M} (hx : x ∈ Manifold.regularBoundary I n A) : x ∈ closure (A \ {x}) := by
  obtain ⟨U, hU, φ, -, hi, -, ℓ, hℓ, h⟩ := hx
  obtain ⟨v, hv⟩ := not_forall.1 fun h0 : ∀ v, ℓ v = 0 ↦ hℓ (ContinuousLinearMap.ext h0)
  refine mem_closure_iff_nhds.2 fun V hV ↦ ?_
  have ht : Tendsto (fun t : ℝ ↦ φ x - t • (ℓ v)⁻¹ • v) (𝓝[>] 0) (𝓝 (φ x)) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ φ x - t • (ℓ v)⁻¹ • v).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨u, hu, hxu, huW⟩ := mem_nhdsWithin.1 (h.ge (image_mem_map
    (inter_mem_nhdsWithin A (inter_mem hV hU))))
  obtain ⟨t, htu, htpos⟩ := ((ht.eventually (hu.mem_nhds hxu)).and self_mem_nhdsWithin).exists
  have hlt : ℓ (φ x - t • (ℓ v)⁻¹ • v) = ℓ (φ x) - t := by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hv, mul_one]
  obtain ⟨a, ⟨haA, haV, -⟩, hay⟩ := huW ⟨htu, by
    rw [mem_ofPred_eq, hlt]; linarith [(htpos : (0 : ℝ) < t)]⟩
  refine ⟨a, haV, haA, fun hax ↦ ?_⟩
  rw [mem_singleton_iff] at hax
  rw [hax] at hay
  linarith [(htpos : (0 : ℝ) < t), (congrArg ℓ hay).trans hlt]

/-- At an interior point the germ reading is the preimage reading: for a straightening `C^n`,
`1 ≤ n`, on `U`, injective there, with invertible derivative at an interior point `x` of `M`, `φ`
carries the germ of `A` onto the germ of `P` iff `A` is `φ ⁻¹' P` near `x`; the inverse function
theorem carries `𝓝 x` onto `𝓝 (φ x)`. -/
lemma Manifold.map_nhdsWithin_eq_iff_eventuallyEq_preimage [CompleteSpace E] {n : WithTop ℕ∞}
    (hn : 1 ≤ n) {U A : Set M} {x : M} {φ : M → E} {P : Set E} (hU : U ∈ 𝓝 x)
    (hφ : ContMDiffOn I 𝓘(ℝ, E) n φ U) (hi : InjOn φ U)
    (hd : (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible) (hx : I.IsInteriorPoint x) :
    map φ (𝓝[A] x) = 𝓝[P] (φ x) ↔ A =ᶠ[𝓝 x] φ ⁻¹' P :=
  ⟨hi.eventuallyEq_preimage_of_map_nhdsWithin_eq hU (hφ.contMDiffAt hU).continuousAt,
    Filter.map_nhdsWithin_eq_of_map_nhds_eq ((hφ.contMDiffAt hU).map_nhds_eq_of_isInvertible_mfderiv
      (by simpa using hn) hx hd)⟩

/-- On a nontrivial model, a map with invertible `mfderiv` at `x` is differentiable at `x`:
`mfderiv` is `0` where `φ` is not differentiable, and `0` is invertible only on a trivial
space. -/
lemma Manifold.mdifferentiableAt_of_isInvertible_mfderiv [Nontrivial E] {φ : M → E} {x : M}
    (hd : (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible) : MDifferentiableAt I 𝓘(ℝ, E) φ x := by
  obtain ⟨D, hD⟩ : ∃ D : E ≃L[ℝ] E, (D : E →L[ℝ] E) = mfderiv I 𝓘(ℝ, E) φ x := hd
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  by_contra hnd
  rw [mfderiv_zero_of_not_mdifferentiableAt hnd] at hD
  exact hv ((D.apply_symm_apply v).symm.trans (DFunLike.congr_fun hD (D.symm v)))

/-- A map `φ : M → E`, differentiable at `x ∈ A` with invertible derivative `D`, carrying the germ
of `A` at `x` onto the germ of `T` at `φ x`, carries the positive tangent cone of the chart reading
of `A` at `x` onto that of `T` at `φ x`. -/
lemma Manifold.posTangentConeAt_eq_image_of_map_nhdsWithin_eq {A : Set M} {x : M}
    {φ : M → E} {T : Set E} (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ x) {D : E ≃L[ℝ] E}
    (hD : (D : E →L[ℝ] E) = mfderiv I 𝓘(ℝ, E) φ x) (hxA : x ∈ A)
    (h : map φ (𝓝[A] x) = 𝓝[T] (φ x)) :
    posTangentConeAt T (φ x) = D '' posTangentConeAt
      (extChartAt I x '' ((extChartAt I x).source ∩ A)) (extChartAt I x x) := by
  have hψ : HasFDerivWithinAt (φ ∘ (extChartAt I x).symm) (mfderiv I 𝓘(ℝ, E) φ x : E →L[ℝ] E)
      (range I) (extChartAt I x x) :=
    hφ.hasMFDerivAt.2
  have hψx : (φ ∘ (extChartAt I x).symm) (extChartAt I x x) = φ x := by
    rw [comp_apply, (extChartAt I x).left_inv (mem_extChartAt_source x)]
  have hmap : map (φ ∘ (extChartAt I x).symm)
      (𝓝[extChartAt I x '' ((extChartAt I x).source ∩ A)] (extChartAt I x x)) =
        𝓝[T] ((φ ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
    rw [← map_extChartAt_nhdsWithin_eq_image (I := I) x, map_map, hψx, ← h]
    refine map_congr (eventually_nhdsWithin_of_eventually_nhds ?_)
    filter_upwards [extChartAt_source_mem_nhds (I := I) x] with p hp
    rw [comp_apply, comp_apply, (extChartAt I x).left_inv hp]
  rw [← hψx]
  exact ((hψ.congr_fderiv hD.symm).mono (s := extChartAt I x '' ((extChartAt I x).source ∩ A))
    fun _ ⟨p, hp, hpy⟩ ↦ hpy ▸ extChartAt_target_subset_range x
      ((extChartAt I x).map_source hp.1)).posTangentConeAt_eq_image
      ⟨x, ⟨mem_extChartAt_source x, hxA⟩, rfl⟩ hmap

/-- The inward vectors at a regular boundary point of any class form a closed half-space
(Bourbaki 11.1.4): the positive tangent cone of the chart reading of `A` at `x ∈ ∂A` is `{l ≤ 0}`
for a nonzero `l`. So the corner of a quadrant, and a point near which the chart reading of `A`
lies in a hyperplane, are not regular at any class. -/
lemma Manifold.posTangentConeAt_extChartAt_image_of_mem_regularBoundary {n : WithTop ℕ∞}
    {A : Set M} {x : M} (hx : x ∈ Manifold.regularBoundary I n A) :
    ∃ l : E →L[ℝ] ℝ, l ≠ 0 ∧ posTangentConeAt (extChartAt I x '' ((extChartAt I x).source ∩ A))
      (extChartAt I x x) = {v | l v ≤ 0} := by
  obtain ⟨-, -, φ, -, -, hd, ℓ, hℓ, h⟩ := id hx
  obtain ⟨w, hw⟩ := not_forall.1 fun h0 : ∀ v, ℓ v = 0 ↦ hℓ (ContinuousLinearMap.ext h0)
  have : Nontrivial E := ⟨⟨w, 0, fun h0 ↦ hw (by rw [h0, map_zero])⟩⟩
  have hmd := Manifold.mdifferentiableAt_of_isInvertible_mfderiv I hd
  obtain ⟨D, hD⟩ : ∃ D : E ≃L[ℝ] E, (D : E →L[ℝ] E) = mfderiv I 𝓘(ℝ, E) φ x := hd
  have hS : {v | ℓ v ≤ 0} = D '' posTangentConeAt
      (extChartAt I x '' ((extChartAt I x).source ∩ A)) (extChartAt I x x) :=
    (posTangentConeAt_setOf_le ℓ (φ x)).symm.trans
      (Manifold.posTangentConeAt_eq_image_of_map_nhdsWithin_eq I hmd hD
        (Manifold.regularBoundary_subset I n A hx) h)
  refine ⟨ℓ.comp (D : E →L[ℝ] E), fun h0 ↦ hℓ (ContinuousLinearMap.ext fun v ↦ ?_), ?_⟩
  · simpa using DFunLike.congr_fun h0 (D.symm v)
  · ext v
    exact ((Set.ext_iff.1 hS (D v)).trans D.injective.mem_set_image).symm

/-- If `φ` carries the germ of `A` at `x ∈ ∂A` onto the germ of a polyhedron, the polyhedron is
near `φ x` a closed half-space through `φ x`. -/
lemma Manifold.exists_eventuallyEq_setOf_le_of_map_nhdsWithin_eq {n : WithTop ℕ∞}
    {A : Set M} {x : M} (hx : x ∈ Manifold.regularBoundary I n A) {φ : M → E}
    (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ x) (hd : (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible)
    {a b : ℕ} {ℓ : Fin a → Fin b → E →L[ℝ] ℝ} {c : Fin a → Fin b → ℝ}
    (h : map φ (𝓝[A] x) = 𝓝[⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}] (φ x)) :
    ∃ l : E →L[ℝ] ℝ, l ≠ 0 ∧
      (⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) =ᶠ[𝓝 (φ x)] {y | l y ≤ l (φ x)} := by
  obtain ⟨l, hl, hT⟩ := Manifold.posTangentConeAt_extChartAt_image_of_mem_regularBoundary I hx
  obtain ⟨D, hD⟩ : ∃ D : E ≃L[ℝ] E, (D : E →L[ℝ] E) = mfderiv I 𝓘(ℝ, E) φ x := hd
  have hC : posTangentConeAt (⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) (φ x) = D '' {v | l v ≤ 0} := by
    rw [← hT]
    exact Manifold.posTangentConeAt_eq_image_of_map_nhdsWithin_eq I hφ hD
      (Manifold.regularBoundary_subset I n A hx) h
  refine ⟨l.comp (D.symm : E →L[ℝ] E), fun h0 ↦ hl (ContinuousLinearMap.ext fun v ↦ ?_),
    (eventuallyEq_setOf_sub_mem_posTangentConeAt ℓ c (φ x)).trans
      (Filter.EventuallyEqSet.of_eq (Set.ext fun y ↦ ?_))⟩
  · simpa using DFunLike.congr_fun h0 (D v)
  · rw [mem_ofPred_eq, hC, D.image_eq_preimage_symm]
    simp

/-- The regular boundary does not depend on the class: at a point where `A` is polyhedral through
a straightening of class `r` and regular at some class `n`, it is regular at class `r`, through
the same straightening. Every `n` and `r`, `0` and `ω` included, corners included, with no
completeness or dimension asked. -/
lemma Manifold.mem_regularBoundary_of_isLocallyPolyhedralAt {n r : WithTop ℕ∞} {A : Set M}
    {x : M} (hA : Manifold.IsLocallyPolyhedralAt I r A x)
    (hx : x ∈ Manifold.regularBoundary I n A) : x ∈ Manifold.regularBoundary I r A := by
  obtain ⟨-, -, -, -, -, -, l, hl, -⟩ := id hx
  obtain ⟨w, hw⟩ := not_forall.1 fun h0 : ∀ v, l v = 0 ↦ hl (ContinuousLinearMap.ext h0)
  have : Nontrivial E := ⟨⟨w, 0, fun h0 ↦ hw (by rw [h0, map_zero])⟩⟩
  obtain ⟨U, hU, φ, hφ, hi, hd, a, b, ℓ, c, h⟩ := hA
  obtain ⟨l', hl', hP⟩ := Manifold.exists_eventuallyEq_setOf_le_of_map_nhdsWithin_eq I hx
    (Manifold.mdifferentiableAt_of_isInvertible_mfderiv I hd) hd h
  exact ⟨U, hU, φ, hφ, hi, hd, l', hl', h.trans (nhdsWithin_eq_iff_eventuallyEqSet.2 hP)⟩

/-- Off `Z`, where `A` is polyhedral at class `r`, a regular boundary point of any class is one of
class `r`. -/
lemma Manifold.regularBoundary_inter_subset_union {n r : WithTop ℕ∞} {A K Z : Set M}
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I r A x) :
    Manifold.regularBoundary I n A ∩ K ⊆ Manifold.regularBoundary I r A ∪ Z :=
  fun x ⟨hx, hxK⟩ ↦ (em (x ∈ Z)).elim Or.inr fun hxZ ↦ Or.inl
    (Manifold.mem_regularBoundary_of_isLocallyPolyhedralAt I
      (hA x ⟨Manifold.regularBoundary_subset I n A hx, hxK⟩ hxZ) hx)

/-- If `φ` carries the germ of `A` at `x` onto that of `P`, and `φ x` is a regular boundary point
of `P` in the model, then `x` is a regular boundary point of `A`, at every class. -/
lemma Manifold.mem_regularBoundary_of_map_nhdsWithin_eq {n : WithTop ℕ∞} {A : Set M} {x : M}
    {U : Set M} (hU : U ∈ 𝓝 x) {φ : M → E} (hφ : ContMDiffOn I 𝓘(ℝ, E) n φ U) (hi : InjOn φ U)
    (hd : (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible) {P : Set E} (h : map φ (𝓝[A] x) = 𝓝[P] (φ x))
    (hx : φ x ∈ Manifold.regularBoundary 𝓘(ℝ, E) n P) :
    x ∈ Manifold.regularBoundary I n A := by
  obtain ⟨U', hU', ψ, hψ, hψi, hψd, ℓ, hℓ, hψP⟩ := hx
  obtain ⟨w, hw⟩ := not_forall.1 fun h0 : ∀ v, ℓ v = 0 ↦ hℓ (ContinuousLinearMap.ext h0)
  have : Nontrivial E := ⟨⟨w, 0, fun h0 ↦ hw (by rw [h0, map_zero])⟩⟩
  have hU'' : U ∩ φ ⁻¹' U' ∈ 𝓝 x :=
    inter_mem hU ((hφ.continuousOn.continuousAt hU).preimage_mem_nhds hU')
  refine ⟨U ∩ φ ⁻¹' U', hU'', ψ ∘ φ, hψ.comp (hφ.mono inter_subset_left) fun y hy ↦ hy.2,
    hψi.comp (hi.mono inter_subset_left) fun y hy ↦ hy.2, ?_, ℓ, hℓ, ?_⟩
  · rw [mfderiv_comp x (Manifold.mdifferentiableAt_of_isInvertible_mfderiv 𝓘(ℝ, E) hψd)
      (Manifold.mdifferentiableAt_of_isInvertible_mfderiv I hd)]
    exact hψd.comp hd
  · rw [← map_map, h, hψP]
    rfl

/-- If `φ` straightens `A` at `p ∈ ∂A` onto a polyhedron which on the open `U ∋ φ p` is the
half-space `{ℓ' ≤ c'}`, then `φ p` lies on the hyperplane and `φ` carries `A` near `p` into the
half-space. -/
lemma Manifold.eq_and_eventually_le_of_inter_eq {n : WithTop ℕ∞} {A : Set M} {p : M}
    (hp : p ∈ Manifold.regularBoundary I n A) {φ : M → E} (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ p)
    (hd : (mfderiv I 𝓘(ℝ, E) φ p).IsInvertible) {a b : ℕ} {ℓ : Fin a → Fin b → E →L[ℝ] ℝ}
    {c : Fin a → Fin b → ℝ} (h : map φ (𝓝[A] p) = 𝓝[⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}] (φ p))
    {U : Set E} (hU : IsOpen U) (hpU : φ p ∈ U) {ℓ' : E →L[ℝ] ℝ} {c' : ℝ}
    (hPU : (⋃ i, ⋂ j, {z | ℓ i j z ≤ c i j}) ∩ U = {z | ℓ' z ≤ c'} ∩ U) :
    ℓ' (φ p) = c' ∧ ∀ᶠ y in 𝓝[A] p, ℓ' (φ y) ≤ ℓ' (φ p) := by
  obtain ⟨l, hl, hP⟩ := Manifold.exists_eventuallyEq_setOf_le_of_map_nhdsWithin_eq I hp hφ hd h
  obtain ⟨hmP, hmi, -⟩ := mem_and_notMem_interior_of_eventuallyEq_setOf_le hl rfl hP
  have heq : ℓ' (φ p) = c' := le_antisymm ((Set.ext_iff.1 hPU (φ p)).1 ⟨hmP, hpU⟩).1
    (not_lt.1 fun hlt ↦ hmi (mem_interior.2 ⟨{z | ℓ' z < c'} ∩ U, fun z hz ↦
      ((Set.ext_iff.1 hPU z).2 ⟨Set.mem_ofPred.2 (le_of_lt hz.1), hz.2⟩).1,
      (isOpen_lt ℓ'.continuous continuous_const).inter hU, hlt, hpU⟩))
  exact ⟨heq, Filter.mem_of_superset (mem_map.1 (h.le (inter_mem_nhdsWithin _
    (hU.mem_nhds hpU)))) fun y hy ↦ ((Set.ext_iff.1 hPU _).1 hy).1.trans heq.symm.le⟩

/-- A map `φ`, `C¹` and injective on a neighbourhood of `x` with invertible derivative there,
carrying the germ of `A` at `x` onto that of `P`, has a compact neighbourhood `C` of `x` in the
chart domain at `x` on which it is `C¹`, injective, of bounded image, carries the germ of `A` at
every point onto that of `P`, and has invertible chart derivative continuous within the model
range. -/
lemma Manifold.exists_isCompact_of_map_nhdsWithin_eq [CompleteSpace E] [IsManifold I 1 M]
    [LocallyCompactSpace M] {A : Set M}
    {x : M} {U : Set M} (hU : U ∈ 𝓝 x) {φ : M → E} (hφ : ContMDiffOn I 𝓘(ℝ, E) 1 φ U)
    (hi : InjOn φ U) (hd : (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible) {P : Set E}
    (h : map φ (𝓝[A] x) = 𝓝[P] (φ x)) :
    ∃ C ∈ 𝓝 x, IsCompact C ∧ C ⊆ (extChartAt I x).source ∧ InjOn φ C ∧
      φ '' C ⊆ Metric.closedBall (φ x) 1 ∧ ∀ p ∈ C, ContMDiffAt I 𝓘(ℝ, E) 1 φ p ∧
        map φ (𝓝[A] p) = 𝓝[P] (φ p) ∧
        (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x p)).IsInvertible ∧
        ContinuousWithinAt (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)) (range I)
          (extChartAt I x p) := by
  have hsmooth : ∀ᶠ p in 𝓝 x, ContMDiffAt I 𝓘(ℝ, E) 1 φ p :=
    (eventually_mem_nhds_iff.2 hU).mono fun p hp ↦ hφ.contMDiffAt hp
  have hcd : ∀ᶠ p in 𝓝 x, ContDiffWithinAt ℝ 1 (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x p) := by
    filter_upwards [hsmooth, chart_source_mem_nhds H x] with p hp hpx
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] using
      ((contMDiffAt_iff_of_mem_source hpx (by rw [chartAt_self_eq]; trivial :
        φ p ∈ (chartAt E (φ x)).source)).1 hp).2
  have hrange : ∀ p, extChartAt I x p ∈ range I := fun p ↦ by
    rw [extChartAt_coe]
    exact mem_range_self _
  have hcont : ∀ᶠ p in 𝓝 x, ContinuousWithinAt (fderivWithin ℝ (φ ∘ (extChartAt I x).symm)
      (range I)) (range I) (extChartAt I x p) :=
    hcd.mono fun p hp ↦ (hp.fderivWithin_right (m := 0) I.uniqueDiffOn (by simp)
      (hrange p)).continuousWithinAt
  have hD₀ : fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) =
      mfderiv I 𝓘(ℝ, E) φ x := ContinuousLinearMap.ext fun w ↦
    (Manifold.mfderiv_tangentCoordChange_eq_fderivWithin I (mem_extChartAt_source x)
      (hsmooth.self_of_nhds.mdifferentiableAt one_ne_zero) w).symm.trans
      (congrArg (mfderiv I 𝓘(ℝ, E) φ x) (tangentCoordChange_self (I := I)
        (mem_extChartAt_source x) : tangentCoordChange I x x x w = w))
  have hinv : ∀ᶠ p in 𝓝 x,
      (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x p)).IsInvertible :=
    ((hcont.self_of_nhds.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt x,
      Eventually.of_forall hrange⟩)) :
        Tendsto (fun p ↦ fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
          (extChartAt I x p)) (𝓝 x) _)
      (ContinuousLinearEquiv.isOpen.mem_nhds (by rw [hD₀]; exact hd))
  have hball : ∀ᶠ p in 𝓝 x, φ p ∈ Metric.closedBall (φ x) 1 :=
    (hφ.continuousOn.continuousAt hU).eventually (Metric.closedBall_mem_nhds _ one_pos)
  obtain ⟨C, ⟨hCn, hCc⟩, hCs⟩ := (compact_basis_nhds x).mem_iff.1
    ((hi.eventually_map_nhdsWithin_eq hU hφ.continuousOn h).and (hsmooth.and (hinv.and
      (hcont.and (hball.and ((eventually_mem_nhds_iff.2 hU).and
        (extChartAt_source_mem_nhds (I := I) x)))))))
  exact ⟨C, hCn, hCc, fun p hp ↦ (hCs hp).2.2.2.2.2.2, hi.mono fun p hp ↦
    mem_of_mem_nhds (hCs hp).2.2.2.2.2.1, image_subset_iff.2 fun p hp ↦ (hCs hp).2.2.2.2.1,
    fun p hp ↦ ⟨(hCs hp).2.1, (hCs hp).1, (hCs hp).2.2.1, (hCs hp).2.2.2.1⟩⟩

/-- Polyhedrality at a class `n ≥ 1` is open: a straightening at `x` straightens `A` at every
nearby point, at the same class. At class `0` the derivative is asked invertible at `x` only. -/
lemma Manifold.IsLocallyPolyhedralAt.eventually [CompleteSpace E] [IsManifold I 1 M]
    [LocallyCompactSpace M] {n : WithTop ℕ∞} (hn : 1 ≤ n) {A : Set M} {x : M}
    (h : Manifold.IsLocallyPolyhedralAt I n A x) :
    ∀ᶠ p in 𝓝 x, Manifold.IsLocallyPolyhedralAt I n A p := by
  obtain ⟨U, hU, φ, hφ, hi, hd, a, b, ℓ, c, hgerm⟩ := h
  obtain ⟨C, hC, -, hCs, -, -, hCp⟩ := Manifold.exists_isCompact_of_map_nhdsWithin_eq I hU
    (hφ.of_le hn) hi hd hgerm
  filter_upwards [hC, eventually_mem_nhds_iff.2 hU] with p hp hpU
  exact ⟨U, hpU, φ, hφ, hi, Manifold.isInvertible_mfderiv_of_fderivWithin I (hCs hp)
    ((hCp p hp).1.mdifferentiableAt one_ne_zero) (hCp p hp).2.2.1, a, b, ℓ, c, (hCp p hp).2.1⟩

open Metric in
open scoped NNReal in
/-- At a point where `A` is polyhedral through a `C^n` straightening `φ`, `1 ≤ n`, there is an
open `V ∋ x₀` inside the chart domain at `x₀` on which `φ` is `C^n`, injective, of invertible
derivative and carries the germ of `A` at every point onto that of the polyhedron `P`, with
`A ∩ V = V ∩ φ⁻¹ P` as in Bourbaki 11.3.1; `φ '' V` is a neighbourhood within `P` of each of its
points, `φ` has a left inverse `g` on `V`, `C^n` within `φ '' V` (corners included), and `φ` read
in the chart at `x₀` is Lipschitz on the reading of `V`. -/
lemma Manifold.IsLocallyPolyhedralAt.exists_isOpen_straightening [FiniteDimensional ℝ E]
    {n : WithTop ℕ∞} [IsManifold I n M] (hn : 1 ≤ n) {A : Set M} {x₀ : M}
    (hx₀ : Manifold.IsLocallyPolyhedralAt I n A x₀) :
    ∃ (V : Set M) (φ : M → E) (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ)
      (c : Fin a → Fin b → ℝ) (g : E → M) (L : ℝ≥0), IsOpen V ∧ x₀ ∈ V ∧
      V ⊆ (extChartAt I x₀).source ∧ InjOn φ V ∧
      (∀ p ∈ V, ContMDiffAt I 𝓘(ℝ, E) n φ p ∧ (mfderiv I 𝓘(ℝ, E) φ p).IsInvertible ∧
        map φ (𝓝[A] p) = 𝓝[⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}] (φ p)) ∧
      (∀ p ∈ V, p ∈ A ↔ φ p ∈ ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) ∧
      (∀ z ∈ φ '' V, φ '' V ∈ 𝓝[⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}] z) ∧
      (∀ p ∈ V, g (φ p) = p) ∧ (∀ z ∈ φ '' V, ContMDiffWithinAt 𝓘(ℝ, E) I n g (φ '' V) z) ∧
      LipschitzOnWith L (φ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ '' V) := by
  have : IsManifold I 1 M := IsManifold.of_le hn
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨U, hU, φ, hφ, hi, hd, a, b, ℓ, c, hgerm⟩ := hx₀
  obtain ⟨C, hC, -, -, hCi, -, hCp⟩ := Manifold.exists_isCompact_of_map_nhdsWithin_eq I hU
    (hφ.of_le hn) hi hd hgerm
  obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.mem_nhdsWithin_iff.1
    (Manifold.extChartAt_target_inter_preimage_mem_nhdsWithin I
      (isOpen_interior.inter isOpen_interior) (mem_extChartAt_target x₀)
      (by rw [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
          exact ⟨mem_interior_iff_mem_nhds.2 hC, mem_interior_iff_mem_nhds.2 hU⟩ :
        (extChartAt I x₀).symm (extChartAt I x₀ x₀) ∈ interior C ∩ interior U))
  have hφc : ContDiffOn ℝ n (φ ∘ (extChartAt I x₀).symm) (range I ∩ ball (extChartAt I x₀ x₀) r₀) :=
    fun w hw ↦ by
      obtain ⟨hwt, -, hwU⟩ := hr₀s ⟨hw.2, hw.1⟩
      rw [← (extChartAt I x₀).right_inv hwt]
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] using
        ((contMDiffAt_iff_of_mem_source
          (by simpa [extChartAt_source] using (extChartAt I x₀).map_target hwt)
          (by rw [chartAt_self_eq]; trivial :
            φ ((extChartAt I x₀).symm w) ∈ (chartAt E (φ x₀)).source)).1
          (hφ.contMDiffAt (mem_interior_iff_mem_nhds.1 hwU))).2.mono inter_subset_left
  obtain ⟨V₁, hV₁, -, g, hg, hgc⟩ := ContDiffOn.exists_contDiffOn_localInverse_of_convex
    I.convex_range I.nonempty_interior isOpen_ball hn hφc
    ⟨extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀), mem_ball_self hr₀⟩
    (hCp x₀ (mem_of_mem_nhds hC)).2.2.1
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV₁
  have hr₁ : ball (extChartAt I x₀ x₀) (min r (r₀ / 2)) ⊆ V₁ :=
    (ball_subset_ball (min_le_left _ _)).trans hrV
  have hr₁₀ : closedBall (extChartAt I x₀ x₀) (min r (r₀ / 2)) ⊆ ball (extChartAt I x₀ x₀) r₀ :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₀))
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (extChartAt I x₀ x₀) (min r (r₀ / 2))).inter_right
    I.isClosed_range).exists_bound_of_continuousOn
    ((hφc.continuousOn_fderivWithin (I.uniqueDiffOn.inter isOpen_ball) hn).mono
      fun w hw ↦ ⟨hw.2, hr₁₀ hw.1⟩)
  have hLip : LipschitzOnWith (Real.toNNReal B) (φ ∘ (extChartAt I x₀).symm)
      (range I ∩ ball (extChartAt I x₀ x₀) (min r (r₀ / 2))) :=
    (I.convex_range.inter (convex_ball _ _)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun w hw ↦ ((hφc.differentiableOn (zero_lt_one.trans_le hn).ne' w
        ⟨hw.1, hr₁₀ (ball_subset_closedBall hw.2)⟩).hasFDerivWithinAt).mono
          fun v hv ↦ ⟨hv.1, hr₁₀ (ball_subset_closedBall hv.2)⟩)
      fun w hw ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
        exact (hB w ⟨ball_subset_closedBall hw.2, hw.1⟩).trans (le_max_left _ _)
  have hV₀o : IsOpen ((extChartAt I x₀).source ∩
      extChartAt I x₀ ⁻¹' ball (extChartAt I x₀ x₀) (min r (r₀ / 2))) :=
    isOpen_extChartAt_preimage' x₀ isOpen_ball
  have hV₀ : ∀ p ∈ (extChartAt I x₀).source ∩
      extChartAt I x₀ ⁻¹' ball (extChartAt I x₀ x₀) (min r (r₀ / 2)),
      p ∈ interior C ∩ interior U := fun p hp ↦ by
    simpa only [mem_preimage, (extChartAt I x₀).left_inv hp.1] using
      (hr₀s ⟨hr₁₀ (ball_subset_closedBall hp.2),
      extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hp.1)⟩).2
  set V₀ := (extChartAt I x₀).source ∩
    extChartAt I x₀ ⁻¹' ball (extChartAt I x₀ x₀) (min r (r₀ / 2)) with hV₀def
  have hx₀V₀ : x₀ ∈ V₀ := ⟨mem_extChartAt_source x₀, mem_ball_self (lt_min hr (half_pos hr₀))⟩
  obtain ⟨O, hOo, hxO, hOP⟩ := mem_nhdsWithin.1
    (hgerm.ge (image_mem_map (inter_mem_nhdsWithin A (hV₀o.mem_nhds hx₀V₀))))
  have hVo : IsOpen (V₀ ∩ φ ⁻¹' O) :=
    (hφ.continuousOn.mono fun p hp ↦ interior_subset (hV₀ p hp).2).isOpen_inter_preimage hV₀o hOo
  have hVC : ∀ p ∈ V₀ ∩ φ ⁻¹' O, p ∈ C := fun p hp ↦ interior_subset (hV₀ p hp.1).1
  have hrg : ∀ p ∈ V₀ ∩ φ ⁻¹' O, extChartAt I x₀ p ∈ range I ∩ V₁ := fun p hp ↦
    ⟨extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hp.1.1), hr₁ hp.1.2⟩
  have hφe : ∀ p ∈ V₀ ∩ φ ⁻¹' O, (φ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ p) = φ p :=
    fun p hp ↦ by rw [Function.comp_apply, (extChartAt I x₀).left_inv hp.1.1]
  have hgφ : ∀ p ∈ V₀ ∩ φ ⁻¹' O, g (φ p) = extChartAt I x₀ p := fun p hp ↦ by
    rw [← hφe p hp, hg _ (hrg p hp)]
  refine ⟨V₀ ∩ φ ⁻¹' O, φ, a, b, ℓ, c, (extChartAt I x₀).symm ∘ g, Real.toNNReal B, hVo,
    ⟨hx₀V₀, hxO⟩, fun p hp ↦ hp.1.1, hCi.mono hVC, fun p hp ↦ ⟨hφ.contMDiffAt
      (mem_interior_iff_mem_nhds.1 (hV₀ p hp.1).2), Manifold.isInvertible_mfderiv_of_fderivWithin I
      hp.1.1 ((hCp p (hVC p hp)).1.mdifferentiableAt one_ne_zero) (hCp p (hVC p hp)).2.2.1,
      (hCp p (hVC p hp)).2.1⟩, fun p hp ↦ ⟨fun hpA ↦ mem_preimage.1 (mem_of_mem_nhdsWithin hpA
        (mem_map.1 ((hCp p (hVC p hp)).2.1.le self_mem_nhdsWithin) :
          φ ⁻¹' (⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}) ∈ 𝓝[A] p)), fun hφP ↦ ?_⟩, ?_,
    fun p hp ↦ ?_, ?_, ?_⟩
  · obtain ⟨q, ⟨hqA, hqV₀⟩, hq⟩ := hOP ⟨hp.2, hφP⟩
    rwa [← hCi (interior_subset (hV₀ q hqV₀).1) (hVC p hp) hq]
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_nhdsWithin.2 ⟨O, hOo, hp.2, fun z hz ↦ by
      obtain ⟨q, ⟨-, hqV₀⟩, rfl⟩ := hOP hz
      exact ⟨q, ⟨hqV₀, hz.1⟩, rfl⟩⟩
  · rw [Function.comp_apply, hgφ p hp, (extChartAt I x₀).left_inv hp.1.1]
  · rintro _ ⟨p, hp, rfl⟩
    refine (contMDiffOn_extChartAt_symm (n := n) x₀ (g (φ p)) (by
      rw [hgφ p hp]; exact (extChartAt I x₀).map_source hp.1.1)).comp (φ p)
      (contMDiffWithinAt_iff_contDiffWithinAt.2 ((hgc.mono ?_) (φ p) ⟨p, hp, rfl⟩)) ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨extChartAt I x₀ q, hrg q hq, hφe q hq⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [hgφ q hq]
      exact (extChartAt I x₀).map_source hq.1.1
  · refine hLip.mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hp.1.1), hp.1.2⟩

/-- On a manifold without boundary, `Set.univ` has no regular boundary: at an interior point a
straightening carries `𝓝 x` onto `𝓝 (φ x)`, which is no half-space germ. -/
lemma Manifold.regularBoundary_univ_eq_empty [CompleteSpace E] [BoundarylessManifold I M]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) : Manifold.regularBoundary I n (univ : Set M) = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨U, hU, φ, hφ, _, hd, ℓ, hℓ, h⟩ ↦ ?_
  have hev : ∀ᶠ y in 𝓝 (φ x), ℓ y ≤ ℓ (φ x) := by
    rw [← (hφ.contMDiffAt hU).map_nhds_eq_of_isInvertible_mfderiv (by simpa using hn)
      BoundarylessManifold.isInteriorPoint hd, ← nhdsWithin_univ, h]
    exact self_mem_nhdsWithin
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hℓ
  have hv' : ℓ v ≠ 0 := by simpa using hv
  have hpath : Tendsto (fun t : ℝ ↦ φ x + t • ((ℓ v)⁻¹ • v)) (𝓝 0) (𝓝 (φ x)) :=
    Continuous.tendsto' (by fun_prop) 0 _ (by simp)
  obtain ⟨t, hle, ht⟩ := (((hpath.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
    hev).and self_mem_nhdsWithin).exists
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hv', mul_one] at hle
  linarith [(ht : (0 : ℝ) < t)]

/-!
## B. Transversal constraint families are locally polyhedral
-/

/-- If the chart reading of `A` near `x`, cut by the model range, is `Φ ⁻¹' P` near the chart image
of `x`, with `Φ` strictly differentiable there with invertible derivative, then
`Φ ∘ extChartAt I x` carries the germ of `A` at `x` onto that of `P`. -/
lemma Manifold.map_nhdsWithin_eq_of_hasStrictFDerivAt [CompleteSpace E] {A : Set M} {x : M}
    {Φ : E → E} {Φ' : E ≃L[ℝ] E} (hΦ : HasStrictFDerivAt Φ (Φ' : E →L[ℝ] E) (extChartAt I x x))
    {P : Set E}
    (hA : ((extChartAt I x).symm ⁻¹' A ∩ range I : Set E) =ᶠ[𝓝 (extChartAt I x x)] Φ ⁻¹' P) :
    map (Φ ∘ extChartAt I x) (𝓝[A] x) = 𝓝[P] (Φ (extChartAt I x x)) := by
  rw [← map_map, map_extChartAt_nhdsWithin, nhdsWithin_eq_iff_eventuallyEqSet.2 hA]
  exact (hΦ.toOpenPartialHomeomorph Φ).map_nhdsWithin_preimage_eq
    hΦ.mem_toOpenPartialHomeomorph_source P

/-- A map `φ : M → E`, `C^n` near `x`, equal near `x` to `Φ ∘ extChartAt I x` with `Φ` strictly
differentiable at the chart image of `x` with invertible derivative, is `C^n` and injective on a
neighbourhood of `x`, has invertible derivative at `x`, and carries the germ of `A` onto that of
`P` as soon as the chart reading of `A`, cut by the model range, is `Φ ⁻¹' P` near the chart
image. -/
lemma Manifold.exists_map_nhdsWithin_eq_of_hasStrictFDerivAt [CompleteSpace E]
    [IsManifold I 1 M] {n : WithTop ℕ∞} {A : Set M} {x : M} {φ : M → E} {U : Set M}
    (hU : U ∈ 𝓝 x) (hφ : ContMDiffOn I 𝓘(ℝ, E) n φ U) {Φ : E → E} {Φ' : E ≃L[ℝ] E}
    (hΦ : HasStrictFDerivAt Φ (Φ' : E →L[ℝ] E) (extChartAt I x x))
    (hφΦ : φ =ᶠ[𝓝 x] Φ ∘ extChartAt I x) {P : Set E}
    (hA : ((extChartAt I x).symm ⁻¹' A ∩ range I : Set E) =ᶠ[𝓝 (extChartAt I x x)] Φ ⁻¹' P) :
    ∃ V ∈ 𝓝 x, ContMDiffOn I 𝓘(ℝ, E) n φ V ∧ InjOn φ V ∧
      (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible ∧ map φ (𝓝[A] x) = 𝓝[P] (φ x) := by
  obtain ⟨V, hV, hVφ⟩ := hφΦ.exists_mem
  refine ⟨U ∩ V ∩ ((extChartAt I x).source ∩
      extChartAt I x ⁻¹' (hΦ.toOpenPartialHomeomorph Φ).source),
    inter_mem (inter_mem hU hV) (inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds
        ((hΦ.toOpenPartialHomeomorph Φ).open_source.mem_nhds
          hΦ.mem_toOpenPartialHomeomorph_source))), hφ.mono fun _ hp ↦ hp.1.1,
    fun p hp q hq hpq ↦ (extChartAt I x).injOn hp.2.1 hq.2.1
      ((hΦ.toOpenPartialHomeomorph Φ).injOn hp.2.2 hq.2.2
        ((hVφ hp.1.2).symm.trans (hpq.trans (hVφ hq.1.2)))),
    (((hasMFDerivAt_iff_hasFDerivAt.2 hΦ.hasFDerivAt).comp x
      (mdifferentiableAt_extChartAt (mem_chart_source H x)).hasMFDerivAt)
        |>.congr_of_eventuallyEq_abuse hφΦ).mfderiv ▸
          (ContinuousLinearMap.IsInvertible.comp ⟨Φ', rfl⟩
            (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x))), ?_⟩
  rw [map_congr (eventually_nhdsWithin_of_eventually_nhds hφΦ), hφΦ.self_of_nhds]
  exact Manifold.map_nhdsWithin_eq_of_hasStrictFDerivAt I hΦ hA

/-- Straightening at a point (Bourbaki 11.1.3 c): at a point `x` of `{∀ i, g i ≤ 0}`, finitely
many constraints `g` on `M`, continuous at `x` where inactive and `C^r` near `x` where active,
together with finitely many constraints `h` on `E` that cut the model range near the chart image,
continuous there where inactive and `C^r` near it where active, all with independent active
derivatives `ℓ`, give a straightening of class `r` carrying the germ of the set at `x` onto the
germ of the orthant `{∀ k, ℓ k ≤ 0}` at `φ x`, with `ℓ k (φ x) = 0`; corners and `ω` included.
In the chart at `x` the straightening is `y ↦ y - y₀ + R ((g, h)(y) - ℓ (y - y₀))`, `R` a
continuous right inverse of `ℓ`; it need not preserve `range I`. -/
lemma Manifold.exists_map_nhdsWithin_eq_of_linearIndependent [CompleteSpace E]
    {ι : Type*} [Finite ι] {g : ι → M → ℝ} {κ : Type*} [Finite κ] {h : κ → E → ℝ}
    {r : WithTop ℕ∞} (hr : 1 ≤ r) [IsManifold I r M] {x : M} (hA : ∀ i, g i x ≤ 0)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hg : ∀ i, g i x = 0 → ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) r (g i) y)
    (hI : ∀ᶠ y in 𝓝 (extChartAt I x x), y ∈ range I ↔ ∀ j, h j y ≤ 0)
    (hhc : ∀ j, h j (extChartAt I x x) ≠ 0 → ContinuousAt (h j) (extChartAt I x x))
    (hh : ∀ j, h j (extChartAt I x x) = 0 →
      ∀ᶠ z in 𝓝 (extChartAt I x x), ContDiffAt ℝ r (h j) z)
    (htr : LinearIndependent ℝ
      (Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
        (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x)))) :
    ∃ U ∈ 𝓝 x, ∃ φ : M → E, ContMDiffOn I 𝓘(ℝ, E) r φ U ∧ InjOn φ U ∧
      (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible ∧
      (∀ k, Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
        (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x)) k
          (φ x) = 0) ∧
      map φ (𝓝[{x | ∀ i, g i x ≤ 0}] x) = 𝓝[{w | ∀ k, Sum.elim
        (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
        (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x)) k w ≤ 0}]
          (φ x) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have : IsManifold I 1 M := IsManifold.of_le hr
  set ex := extChartAt I x x
  set ℓ := Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
    (fun j : {j // h j ex = 0} ↦ fderiv ℝ (h j) ex)
  obtain ⟨R, hR⟩ := (htr : LinearIndependent ℝ ℓ).exists_continuousLinearMap_apply_eq
  have hexr : ex ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hx0 : (extChartAt I x).symm ex = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hgx : ∀ᶠ p in 𝓝 x, (∀ i, g i x ≠ 0 → g i p < 0) ∧
      ∀ i : {i // g i x = 0}, ContMDiffAt I 𝓘(ℝ) r (g i) p :=
    (eventually_all.2 fun i ↦ if h0 : g i x = 0 then Eventually.of_forall fun _ h' ↦
      (h' h0).elim else ((hgc i h0).eventually (gt_mem_nhds
        (lt_of_le_of_ne (hA i) h0))).mono fun _ hp _ ↦ hp).and
      (eventually_all.2 fun i ↦ hg i i.2)
  have hQ : ∀ᶠ y in 𝓝 ex, ((y ∈ range I ↔ ∀ j : {j // h j ex = 0}, h j y ≤ 0) ∧
      (y ∈ range I → y ∈ (extChartAt I x).target ∧
        ((∀ i, g i x ≠ 0 → g i ((extChartAt I x).symm y) < 0) ∧
          ∀ i : {i // g i x = 0}, ContMDiffAt I 𝓘(ℝ) r (g i) ((extChartAt I x).symm y)))) ∧
      ∀ j : {j // h j ex = 0}, ContDiffAt ℝ r (h j) y := by
    filter_upwards [hI, (eventually_all.2 fun j ↦ if h0 : h j ex = 0 then
      Eventually.of_forall fun _ h' ↦ (h' h0).elim else ((hhc j h0).eventually (gt_mem_nhds
        (lt_of_le_of_ne ((hI.self_of_nhds.1 hexr) j) h0))).mono fun _ hp _ ↦ hp :
        ∀ᶠ y in 𝓝 ex, ∀ j, h j ex ≠ 0 → h j y < 0),
      eventually_nhdsWithin_iff.1 (Filter.Eventually.and (extChartAt_target_mem_nhdsWithin x)
        (Tendsto.eventually (map_extChartAt_symm_nhdsWithin_range (I := I) x).le hgx)),
      eventually_all.2 fun j : {j // h j ex = 0} ↦ hh j j.2] with y hy hneg hs hT
    refine ⟨⟨⟨fun hyr j ↦ hy.1 hyr j, fun hj ↦ hy.2 fun j ↦ ?_⟩, hs⟩, hT⟩
    by_cases h0 : h j ex = 0
    · exact hj ⟨j, h0⟩
    · exact (hneg j h0).le
  have hGd : ∀ i : {i // g i x = 0}, HasFDerivWithinAt
      (fun y ↦ g i ((extChartAt I x).symm y)) (ℓ (Sum.inl i)) (range I) ex := fun i ↦
    ((hgx.self_of_nhds.2 i).mdifferentiableAt
      (zero_lt_one.trans_le hr).ne').hasMFDerivAt.hasFDerivWithinAt_comp_extChartAt_symm
  have hGc : ∀ y ∈ (extChartAt I x).target, (∀ i : {i // g i x = 0},
      ContMDiffAt I 𝓘(ℝ) r (g i) ((extChartAt I x).symm y)) → ∀ i : {i // g i x = 0},
      ContDiffWithinAt ℝ 1 (fun y ↦ g i ((extChartAt I x).symm y)) (range I) y :=
    fun y hy hs i ↦ (contMDiffWithinAt_iff_contDiffWithinAt.1 ((hs i).comp_contMDiffWithinAt y
      (contMDiffWithinAt_extChartAt_symm_range x hy))).of_le hr
  obtain ⟨V, hV, G, hG, hGf⟩ :=
    ContDiffOn.exists_contDiffOn_extension_of_linearIndependent_fderiv (n := 1) le_rfl
      (fun j ↦ if h0 : h j ex = 0 then (hh j h0).self_of_nhds.continuousAt else hhc j h0)
      (fun j hj ↦ by exact_mod_cast (hh j hj).self_of_nhds.of_le hr)
      ((htr : LinearIndependent ℝ ℓ).comp Sum.inr Sum.inr_injective) hQ
      (f := fun y (i : {i // g i x = 0}) ↦ g i ((extChartAt I x).symm y)) fun y hy ↦
        contDiffWithinAt_pi.2 fun i ↦ (hGc y (hy.2.1.2 (hy.2.1.1.2 fun j ↦ hy.1 j)).1
          (hy.2.1.2 (hy.2.1.1.2 fun j ↦ hy.1 j)).2.2 i).mono fun w hw ↦
            hw.2.1.1.2 fun j ↦ hw.1 j
  have hGt : ∀ᶠ y in 𝓝 ex, y ∈ range I →
      ∀ i : {i // g i x = 0}, G y i = g i ((extChartAt I x).symm y) := by
    filter_upwards [hI, hV] with y hy hyV hyr i
    exact congrFun (hGf ⟨hy.1 hyr, hyV⟩) i
  have hGa : ∀ i : {i // g i x = 0}, ContDiffAt ℝ 1 (fun y ↦ G y i) ex := fun i ↦
    contDiffAt_pi.1 ((by exact_mod_cast hG : ContDiffOn ℝ 1 G V).contDiffAt hV) i
  have hGts : ∀ i : {i // g i x = 0},
      HasStrictFDerivAt (fun y ↦ G y i) (ℓ (Sum.inl i)) ex := fun i ↦
    ((hGa i).hasStrictFDerivAt_fderiv one_ne_zero).congr_fderiv ((I.uniqueDiffOn ex hexr).eq
      ((hGa i).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
      ((hGd i).congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 (hGt.mono fun y hy hyr ↦
        hy hyr i)) (hGt.self_of_nhds hexr i)))
  set Φ : E → E := fun y ↦ y - ex + R fun k ↦ Sum.elim (fun i y ↦ G y i)
    (fun (j : {j // h j ex = 0}) y ↦ h j y) k y - ℓ k (y - ex)
  have hΦs : HasStrictFDerivAt Φ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) ex :=
    hasStrictFDerivAt_sub_add_pi_sub (Sum.forall.2 ⟨hGts,
      fun j ↦ (hQ.self_of_nhds.2 j).hasStrictFDerivAt_fderiv (zero_lt_one.trans_le hr).ne'⟩) R
  have hℓΦ : ∀ y k, ℓ k (Φ y) = Sum.elim (fun i y ↦ G y i)
      (fun (j : {j // h j ex = 0}) y ↦ h j y) k y := fun y k ↦ by
    simp only [Φ, map_add]
    rw [hR]
    exact add_sub_cancel _ _
  set φ : M → E := fun p ↦ extChartAt I x p - ex + R fun k ↦
    Sum.elim (fun (i : {i // g i x = 0}) p ↦ g i p)
      (fun (j : {j // h j ex = 0}) p ↦ h j (extChartAt I x p)) k p - ℓ k (extChartAt I x p - ex)
  have hφU : ∀ᶠ p in 𝓝 x, p ∈ (chartAt H x).source ∧
      (∀ i : {i // g i x = 0}, ContMDiffAt I 𝓘(ℝ) r (g i) p) ∧
      (∀ j : {j // h j ex = 0}, ContDiffAt ℝ r (h j) (extChartAt I x p)) ∧
      φ p = Φ (extChartAt I x p) := by
    filter_upwards [chart_source_mem_nhds H x, hgx, (continuousAt_extChartAt x).eventually hQ,
      (continuousAt_extChartAt x).eventually hGt] with p hp hpg hpQ hpG
    refine ⟨hp, hpg.2, hpQ.2, congrArg (fun w ↦ extChartAt I x p - ex + R w)
      (funext (Sum.forall.2 ⟨fun i ↦ congrArg (· - ℓ (Sum.inl i) (extChartAt I x p - ex)) ?_,
        fun j ↦ rfl⟩))⟩
    exact ((hpG (extChartAt_target_subset_range x ((extChartAt I x).map_source
      (by rwa [extChartAt_source]))) i).trans (congrArg (g i)
      ((extChartAt I x).left_inv (by rwa [extChartAt_source])))).symm
  have hkey : ((extChartAt I x).symm ⁻¹' {x | ∀ i, g i x ≤ 0} ∩ range I : Set E) =ᶠ[𝓝 ex]
      Φ ⁻¹' {w | ∀ k, ℓ k w ≤ 0} := by
    refine eventuallyEqSet_iff.2 ((hQ.and hGt).mono fun y hy ↦ ?_)
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hℓΦ, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]
    exact ⟨fun hyA ↦ ⟨fun i ↦ (hy.2 hyA.2 i).trans_le (hyA.1 i), hy.1.1.1.1 hyA.2⟩,
      fun hyA ↦ ⟨fun i ↦ if h0 : g i x = 0 then
        (hy.2 (hy.1.1.1.2 hyA.2) ⟨i, h0⟩).symm.trans_le (hyA.1 ⟨i, h0⟩) else
        ((hy.1.1.2 (hy.1.1.1.2 hyA.2)).2.1 i h0).le, hy.1.1.1.2 hyA.2⟩⟩
  obtain ⟨U, hU, hφ, hi, hd, hmap⟩ := Manifold.exists_map_nhdsWithin_eq_of_hasStrictFDerivAt I
    hφU (fun p hp ↦
    (((contMDiffAt_extChartAt' hp.1).sub contMDiffAt_const).add
      (R.contDiff.contMDiff.contMDiffAt.comp p (contMDiffAt_pi_module_iff.2 (Sum.forall.2
        ⟨fun i ↦ (hp.2.1 i).sub ((ℓ _).contDiff.contMDiff.contMDiffAt.comp p
          ((contMDiffAt_extChartAt' hp.1).sub contMDiffAt_const)),
        fun j ↦ ((hp.2.2.1 j).comp_contMDiffAt (contMDiffAt_extChartAt' hp.1)).sub
          ((ℓ _).contDiff.contMDiff.contMDiffAt.comp p
            ((contMDiffAt_extChartAt' hp.1).sub contMDiffAt_const))⟩)))).contMDiffWithinAt)
    hΦs (hφU.mono fun p hp ↦ hp.2.2.2) hkey
  refine ⟨U, hU, φ, hφ, hi, hd, fun k ↦ ?_, hmap⟩
  rw [hφU.self_of_nhds.2.2.2, hℓΦ]
  rcases k with i | j
  · exact (hGt.self_of_nhds hexr i).trans ((congrArg (g i) hx0).trans i.2)
  · exact j.2

/-- Finitely many constraints `g` on `M`, continuous on `K` and `C^r` near each active point,
together with finitely many constraints `h` on `E` that cut the model range near the chart images,
continuous at the chart images and `C^r` near them where active, all transverse, cut a set that is
locally polyhedral at class `r` at every point of `K`, corners and `r = ω` included (Bourbaki
11.1.3 c, 11.3.1). `CompleteSpace E` is used by the inverse function theorem. -/
lemma Manifold.isLocallyPolyhedralAt_of_linearIndependent [CompleteSpace E]
    {ι : Type*} [Finite ι] {g : ι → M → ℝ} {κ : Type*} [Finite κ] {h : κ → E → ℝ} {K : Set M}
    {r : WithTop ℕ∞} (hr : 1 ≤ r) [IsManifold I r M] (hgc : ∀ i, ∀ x ∈ K, ContinuousAt (g i) x)
    (hg : ∀ i, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, g i x = 0 →
      ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) r (g i) y)
    (hI : ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K,
      ∀ᶠ y in 𝓝 (extChartAt I x x), y ∈ range I ↔ ∀ j, h j y ≤ 0)
    (hhc : ∀ j, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, ContinuousAt (h j) (extChartAt I x x))
    (hh : ∀ j, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, h j (extChartAt I x x) = 0 →
      ∀ᶠ z in 𝓝 (extChartAt I x x), ContDiffAt ℝ r (h j) z)
    (htr : ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, LinearIndependent ℝ
      (Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
        (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x))))
    {x : M} (hx : x ∈ K) : Manifold.IsLocallyPolyhedralAt I r {x | ∀ i, g i x ≤ 0} x := by
  have : IsManifold I 1 M := IsManifold.of_le hr
  by_cases hA : ∀ i, g i x ≤ 0
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 hA
    refine ⟨(chartAt H x).source, chart_source_mem_nhds H x, extChartAt I x,
      contMDiffOn_extChartAt, extChartAt_source I x ▸ (extChartAt I x).injOn,
      isInvertible_mfderiv_extChartAt (mem_extChartAt_source x), 0, 0, finZeroElim,
      finZeroElim, ?_⟩
    rw [iUnion_of_empty, nhdsWithin_empty, map_eq_bot_iff, ← empty_mem_iff_bot]
    exact mem_of_superset (inter_mem_nhdsWithin _
      ((hgc i x hx).preimage_mem_nhds (Ioi_mem_nhds (not_le.1 hi))))
      fun y hy ↦ (not_le.2 hy.2 (hy.1 i)).elim
  obtain ⟨U, hU, φ, hφ, hi, hd, -, hmap⟩ :=
    Manifold.exists_map_nhdsWithin_eq_of_linearIndependent I hr hA (fun i _ ↦ hgc i x hx)
      (fun i ↦ hg i x ⟨hA, hx⟩) (hI x ⟨hA, hx⟩) (fun j _ ↦ hhc j x ⟨hA, hx⟩)
      (fun j ↦ hh j x ⟨hA, hx⟩) (htr x ⟨hA, hx⟩)
  set ℓ := Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
    (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x))
  have hP : {w | ∀ k, ℓ k w ≤ 0} = ⋃ _ : Fin 1, ⋂ m : Fin (Nat.card
      ({i // g i x = 0} ⊕ {j // h j (extChartAt I x x) = 0})),
        {w | ℓ ((Finite.equivFin _).symm m) w ≤ 0} := by
    rw [iUnion_const]
    ext w
    simp only [mem_iInter, mem_ofPred_eq]
    exact (Finite.equivFin _).forall_congr_left (p := fun k ↦ ℓ k w ≤ 0)
  exact ⟨U, hU, φ, hφ, hi, hd, _, _, _, _, hP ▸ hmap⟩

/-- Near the chart image of `x ∈ {∀ i, g i ≤ 0}`, a point where the active model constraints are
`≤ 0` lies in the model range, and in the chart reading of the set once the active constraints on
`M`, read through the inverse chart, are `≤ 0` there too: the inactive constraints, continuous
where inactive, are strictly negative nearby. -/
lemma Manifold.eventually_mem_range_and_mem_image {ι : Type*} [Finite ι] {g : ι → M → ℝ}
    {κ : Type*} [Finite κ] {h : κ → E → ℝ} {x : M} (hA : ∀ i, g i x ≤ 0)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hI : ∀ᶠ y in 𝓝 (extChartAt I x x), y ∈ range I ↔ ∀ j, h j y ≤ 0)
    (hhc : ∀ j, h j (extChartAt I x x) ≠ 0 → ContinuousAt (h j) (extChartAt I x x)) :
    ∀ᶠ y in 𝓝 (extChartAt I x x), (∀ j, h j (extChartAt I x x) = 0 → h j y ≤ 0) →
      y ∈ range I ∧ ((∀ i, g i x = 0 → g i ((extChartAt I x).symm y) ≤ 0) →
        y ∈ extChartAt I x '' ({x | ∀ i, g i x ≤ 0} ∩ (extChartAt I x).source)) := by
  classical
  have hexr : extChartAt I x x ∈ range I :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hgx : ∀ᶠ p in 𝓝 x, ∀ i, g i x ≠ 0 → g i p < 0 :=
    eventually_all.2 fun i ↦ if h0 : g i x = 0 then Eventually.of_forall fun _ h' ↦ (h' h0).elim
      else ((hgc i h0).eventually (gt_mem_nhds (lt_of_le_of_ne (hA i) h0))).mono fun _ hp _ ↦ hp
  filter_upwards [hI, (eventually_all.2 fun j ↦ if h0 : h j (extChartAt I x x) = 0 then
      Eventually.of_forall fun _ h' ↦ (h' h0).elim else ((hhc j h0).eventually (gt_mem_nhds
        (lt_of_le_of_ne ((hI.self_of_nhds.1 hexr) j) h0))).mono fun _ hp _ ↦ hp :
        ∀ᶠ y in 𝓝 (extChartAt I x x), ∀ j, h j (extChartAt I x x) ≠ 0 → h j y < 0),
      eventually_nhdsWithin_iff.1 (Filter.Eventually.and (extChartAt_target_mem_nhdsWithin x)
        (Tendsto.eventually (map_extChartAt_symm_nhdsWithin_range (I := I) x).le hgx))]
    with y hy hneg hs hjle
  have hyr : y ∈ range I := hy.2 fun j ↦ if h0 : h j (extChartAt I x x) = 0 then hjle j h0
    else (hneg j h0).le
  exact ⟨hyr, fun hgle ↦ ⟨(extChartAt I x).symm y, ⟨fun i ↦ if h0 : g i x = 0 then hgle i h0
    else ((hs hyr).2 i h0).le, (extChartAt I x).map_target (hs hyr).1⟩,
    (extChartAt I x).right_inv (hs hyr).1⟩⟩

/-- A regular boundary point of a transversal family has exactly one active constraint, at every
class `n`, `0` and `ω` included, corners included, with no completeness, finite dimension or
smoothness of the constraints: the inward cone at `x` is a closed half-space `{l ≤ 0}` and lies in
`{ℓ k ≤ 0}` for every active derivative, so independence leaves at most one. Transversality
cannot be dropped: two copies of `v` cut the half-plane `{v ≤ 0}`, regular at `0` with two active
constraints. -/
lemma Manifold.card_add_card_eq_one_of_mem_regularBoundary {ι : Type*} [Finite ι]
    {g : ι → M → ℝ} {κ : Type*} [Finite κ] {h : κ → E → ℝ} {n : WithTop ℕ∞} {x : M}
    (hx : x ∈ Manifold.regularBoundary I n {x | ∀ i, g i x ≤ 0})
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hI : ∀ᶠ y in 𝓝 (extChartAt I x x), y ∈ range I ↔ ∀ j, h j y ≤ 0)
    (hhc : ∀ j, h j (extChartAt I x x) ≠ 0 → ContinuousAt (h j) (extChartAt I x x))
    (htr : LinearIndependent ℝ
      (Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
        (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x)))) :
    Nat.card {i // g i x = 0} + Nat.card {j // h j (extChartAt I x x) = 0} = 1 := by
  obtain ⟨l, hl, hT⟩ := Manifold.posTangentConeAt_extChartAt_image_of_mem_regularBoundary I hx
  rw [inter_comm] at hT
  have hS := Manifold.eventually_mem_range_and_mem_image I
    (Manifold.regularBoundary_subset I n _ hx) hgc hI hhc
  set ℓ := Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
    (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x))
  have hx0 : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hSr : extChartAt I x '' ({x | ∀ i, g i x ≤ 0} ∩ (extChartAt I x).source) ⊆ range I :=
    fun _ ⟨_, hp, hpy⟩ ↦ hpy ▸ extChartAt_target_subset_range x ((extChartAt I x).map_source hp.2)
  have hle : ∀ k u, l u ≤ 0 → ℓ k u ≤ 0 := by
    rintro (⟨i, hi⟩ | ⟨j, hj⟩) u hu
    · exact IsLocalMaxOn.hasFDerivWithinAt_nonpos (f := g i ∘ (extChartAt I x).symm)
        (s := extChartAt I x '' ({x | ∀ i, g i x ≤ 0} ∩ (extChartAt I x).source))
        (eventually_nhdsWithin_of_forall fun _ ⟨p, hp, hpy⟩ ↦ by
          rw [← hpy, comp_apply, comp_apply, (extChartAt I x).left_inv hp.2, hx0, hi]
          exact hp.1 i)
        ((Classical.byContradiction fun hnd ↦ htr.ne_zero (Sum.inl ⟨i, hi⟩)
          (mfderiv_zero_of_not_mdifferentiableAt hnd) :
          MDifferentiableAt I 𝓘(ℝ) (g i) x).hasMFDerivAt.hasFDerivWithinAt_comp_extChartAt_symm.mono
            hSr) (by rwa [hT])
    · exact IsLocalMaxOn.hasFDerivWithinAt_nonpos (f := h j)
        (s := extChartAt I x '' ({x | ∀ i, g i x ≤ 0} ∩ (extChartAt I x).source))
        ((eventually_nhdsWithin_of_eventually_nhds hI).mp
          (eventually_nhdsWithin_of_forall fun _ hy hyI ↦ (hyI.1 (hSr hy) j).trans hj.ge))
        ((Classical.byContradiction fun hnd ↦ htr.ne_zero (Sum.inr ⟨j, hj⟩)
          (fderiv_zero_of_not_differentiableAt hnd) :
          DifferentiableAt ℝ (h j) (extChartAt I x x)).hasFDerivAt.hasFDerivWithinAt)
        (by rwa [hT])
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hl
  obtain ⟨w, hw⟩ : ∃ w, l w = 1 :=
    ⟨(l v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (by simpa using hv)]⟩
  have hmul : ∀ k u, ℓ k u = l u * ℓ k w := fun k u ↦ le_antisymm
    (by simpa [sub_nonpos] using hle k (u - l u • w) (by simp [hw]))
    (by simpa [sub_nonpos] using hle k (l u • w - u) (by simp [hw]))
  rw [← Nat.card_sum, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun k₁ k₂ ↦ Classical.byContradiction fun hk ↦ htr.ne_zero k₂
    (ContinuousLinearMap.ext fun u ↦ ?_)⟩, not_isEmpty_iff.1 fun hne ↦ ?_⟩
  · rw [hmul k₂ u, ((LinearIndepOn.pair_iff ℓ hk).1 (htr.linearIndepOn _) (ℓ k₂ w) (-ℓ k₁ w)
      (ContinuousLinearMap.ext fun u ↦ by simp [hmul k₁ u, hmul k₂ u]; ring)).1]
    simp
  · have hw' : w ∈ posTangentConeAt (extChartAt I x '' ({x | ∀ i, g i x ≤ 0} ∩
        (extChartAt I x).source)) (extChartAt I x x) :=
      mem_posTangentConeAt_of_frequently_mem (((Continuous.tendsto' (by fun_prop) 0 _ (by simp) :
        Tendsto (fun t : ℝ ↦ extChartAt I x x + t • w) (𝓝 0) (𝓝 (extChartAt I x x))).mono_left
          nhdsWithin_le_nhds).eventually (hS.mono fun y hy ↦ (hy fun j hj ↦ isEmptyElim
            (Sum.inr ⟨j, hj⟩ : {i // g i x = 0} ⊕ {j // h j (extChartAt I x x) = 0})).2
              fun i hi ↦ isEmptyElim (Sum.inl ⟨i, hi⟩ :
                {i // g i x = 0} ⊕ {j // h j (extChartAt I x x) = 0}))).frequently
    rw [hT, mem_ofPred_eq, hw] at hw'
    exact absurd hw' (by norm_num)

/-- A point with exactly one active transverse constraint is a regular boundary point, at the
class `r` of the constraints, `ω` and corners included: the straightening at `x` carries the germ
of the set onto the half-space of the one active derivative. -/
lemma Manifold.mem_regularBoundary_of_linearIndependent [CompleteSpace E]
    {ι : Type*} [Finite ι] {g : ι → M → ℝ} {κ : Type*} [Finite κ] {h : κ → E → ℝ}
    {r : WithTop ℕ∞} (hr : 1 ≤ r) [IsManifold I r M] {x : M} (hA : ∀ i, g i x ≤ 0)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hg : ∀ i, g i x = 0 → ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) r (g i) y)
    (hI : ∀ᶠ y in 𝓝 (extChartAt I x x), y ∈ range I ↔ ∀ j, h j y ≤ 0)
    (hhc : ∀ j, h j (extChartAt I x x) ≠ 0 → ContinuousAt (h j) (extChartAt I x x))
    (hh : ∀ j, h j (extChartAt I x x) = 0 →
      ∀ᶠ z in 𝓝 (extChartAt I x x), ContDiffAt ℝ r (h j) z)
    (htr : LinearIndependent ℝ
      (Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
        (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x))))
    (h1 : Nat.card {i // g i x = 0} + Nat.card {j // h j (extChartAt I x x) = 0} = 1) :
    x ∈ Manifold.regularBoundary I r {x | ∀ i, g i x ≤ 0} := by
  obtain ⟨U, hU, φ, hφ, hi, hd, h0, hmap⟩ :=
    Manifold.exists_map_nhdsWithin_eq_of_linearIndependent I hr hA hgc hg hI hhc hh htr
  obtain ⟨k, hk⟩ := Nat.card_eq_one_iff_exists.1 (Nat.card_sum.trans h1)
  refine ⟨U, hU, φ, hφ, hi, hd, _, htr.ne_zero k, hmap.trans ?_⟩
  rw [h0 k]
  congr 1
  ext w
  exact ⟨fun hw ↦ hw k, fun hw k' ↦ by rwa [hk k']⟩

/-- The class-`1` regular boundary of a transversal family of `C¹` constraints is its stratum of
exactly one active constraint, a function on `M` or a constraint of the model range: one direction
holds at every class without smoothness (`Manifold.card_add_card_eq_one_of_mem_regularBoundary`),
the other at the class of the constraints (`Manifold.mem_regularBoundary_of_linearIndependent`). -/
lemma Manifold.mem_regularBoundary_iff_of_linearIndependent [CompleteSpace E]
    [IsManifold I 1 M] {ι : Type*} [Finite ι] {g : ι → M → ℝ} {κ : Type*} [Finite κ]
    {h : κ → E → ℝ} {K : Set M} (hgc : ∀ i, ∀ x ∈ K, ContinuousAt (g i) x)
    (hg : ∀ i, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, g i x = 0 → ContMDiffAt I 𝓘(ℝ) 1 (g i) x)
    (hI : ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K,
      ∀ᶠ y in 𝓝 (extChartAt I x x), y ∈ range I ↔ ∀ j, h j y ≤ 0)
    (hhc : ∀ j, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, ContinuousAt (h j) (extChartAt I x x))
    (hh : ∀ j, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, h j (extChartAt I x x) = 0 →
      ContDiffAt ℝ 1 (h j) (extChartAt I x x))
    (htr : ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, LinearIndependent ℝ
      (Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
        (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x))))
    {x : M} (hx : x ∈ {x | ∀ i, g i x ≤ 0} ∩ K) :
    x ∈ Manifold.regularBoundary I 1 {x | ∀ i, g i x ≤ 0} ↔
      Nat.card {i // g i x = 0} + Nat.card {j // h j (extChartAt I x x) = 0} = 1 :=
  ⟨fun hb ↦ Manifold.card_add_card_eq_one_of_mem_regularBoundary I hb (fun i _ ↦ hgc i x hx.2)
      (hI x hx) (fun j _ ↦ hhc j x hx) (htr x hx),
    Manifold.mem_regularBoundary_of_linearIndependent I le_rfl hx.1 (fun i _ ↦ hgc i x hx.2)
      (fun i hi ↦ (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hg i x hx hi)) (hI x hx)
      (fun j _ ↦ hhc j x hx) (fun j hj ↦ (hh j x hx hj).eventually (by simp)) (htr x hx)⟩

/-- At a point of a transversal family with at most one active constraint, a vector whose nearby
rays leave the set in the preferred chart increases the active constraint. No smoothness and no
completeness are asked. Transversality cannot be dropped: `y ↦ y²` on `ℝ` cuts `{0}`, which every
ray leaves, while its derivative at `0` is `0`. -/
lemma Manifold.outward_of_linearIndependent {ι : Type*} [Finite ι] {g : ι → M → ℝ}
    {κ : Type*} [Finite κ] {h : κ → E → ℝ} {K : Set M}
    (hgc : ∀ i, ∀ x ∈ K, ContinuousAt (g i) x)
    (hI : ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K,
      ∀ᶠ y in 𝓝 (extChartAt I x x), y ∈ range I ↔ ∀ j, h j y ≤ 0)
    (hhc : ∀ j, ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, ContinuousAt (h j) (extChartAt I x x))
    (htr : ∀ x ∈ {x | ∀ i, g i x ≤ 0} ∩ K, LinearIndependent ℝ
      (Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
        (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x))))
    {x : M} (hx : x ∈ {x | ∀ i, g i x ≤ 0} ∩ K)
    (h1 : Nat.card {i // g i x = 0} + Nat.card {j // h j (extChartAt I x x) = 0} ≤ 1) {u : E}
    (hu : ∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I x x + t • v ∉
      extChartAt I x '' ({x | ∀ i, g i x ≤ 0} ∩ (extChartAt I x).source)) :
    (∀ i, g i x = 0 → @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ) (g i) x u)) ∧
      ∀ j, h j (extChartAt I x x) = 0 → 0 < fderiv ℝ (h j) (extChartAt I x x) u := by
  have hS := Manifold.eventually_mem_range_and_mem_image I hx.1 (fun i _ ↦ hgc i x hx.2)
    (hI x hx) (fun j _ ↦ hhc j x hx)
  have hsub : ∀ k₁ k₂ : {i // g i x = 0} ⊕ {j // h j (extChartAt I x x) = 0}, k₁ = k₂ :=
    (Finite.card_le_one_iff_subsingleton.1 (Nat.card_sum.trans_le h1)).elim
  set ℓ := Sum.elim (fun i : {i // g i x = 0} ↦ (mfderiv I 𝓘(ℝ) (g i) x : E →L[ℝ] ℝ))
    (fun j : {j // h j (extChartAt I x x) = 0} ↦ fderiv ℝ (h j) (extChartAt I x x))
  suffices hk : ∀ k, 0 < ℓ k u from
    ⟨fun i hi ↦ hk (Sum.inl ⟨i, hi⟩), fun j hj ↦ hk (Sum.inr ⟨j, hj⟩)⟩
  refine fun k ↦ lt_of_not_ge fun hku ↦ ?_
  obtain ⟨w₀, hw₀⟩ := DFunLike.ne_iff.1 ((htr x hx).ne_zero k : ℓ k ≠ 0)
  obtain ⟨w, hw⟩ : ∃ w, ℓ k w = 1 :=
    ⟨(ℓ k w₀)⁻¹ • w₀, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]⟩
  obtain ⟨s, hsv, hs⟩ := (((Continuous.tendsto' (by fun_prop) 0 _ (by simp) :
    Tendsto (fun s : ℝ ↦ u - s • w) (𝓝 0) (𝓝 u)).mono_left nhdsWithin_le_nhds).eventually hu |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hvneg : ℓ k (u - s • w) < 0 := by
    rw [map_sub, map_smul, hw, smul_eq_mul, mul_one]
    linarith
  have hray : Tendsto (fun t : ℝ ↦ extChartAt I x x + t • (u - s • w)) (𝓝[>] 0)
      (𝓝 (extChartAt I x x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  rcases k with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · have hjf : ∀ j, h j (extChartAt I x x) = 0 → False := fun j hj ↦
      Sum.inl_ne_inr (hsub (Sum.inl ⟨i₀, hi₀⟩) (Sum.inr ⟨j, hj⟩))
    obtain ⟨t, hSt, hnt, hlt⟩ := ((hray.eventually hS).and (hsv.and
      (((Classical.byContradiction fun hnd ↦ (htr x hx).ne_zero (Sum.inl ⟨i₀, hi₀⟩)
        (mfderiv_zero_of_not_mdifferentiableAt hnd) : MDifferentiableAt I 𝓘(ℝ) (g i₀)
          x).hasMFDerivAt.hasFDerivWithinAt_comp_extChartAt_symm).eventually_add_smul_lt hvneg
        ((hray.eventually hS).mono fun t ht ↦ (ht fun j hj ↦ (hjf j hj).elim).1)))).exists
    refine hnt ((hSt fun j hj ↦ (hjf j hj).elim).2 fun i hi ↦ ?_)
    obtain rfl : i = i₀ := congrArg Subtype.val
      (Sum.inl_injective (hsub (Sum.inl ⟨i, hi⟩) (Sum.inl ⟨i₀, hi₀⟩)))
    exact (hlt.trans_eq (by
      rw [comp_apply, (extChartAt I x).left_inv (mem_extChartAt_source x), hi₀])).le
  · have hif : ∀ i, g i x = 0 → False := fun i hi ↦
      Sum.inl_ne_inr (hsub (Sum.inl ⟨i, hi⟩) (Sum.inr ⟨j₀, hj₀⟩))
    obtain ⟨t, hSt, hnt, hlt⟩ := ((hray.eventually hS).and (hsv.and
      (((Classical.byContradiction fun hnd ↦ (htr x hx).ne_zero (Sum.inr ⟨j₀, hj₀⟩)
        (fderiv_zero_of_not_differentiableAt hnd) : DifferentiableAt ℝ (h j₀)
          (extChartAt I x x)).hasFDerivAt.hasFDerivWithinAt (s := univ)).eventually_add_smul_lt
        hvneg (Eventually.of_forall fun _ ↦ mem_univ _)))).exists
    refine hnt ((hSt fun j hj ↦ ?_).2 fun i hi ↦ (hif i hi).elim)
    obtain rfl : j = j₀ := congrArg Subtype.val
      (Sum.inr_injective (hsub (Sum.inr ⟨j, hj⟩) (Sum.inr ⟨j₀, hj₀⟩)))
    exact (hlt.trans_eq hj).le

section Frontier

open Bundle MeasureTheory Module
open scoped NNReal

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

/-- Near a point where `A` is polyhedral, the frontier of `A` is Haar-null in every chart: a
straightening carries it into finitely many hyperplanes, and its chart reading is antilipschitz
near the point. -/
lemma Manifold.IsLocallyPolyhedralAt.exists_mem_nhds_addHaar_inter_frontier_eq_zero
    [IsManifold I 1 M] {A : Set M} {x : M} (hA : Manifold.IsLocallyPolyhedralAt I 1 A x) :
    ∃ V ∈ 𝓝 x, ∀ x₀ : M, Measure.addHaar ((extChartAt I x₀).target ∩
      (extChartAt I x₀).symm ⁻¹' (V ∩ frontier A)) = 0 := by
  obtain ⟨U, hU, φ, hφ, hi, ⟨e, he⟩, a, b, ℓ, c, h⟩ := hA
  obtain ⟨V, hVo, hxV, hVs, hVc, K, hK⟩ := Manifold.exists_isOpen_antilipschitz_extChartAt I
    𝓘(ℝ, E) (hφ.contMDiffAt hU) (he ▸ e.injective)
  refine ⟨V ∩ interior {p | p ∈ A ↔ φ p ∈ ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}},
    inter_mem (hVo.mem_nhds hxV) (interior_mem_nhds.2 (eventuallyEqSet_iff.1
      (hi.eventuallyEq_preimage_of_map_nhdsWithin_eq hU (hφ.contMDiffAt hU).continuousAt h))),
    fun x₀ ↦ ?_⟩
  refine measure_mono_null (t := ⋃ i, ⋃ j, (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹'
      (V ∩ φ ⁻¹' {q | ℓ i j ≠ 0 ∧ ℓ i j q = c i j}))
    (fun w ⟨hw, ⟨hwV, hwG⟩, hwA⟩ ↦ ?_) (measure_iUnion_null fun i ↦
      measure_iUnion_null fun j ↦ Manifold.addHaar_extChartAt_target_inter_eq_zero I
        (fun p hp ↦ by exact (hVs hp.1).1)
          (Manifold.addHaar_extChartAt_target_inter_inter_preimage_eq_zero
          I 𝓘(ℝ, E) rfl hVs hK ?_) x₀)
  · refine (em (∃ i j, ℓ i j ≠ 0 ∧ ℓ i j (φ ((extChartAt I x₀).symm w)) = c i j)).elim
      (fun ⟨i, j, hij⟩ ↦ mem_iUnion₂.2 ⟨i, j, hw, hwV, hij⟩) fun hn ↦ absurd hwA ?_
    have hq : ∀ᶠ q in 𝓝 (φ ((extChartAt I x₀).symm w)), ∀ i j,
        (ℓ i j q ≤ c i j ↔ ℓ i j (φ ((extChartAt I x₀).symm w)) ≤ c i j) :=
      eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ by
        by_cases h0 : ℓ i j = 0
        · exact Eventually.of_forall fun q ↦ by simp [h0]
        rcases lt_or_gt_of_ne fun h' ↦ hn ⟨i, j, h0, h'⟩ with hlt | hgt
        · exact ((ℓ i j).continuous.continuousAt.eventually (gt_mem_nhds hlt)).mono
            fun q hq ↦ iff_of_true hq.le hlt.le
        · exact ((ℓ i j).continuous.continuousAt.eventually (lt_mem_nhds hgt)).mono
            fun q hq ↦ iff_of_false (not_le.2 hq) (not_le.2 hgt)
    have hev : ∀ᶠ y in 𝓝 ((extChartAt I x₀).symm w),
        (y ∈ A ↔ (extChartAt I x₀).symm w ∈ A) := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hwG,
        (hVc _ hwV).continuousAt.preimage_mem_nhds hq] with y hyG hyq
      refine (hyG : y ∈ A ↔ _).trans (Iff.trans ?_ (Iff.symm (interior_subset
        (s := {p | p ∈ A ↔ φ p ∈ ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}}) hwG)))
      simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
      exact exists_congr fun i ↦ forall_congr' fun j ↦ hyq i j
    by_cases hyA : (extChartAt I x₀).symm w ∈ A
    · exact (mem_interior_iff_notMem_frontier hyA).1
        (mem_interior_iff_mem_nhds.2 (hev.mono fun y hy ↦ hy.2 hyA))
    · rw [← frontier_compl]
      exact (mem_interior_iff_notMem_frontier hyA).1
        (mem_interior_iff_mem_nhds.2 (hev.mono fun y hy hyA' ↦ hyA (hy.1 hyA')))
  · rw [extChartAt_model_space_eq_id, PartialEquiv.refl_source, inter_univ,
      PartialEquiv.refl_coe, image_id]
    by_cases h0 : ℓ i j = 0
    · simp [h0]
    · exact measure_mono_null (fun q hq ↦ hq.2)
        (Measure.addHaar_preimage_linearMap_singleton μH[finrank ℝ E] (L := (ℓ i j : E →ₗ[ℝ] ℝ))
          (fun hL ↦ h0 (ContinuousLinearMap.coe_injective
            (hL.trans ContinuousLinearMap.toLinearMap_zero.symm))) (c i j))

/-- The part in `S` of the frontier of `A` is Haar-null in every chart when `A` is locally
polyhedral at the points of `S` off a set `Z` whose chart readings are Haar-null. -/
lemma Manifold.addHaar_extChartAt_target_inter_frontier_eq_zero [IsManifold I 1 M]
    {A S Z : Set M} (hA : ∀ x ∈ S, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x)
    (hZ : ∀ x₀ : M, Measure.addHaar (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (x₀ : M) :
    Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (S ∩ frontier A)) =
      0 := by
  refine measure_mono_null (t := (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹'
      ((S \ Z) ∩ frontier A) ∪ (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' Z)
    (fun w ⟨hw, hwS, hwA⟩ ↦ (em ((extChartAt I x₀).symm w ∈ Z)).elim
      (fun hZw ↦ Or.inr ⟨hw, hZw⟩) fun hZw ↦ Or.inl ⟨hw, ⟨hwS, hZw⟩, hwA⟩)
    (measure_union_null (Manifold.addHaar_extChartAt_target_inter_eq_zero_of_forall_mem_nhds I
      fun y ⟨⟨⟨hyS, hyZ⟩, _⟩, _⟩ ↦ ?_) ?_)
  · obtain ⟨V, hV, hV0⟩ := (hA y hyS hyZ).exists_mem_nhds_addHaar_inter_frontier_eq_zero I
    exact ⟨V, hV, measure_mono_null (inter_subset_inter_right _
      (preimage_mono (inter_subset_inter_right _ inter_subset_right))) (hV0 x₀)⟩
  · rw [← (extChartAt I x₀).image_source_inter_eq', inter_comm]
    exact hZ x₀

open Classical in
/-- Off `A ∩ K ∩ frontier A`, a section vanishing off `K` restricts alike to `A` and to every `B`
between the interior of `A` and `A`. -/
lemma Manifold.ite_mem_eq_ite_mem_of_interior_subset {Y : M → Type*} [∀ x, Zero (Y x)]
    {ρ : Π x, Y x} {A B K : Set M} (hρK : ∀ x ∉ K, ρ x = 0) (hB : interior A ⊆ B)
    (hBA : B ⊆ A) {x : M} (hx : x ∉ A ∩ K ∩ frontier A) :
    (if x ∈ B then ρ x else 0) = if x ∈ A then ρ x else 0 := by
  by_cases hxK : x ∈ K
  · by_cases hxA : x ∈ A
    · rw [ite_eq_left (hB ((mem_interior_iff_notMem_frontier hxA).2 fun hF ↦ hx ⟨⟨hxA, hxK⟩, hF⟩)),
        ite_eq_left hxA]
    · rw [ite_eq_right fun hxB ↦ hxA (hBA hxB), ite_eq_right hxA]
  · simp [hρK x hxK]

omit [NormedSpace ℝ W] in
open Classical in
/-- Every `B` between the interior of `A` and `A` restricts a density vanishing off `K` to an
integrable density exactly when `A` does, when `A` is polyhedral at the points of `A ∩ K` off a
set `Z` whose chart readings are Haar-null. -/
lemma Manifold.densityIntegrable_ite_mem_iff_of_interior_subset [Module ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {A B K Z : Set M}
    (hρK : ∀ x ∉ K, ρ x = 0) (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x)
    (hZ : ∀ x₀ : M, Measure.addHaar (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hB : interior A ⊆ B) (hBA : B ⊆ A) :
    Manifold.DensityIntegrable I (fun x ↦ if x ∈ B then ρ x else 0) ↔
      Manifold.DensityIntegrable I (fun x ↦ if x ∈ A then ρ x else 0) :=
  Manifold.densityIntegrable_congr I (Manifold.addHaar_extChartAt_target_inter_frontier_eq_zero I
    hA hZ) fun _ hx ↦ Manifold.ite_mem_eq_ite_mem_of_interior_subset hρK hB hBA hx

open Classical in
/-- Every `B` between the interior of `A` and `A` integrates a density
vanishing off `K` the same, when `A` is polyhedral at the points of `A ∩ K` off a set `Z` whose
chart images are Haar-null (Bourbaki 11.3.4, first formula): the frontier of `A` is chart-null
there. -/
lemma Manifold.densityIntegral_ite_mem_eq_of_interior_subset [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {A B K Z : Set M}
    (hρK : ∀ x ∉ K, ρ x = 0) (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x)
    (hZ : ∀ x₀ : M, Measure.addHaar (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hB : interior A ⊆ B) (hBA : B ⊆ A) :
    Manifold.densityIntegral I (fun x ↦ if x ∈ B then ρ x else 0) =
      Manifold.densityIntegral I (fun x ↦ if x ∈ A then ρ x else 0) :=
  Manifold.densityIntegral_congr I
    (Manifold.addHaar_extChartAt_target_inter_frontier_eq_zero I hA hZ)
    fun _ hx ↦ Manifold.ite_mem_eq_ite_mem_of_interior_subset hρK hB hBA hx

open Classical in
/-- The twisted `d` of a `C¹` twisted form `η` vanishing off a closed `K` is integrable over every
`B` between the interior of `A` and `A`, when `A ∩ K` is compact and `A` is polyhedral at the points
of `A ∩ K` off a chart-null set (Bourbaki 11.3.4: the characteristic function of `A` is
essentially integrable for $d\eta$). -/
lemma DifferentialForm.densityIntegrable_ite_twistedExtDeriv [IsManifold I 2 M] {k : ℕ}
    [Fact (finrank ℝ E = k + 1)] {A B K Z : Set M} (hK : IsClosed K)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.addHaar (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    (hB : interior A ⊆ B) (hBA : B ⊆ A) (o : M → Orientation ℝ E (Fin (k + 1))) :
    Manifold.DensityIntegrable I (DifferentialForm.orientedDensity I o fun x ↦
      if x ∈ B then DifferentialForm.twistedExtDeriv I η x (o x) else 0) := by
  have htw : ∀ x ∉ K, ∀ o' : Orientation ℝ E (Fin (k + 1)),
      DifferentialForm.twistedExtDeriv I η x o' = 0 := fun x hx o' ↦
    (DifferentialForm.extDeriv_congr_of_eventuallyEq I
      (σ := fun y ↦ η y (if 0 < (tangentCoordChange I x y y).det then o' else -o'))
      (τ := (0 : ℝ) • fun y ↦ η y (if 0 < (tangentCoordChange I x y y).det then o' else -o'))
      (Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hx) fun y hy ↦ by simp [hηK y hy])).trans
      ((DifferentialForm.extDeriv_smul I 0 _ x).trans (zero_smul ℝ _))
  have hρK : ∀ x ∉ K, DifferentialForm.orientedDensity I o
      (fun y ↦ DifferentialForm.twistedExtDeriv I η y (o y)) x = 0 := fun x hx ↦
    Module.Density.ext fun b ↦ by simp [DifferentialForm.orientedDensity_apply, htw x hx]
  have heq : (DifferentialForm.orientedDensity I o fun x ↦
      if x ∈ B then DifferentialForm.twistedExtDeriv I η x (o x) else 0) = fun x ↦
      if x ∈ B then DifferentialForm.orientedDensity I o
        (fun y ↦ DifferentialForm.twistedExtDeriv I η y (o y)) x else 0 :=
    funext fun x ↦ by
      by_cases hx : x ∈ B <;> ext b <;> simp [DifferentialForm.orientedDensity_apply, hx]
  rw [heq, Manifold.densityIntegrable_ite_mem_iff_of_interior_subset I hρK hA hZ hB hBA,
    ← Manifold.densityIntegrable_ite_mem_iff_of_interior_subset I hρK hA hZ subset_rfl
      interior_subset]
  have hL : ∀ x ∈ A ∩ K, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ (extChartAt I x).source ∧
      IntegrableOn (Manifold.chartDensity I (DifferentialForm.orientedDensity I o fun y ↦
        DifferentialForm.twistedExtDeriv I η y (o y)) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar := fun x hx ↦
    let ⟨_, h⟩ := hη x hx
    DifferentialForm.exists_integrableOn_chartDensity_twistedExtDeriv I hodd h o
  choose! V hVo hxV hVs hVi using hL
  obtain ⟨t, htA, hcov⟩ := hc.elim_nhds_subcover V fun x hx ↦ (hVo x hx).mem_nhds (hxV x hx)
  obtain ⟨P, hP, -, hPV⟩ := Manifold.exists_isChartPartition_of_subset I (t := (t : Set M))
    t.countable_toSet (fun x hx ↦ hVo x (htA x hx)) (fun x hx ↦ hVs x (htA x hx)) subset_rfl
    fun x _ ↦ (isOpen_biUnion fun y hy ↦ hVo y (htA y hy)).measurableSet_extChartAt_target_inter
      I x
  refine ⟨((t : Set M), P), hP.mono I (N := ∅) (fun x hx ↦ Or.inl (hcov ⟨interior_subset
      (by_contra fun h ↦ hx (ite_eq_right h)),
      by_contra fun h ↦ hx (by simp [hρK x h])⟩)) (fun _ ↦ by simp), fun x hx ↦
      IntegrableOn.mono_set
      (((hVi x (htA x hx)).indicator
        ((isOpen_interior (s := A)).measurableSet_extChartAt_target_inter I x)).congr_fun
          (fun w hw ↦ ?_)
        ((hVo x (htA x hx)).measurableSet_extChartAt_target_inter I x))
      (inter_subset_inter_right _ (preimage_mono (hPV x hx))), Summable.of_finite⟩
  by_cases h : (extChartAt I x).symm w ∈ interior A
  · rw [indicator_of_mem (s := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' interior A)
      ⟨hw.1, h⟩]
    simp only [Manifold.chartDensity, ite_eq_left h]
  · rw [indicator_of_notMem (s := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' interior A)
      fun h' ↦ h h'.2]
    simp only [Manifold.chartDensity, ite_eq_right h, Module.Density.zero_apply]

open Classical in
/-- A top form `τ` vanishing off `K` and continuous at the points of the compact `A ∩ K` is
integrable over every `B` between the interior of `A` and `A`, against an orientation `o` on an
open `U ⊇ A ∩ K`, when `A` is polyhedral at the points of `A ∩ K` off a set `Z` whose chart
readings are Haar-null. -/
lemma DifferentialForm.densityIntegrable_ite_of_contMDiffAt [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {A B K Z : Set M}
    {τ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Trivial M W x} (hτK : ∀ x ∉ K, τ x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.addHaar (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hτ : ∀ x ∈ A ∩ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] W)) 0
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] W) y (τ y)) x)
    {U : TopologicalSpace.Opens M} (hUD : A ∩ K ⊆ U)
    (u : VectorBundleOrientation E (TangentSpace I : U → Type _) (Fin n))
    (hB : interior A ⊆ B) (hBA : B ⊆ A) :
    Manifold.DensityIntegrable I (Manifold.zeroExtendDensity I U
      (DifferentialForm.orientedDensity I (fun x : U ↦ u x) fun x ↦
        if (x : M) ∈ B then τ x else 0)) := by
  obtain ⟨o, ho⟩ := u.exists_extension I
  refine (congrArg (Manifold.DensityIntegrable I)
    (DifferentialForm.zeroExtendDensity_orientedDensity_of_eq_zero (I := I) (U := U)
      (fun x ↦ u x) o ho (fun x ↦ if x ∈ B then τ x else 0) (by
        intro x hx
        split
        · exact hτK x fun h ↦ hx (hUD ⟨hBA (by assumption), h⟩)
        · rfl))).mpr ?_
  have hρK : ∀ x ∉ K, DifferentialForm.orientedDensity I o τ x = 0 := fun x hx ↦
    Module.Density.ext fun b ↦ by simp [DifferentialForm.orientedDensity_apply, hτK x hx]
  have heq : (DifferentialForm.orientedDensity I o fun x ↦ if x ∈ B then τ x else 0) =
      fun x ↦ if x ∈ B then DifferentialForm.orientedDensity I o τ x else 0 :=
    funext fun x ↦ by
      by_cases hx : x ∈ B <;> ext b <;> simp [DifferentialForm.orientedDensity_apply, hx]
  rw [heq, Manifold.densityIntegrable_ite_mem_iff_of_interior_subset I hρK hA hZ hB hBA,
    ← Manifold.densityIntegrable_ite_mem_iff_of_interior_subset I hρK hA hZ subset_rfl
      interior_subset]
  have hL : ∀ x ∈ A ∩ K, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ (extChartAt I x).source ∧
      IntegrableOn (Manifold.chartDensity I (DifferentialForm.orientedDensity I o τ) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := fun x hx ↦
    DifferentialForm.exists_integrableOn_chartDensity_of_contMDiffAt I (hτ x hx)
      (u.eventually_eq_of_mem I ho (hUD hx))
  choose! V hVo hxV hVs hVi using hL
  obtain ⟨t, htA, hcov⟩ := hc.elim_nhds_subcover V fun x hx ↦ (hVo x hx).mem_nhds (hxV x hx)
  obtain ⟨P, hP, -, hPV⟩ := Manifold.exists_isChartPartition_of_subset I (t := (t : Set M))
    t.countable_toSet (fun x hx ↦ hVo x (htA x hx)) (fun x hx ↦ hVs x (htA x hx)) subset_rfl
    fun x _ ↦ (isOpen_biUnion fun y hy ↦ hVo y (htA y hy)).measurableSet_extChartAt_target_inter
      I x
  refine ⟨((t : Set M), P), hP.mono I (N := ∅) (fun x hx ↦ Or.inl (hcov ⟨interior_subset
      (by_contra fun h ↦ hx (ite_eq_right h)),
      by_contra fun h ↦ hx (by simp [hρK x h])⟩)) (fun _ ↦ by simp), fun x hx ↦
      IntegrableOn.mono_set
      (((hVi x (htA x hx)).indicator
        ((isOpen_interior (s := A)).measurableSet_extChartAt_target_inter I x)).congr_fun
          (fun w hw ↦ ?_)
        ((hVo x (htA x hx)).measurableSet_extChartAt_target_inter I x))
      (inter_subset_inter_right _ (preimage_mono (hPV x hx))), Summable.of_finite⟩
  by_cases h : (extChartAt I x).symm w ∈ interior A
  · rw [indicator_of_mem (s := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' interior A)
      ⟨hw.1, h⟩]
    simp only [Manifold.chartDensity, ite_eq_left h]
  · rw [indicator_of_notMem (s := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' interior A)
      fun h' ↦ h h'.2]
    simp only [Manifold.chartDensity, ite_eq_right h, Module.Density.zero_apply]

end Frontier

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point near which `P ⊆ E` agrees with a closed half-space `{ℓ ≤ c}`, `ℓ ≠ 0`, `ℓ x = c`, is a
regular boundary point of `P` at every class: the identity straightens `P`. -/
lemma Manifold.mem_regularBoundary_of_eventuallyEq_setOf_le {n : WithTop ℕ∞} {P : Set E}
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} {x : E} (hℓ : ℓ ≠ 0) (hx : ℓ x = c)
    (h : P =ᶠ[𝓝 x] {y | ℓ y ≤ c}) : x ∈ Manifold.regularBoundary 𝓘(ℝ, E) n P :=
  ⟨univ, univ_mem, id, contMDiffOn_id, injOn_id _, by
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩, ℓ, hℓ, by
    rw [map_id, id, hx]
    exact nhdsWithin_eq_iff_eventuallyEqSet.2 h⟩

/-- A regular boundary point of a set in the model space is not interior to it: an outward vector
leaves the set. On a manifold with boundary this fails: a boundary point of `M` is a regular
boundary point of `Set.univ`. -/
lemma Manifold.notMem_interior_of_mem_regularBoundary {A : Set E} {x : E}
    (hx : x ∈ Manifold.regularBoundary 𝓘(ℝ, E) 1 A) : x ∉ interior A := by
  obtain ⟨l, hl0, hout⟩ := Manifold.exists_outward_of_mem_regularBoundary 𝓘(ℝ, E) hx
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hl0
  have hu' : 0 < l ((l u)⁻¹ • u) := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (by simpa using hu)]
    exact one_pos
  intro hint
  have hline : Tendsto (fun t : ℝ ↦ x + t • (l u)⁻¹ • u) (𝓝[>] 0) (𝓝 x) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ x + t • (l u)⁻¹ • u).tendsto' 0 x
      (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := (((hout _ hu').self_of_nhds).and
    (hline.eventually (mem_interior_iff_mem_nhds.1 hint))).exists
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, PartialEquiv.refl_source,
    inter_univ, image_id'] at h1
  exact h1 h2

/-- If `P` agrees near `z` with `{l ≤ l z}`, `l ≠ 0`, every `u` whose nearby rays leave `P` has
`l u > 0`. -/
lemma Manifold.pos_of_outward_of_eventuallyEq_setOf_le {P : Set E} {l : E →L[ℝ] ℝ} {z u : E}
    (hl : l ≠ 0) (hP : P =ᶠ[𝓝 z] {y | l y ≤ l z})
    (hu : ∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • v ∉ P) : 0 < l u := by
  by_contra h
  obtain ⟨w, hw⟩ : ∃ w, 0 < l w := by
    obtain ⟨w, hw⟩ : ∃ w, l w ≠ 0 := DFunLike.ne_iff.1 hl
    rcases hw.lt_or_gt with h' | h'
    · exact ⟨-w, by rw [map_neg]; linarith⟩
    · exact ⟨w, h'⟩
  have hδ : Tendsto (fun δ : ℝ ↦ u - δ • w) (𝓝[>] 0) (𝓝 u) := by
    simpa using ((by fun_prop : Continuous fun δ : ℝ ↦ u - δ • w).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨δ, hδu, hδpos⟩ := ((hδ.eventually hu).and self_mem_nhdsWithin).exists
  have hlv : l (u - δ • w) < 0 := by
    rw [map_sub, map_smul, smul_eq_mul]
    nlinarith [(hδpos : (0 : ℝ) < δ)]
  have hline : Tendsto (fun t : ℝ ↦ z + t • (u - δ • w)) (𝓝[>] 0) (𝓝 z) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ z + t • (u - δ • w)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ht, htP, htpos⟩ :=
    (hδu.and ((hline.eventually hP).and self_mem_nhdsWithin)).exists
  refine ht (htP.2 (?_ : l (z + t • (u - δ • w)) ≤ l z))
  rw [map_add, map_smul, smul_eq_mul]
  nlinarith [(htpos : (0 : ℝ) < t)]

end ModelSpace
