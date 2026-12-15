/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The vertical transition law of a vector bundle

Let `E` be a `C¹` vector bundle with model fibre `F` over a base modelled on `IB`.

## i. Overview

Its total space
is a manifold modelled on `IB.prod 𝓘(𝕜, F)`, so a tangent vector at `p : TotalSpace F E` is a pair
`(b, f) : EB × F` read in the chart at `p`; it is *vertical* when its base component vanishes. The
tangent coordinate changes of the total space carry a vertical vector `(0, w)` to `(0, w')`, where
`w'` is the image of `w` under the coordinate change of `E`: there is no cross term on vertical
vectors.

**Implementation notes**

The proof differentiates the affine vertical slice through the chart point along the chart
transition. Written in charts that slice is exactly affine, with linear part the coordinate change
`Bundle.Trivialization.coordChangeL` of the bundle, because the base coordinate is constant along
it; so the derivative is computed with no analysis, and uniqueness of the derivative concludes.

## ii. Key results

* `extChartAt_totalSpace_apply`: the extended chart of the total space reads a point as the chart
  value of its base point and its fibre coordinate; `extChartAt_totalSpace_apply_snd` gives the
  fibre coordinate at every point.
* `tangentCoordChange_totalSpace_inr`: the vertical transition law.

## iii. Table of contents

- A. The vertical transition law of a vector bundle

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.Tangent`
-/

/-!
## A. The vertical transition law of a vector bundle
-/

public noncomputable section

open Bundle Set

open scoped Manifold

variable {𝕜 : Type*} {B : Type*} {F : Type*} {E : B → Type*}

section

variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB]

omit [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] [IsManifold IB 1 B]
  [ContMDiffVectorBundle 1 F E IB] in
/-- The extended chart of the total space reads a point as the chart value of its base point
together with its fibre coordinate in the trivialization. -/
lemma extChartAt_totalSpace_apply {p x : TotalSpace F E}
    (hx : x.proj ∈ (trivializationAt F E p.proj).baseSet) :
    extChartAt (IB.prod 𝓘(𝕜, F)) p x =
      (extChartAt IB p.proj x.proj, (trivializationAt F E p.proj x).2) := by
  rw [FiberBundle.extChartAt]
  simp only [PartialEquiv.coe_trans, PartialEquiv.prod_coe, PartialEquiv.refl_coe,
    Function.comp_apply, id_eq]
  rw [show ((trivializationAt F E p.proj).toPartialEquiv x).1 = x.proj from
    Trivialization.coe_fst' _ hx]
  rfl

omit [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] [IsManifold IB 1 B]
  [ContMDiffVectorBundle 1 F E IB] in
/-- The fibre coordinate of the extended chart of the total space at `p` is that of the
trivialization at `p.proj`, at every point: unlike the base coordinate, it asks no base set. -/
lemma extChartAt_totalSpace_apply_snd (p x : TotalSpace F E) :
    (extChartAt (IB.prod 𝓘(𝕜, F)) p x).2 = (trivializationAt F E p.proj x).2 := by
  rw [FiberBundle.extChartAt]
  rfl

/-- The vertical transition law: the tangent coordinate change of the total space between the
charts at `q` and `p` reads a vertical vector `(0, w)` as `(0, w')`, where `w'` is the image of `w`
under the coordinate change of the bundle itself. The proof differentiates the affine vertical
slice through the chart point, along which the chart transition is affine with linear part
`Bundle.Trivialization.coordChangeL`. -/
lemma tangentCoordChange_totalSpace_inr {p q : TotalSpace F E}
    (hq : q ∈ (chartAt (ModelProd HB F) p).source) (w : F) :
    tangentCoordChange (IB.prod 𝓘(𝕜, F)) q p q ((0 : EB), w) =
      ((0 : EB),
        Trivialization.coordChangeL 𝕜 (trivializationAt F E q.proj)
          (trivializationAt F E p.proj) q.proj w) := by
  set Mk := IB.prod 𝓘(𝕜, F) with hMk
  set eq' := trivializationAt F E q.proj with heq'
  set ep := trivializationAt F E p.proj with hep
  set L := Trivialization.coordChangeL 𝕜 eq' ep q.proj with hL
  -- base-set memberships
  have hqq : q.proj ∈ eq'.baseSet := mem_baseSet_trivializationAt F E q.proj
  have hqp : q.proj ∈ ep.baseSet := by
    rw [FiberBundle.chartedSpace_chartAt] at hq
    exact ep.mem_source.mp hq.1
  -- the tangent coordinate change is the derivative of the chart transition
  have hzsrc : q ∈ (extChartAt Mk q).source := mem_extChartAt_source q
  have hzsrc2 : q ∈ (extChartAt Mk p).source := by rw [extChartAt_source]; exact hq
  have hτ := hasFDerivWithinAt_tangentCoordChange (I := Mk) (x := q) (y := p) (z := q)
    ⟨hzsrc, hzsrc2⟩
  set ζ₀ := extChartAt Mk q q with hζ₀
  have hζ₀eq : ζ₀ = (extChartAt IB q.proj q.proj, (eq' q).2) :=
    extChartAt_totalSpace_apply hqq
  -- the affine vertical slice through the centre
  set γ := fun u : F => ζ₀ + ((0 : EB), u) with hγdef
  have hγ0 : γ 0 = ζ₀ := by simp [hγdef]
  have hγ : HasFDerivAt γ (ContinuousLinearMap.inr 𝕜 EB F) 0 :=
    (ContinuousLinearMap.inr 𝕜 EB F).hasFDerivAt.const_add ζ₀
  have hζ₀tgt : ζ₀ ∈ (extChartAt Mk q).target := (extChartAt Mk q).map_source hzsrc
  have hrange : (Set.range Mk : Set (EB × F)) = Set.range IB ×ˢ Set.univ := by
    rw [hMk, ModelWithCorners.range_prod]; simp
  have hζ₀fst : ζ₀.1 ∈ (extChartAt IB q.proj).target := by
    have h := (extChartAt Mk q).map_source hzsrc
    rw [FiberBundle.extChartAt_target] at h
    exact (Set.mem_prod.1 h).1.1
  have hmaps : Set.MapsTo γ Set.univ (Set.range Mk) := by
    intro u _
    rw [hrange]
    refine Set.mem_prod.2 ⟨?_, Set.mem_univ _⟩
    show ζ₀.1 + 0 ∈ Set.range IB
    rw [add_zero]
    exact extChartAt_target_subset_range q.proj hζ₀fst
  have hτ' : HasFDerivWithinAt (↑(extChartAt Mk p) ∘ ↑(extChartAt Mk q).symm)
      (tangentCoordChange Mk q p q) (Set.range Mk) (γ 0) := by
    rw [hγ0]; exact hτ
  have hτγ := hτ'.comp (0 : F) hγ.hasFDerivWithinAt hmaps
  -- the whole slice stays in the chart target (its fibre factor is `univ`)
  have htgt' : ∀ u : F, γ u ∈ (extChartAt Mk q).target := by
    intro u
    have h1 : (γ u).1 = ζ₀.1 := by show ζ₀.1 + 0 = ζ₀.1; rw [add_zero]
    rw [FiberBundle.extChartAt_target] at hζ₀tgt ⊢
    refine Set.mem_prod.2 ⟨?_, Set.mem_univ _⟩
    rw [h1]
    exact (Set.mem_prod.1 hζ₀tgt).1
  -- the written slice is exactly affine, with linear part the bundle's coordinate change
  have key : ∀ u : F, (↑(extChartAt Mk p) ∘ ↑(extChartAt Mk q).symm) (γ u) =
      ((extChartAt IB p.proj q.proj, L ζ₀.2) + (((0 : EB), L u) : EB × F)) := by
    intro u
    rw [Function.comp_apply]
    -- the slice has constant base coordinate, so its preimage sits over `q.proj`
    have hproj : ((extChartAt Mk q).symm (γ u)).proj = q.proj := by
      have h1 : (γ u).1 = ζ₀.1 := by show ζ₀.1 + 0 = ζ₀.1; rw [add_zero]
      rw [FiberBundle.extChartAt] at *
      have hζ₀1 : ζ₀.1 = extChartAt IB q.proj q.proj := congrArg Prod.fst hζ₀eq
      simp only [PartialEquiv.trans_symm_eq_symm_trans_symm, PartialEquiv.coe_trans,
        PartialEquiv.prod_symm, PartialEquiv.prod_coe, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, Function.comp_apply, id_eq]
      rw [h1, hζ₀1, PartialEquiv.left_inv _ (mem_extChartAt_source q.proj)]
      exact eq'.proj_symm_apply' hqq
    rcases hy'' : (extChartAt Mk q).symm (γ u) with ⟨y1, y2⟩
    rw [hy''] at hproj
    subst hproj
    -- fibre readout in the `q.proj` frame recovers the slice parameter
    have hA : extChartAt Mk q ⟨q.proj, y2⟩ = γ u := by
      rw [← hy'']; exact (extChartAt Mk q).right_inv (htgt' u)
    rw [extChartAt_totalSpace_apply (p := q) (x := (⟨q.proj, y2⟩ : TotalSpace F E)) hqq] at hA
    have hfib : (eq' (⟨q.proj, y2⟩ : TotalSpace F E)).2 = ζ₀.2 + u := congrArg Prod.snd hA
    -- read the same point in the `p.proj` frame: that is the coordinate change
    rw [extChartAt_totalSpace_apply (p := p) (x := (⟨q.proj, y2⟩ : TotalSpace F E)) hqp]
    refine Prod.ext (add_zero _).symm ?_
    show (ep (⟨q.proj, y2⟩ : TotalSpace F E)).2 = L ζ₀.2 + L u
    rw [← map_add, ← hfib, hL,
      Trivialization.coordChangeL_apply eq' ep ⟨hqq, hqp⟩,
      Trivialization.symm_apply_apply_mk eq' hqq y2]
  -- the derivative of the affine slice, computed directly
  have hdirect : HasFDerivAt ((↑(extChartAt Mk p) ∘ ↑(extChartAt Mk q).symm) ∘ γ)
      ((ContinuousLinearMap.inr 𝕜 EB F).comp (L : F →L[𝕜] F)) 0 := by
    have hfun : ((↑(extChartAt Mk p) ∘ ↑(extChartAt Mk q).symm) ∘ γ) =
        fun u => ((extChartAt IB p.proj q.proj, L ζ₀.2) + (((0 : EB), L u) : EB × F)) :=
      funext key
    rw [hfun]
    exact (((ContinuousLinearMap.inr 𝕜 EB F).comp
      (L : F →L[𝕜] F)).hasFDerivAt.const_add _)
  have hEQ : (tangentCoordChange Mk q p q).comp (ContinuousLinearMap.inr 𝕜 EB F) =
      (ContinuousLinearMap.inr 𝕜 EB F).comp (L : F →L[𝕜] F) :=
    uniqueDiffWithinAt_univ.eq hτγ hdirect.hasFDerivWithinAt
  exact DFunLike.congr_fun hEQ w

end
