/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.FiniteDimension
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.KillingField
import PhyslibAlpha.Mathematics.ForMathlib.ContinuousLinearMap
import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Coordinates
import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackCurvature
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Gradient
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivita

/-!
# Local potentials for vector fields

## i. Overview

A vector field with self-adjoint covariant derivative for a torsion-free metric
connection is locally a gradient at each interior point. Differentiability of the
field suffices. In the derivative of its metric dual, the connection terms cancel
because coordinate fields commute. The remaining symmetric derivative admits a
primitive by the Poincaré lemma on the model space.

## ii. Key results

* `exists_local_gradient_of_symmetric` supplies a C¹ potential on a neighbourhood.

## iii. Table of contents

- A. Differentiating the metric dual
- B. Local exactness

## iv. References

The integration step uses `IsOpen.exists_locally_hasFDerivAt_of_symmetric`.
-/

public section

open Bundle Module Filter FiberBundle CovariantDerivative PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsManifold I 2 M]
  {X : Π x : M, TangentSpace I x} {p : M}

/-!
## A. Differentiating the metric dual
-/

private noncomputable def flatInChart (X : Π x : M, TangentSpace I x) (p : M) (z : E) :
    E →L[ℝ] ℝ :=
  let y := (extChartAt I p).symm z
  (pseudoInnerSL (𝕜 := ℝ) (X y)).comp ((trivializationAt E (TangentSpace I) p).symmL ℝ y)

omit [FiniteDimensional ℝ E] in
private lemma flatInChart_apply (X : Π x : M, TangentSpace I x) {y : M}
    (hy : y ∈ (chartAt H p).source) (v : E) :
    flatInChart X p (extChartAt I p y) v =
      pseudoInner ℝ (X y) ((trivializationAt E (TangentSpace I) p).symmL ℝ y v) := by
  have he : y ∈ (extChartAt I p).source := by simpa using hy
  exact congrArg (fun z ↦ pseudoInner ℝ (X z)
    ((trivializationAt E (TangentSpace I) p).symmL ℝ z v)) ((extChartAt I p).left_inv he)

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

private lemma symmetric_flatInChart (hc : cov.IsPseudoLeviCivitaConnection) {z : E}
    (hz : z ∈ interior (extChartAt I p).target)
    (hd : MDiffAt (T% X) ((extChartAt I p).symm z))
    (hs : ∀ u v, pseudoInner ℝ (cov X ((extChartAt I p).symm z) u) v =
      pseudoInner ℝ (cov X ((extChartAt I p).symm z) v) u) :
    DifferentiableAt ℝ (flatInChart X p) z ∧ ∀ u v,
      fderiv ℝ (flatInChart X p) z u v = fderiv ℝ (flatInChart X p) z v u := by
  let e := trivializationAt E (TangentSpace I) p
  let x := (extChartAt I p).symm z
  let V : E → Π y : M, TangentSpace I y := fun v y ↦ e.symmL ℝ y v
  have hx : x ∈ (chartAt H p).source := by
    simpa [x] using (extChartAt I p).map_target (interior_subset hz)
  have he : x ∈ e.baseSet := hx
  have hv (v : E) : MDiffAt (T% (V v)) x :=
    ((e.contMDiffOn_symmL_const (I := I) (n := 1) v).contMDiffAt
      (e.open_baseSet.mem_nhds he)).mdifferentiableAt one_ne_zero
  have hd' : MDiffAt (extChartAt I p).symm z :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := 1) p).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hz)).mdifferentiableAt one_ne_zero
  have hω : DifferentiableAt ℝ (flatInChart X p) z :=
    differentiableAt_clm_apply_iff.mpr fun v ↦
      mdifferentiableAt_iff_differentiableAt.mp ((hd.pseudoInner_bundle (hv v)).comp z hd')
  have hf (u v : E) : fderiv ℝ (flatInChart X p) z u v =
      pseudoInner ℝ (cov X x (V u x)) (V v x) + pseudoInner ℝ (X x) (cov (V v) x (V u x)) := by
    have h := hc.isPseudoMetricCompatible.mvfderiv_inner_eq (V u) hd (hv v)
    have hzx : extChartAt I p x = z := (extChartAt I p).right_inv (interior_subset hz)
    have hg : DifferentiableAt ℝ (fun w ↦ flatInChart X p w v) (extChartAt I p x) := by
      rw [hzx]
      exact hω.clm_apply (differentiableAt_const v)
    have hw : (fun y ↦ pseudoInner ℝ (X y) (V v y)) =ᶠ[𝓝 x]
        (fun w ↦ flatInChart X p w v) ∘ extChartAt I p := by
      filter_upwards [(chartAt H p).open_source.mem_nhds hx] with y hy
      exact (flatInChart_apply X hy v).symm
    rw [hw.mvfderiv_eq, mvfderiv_comp_extChartAt hx hg, e.continuousLinearMapAt_symmL he, hzx,
      fderiv_clm_apply hω (differentiableAt_const v)] at h
    simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero,
      zero_add, ContinuousLinearMap.flip_apply] using h
  refine ⟨hω, fun u v ↦ ?_⟩
  have h := (cov.torsion_eq_zero_iff.mp hc.torsion) (hv u) (hv v)
  have hb : VectorField.mlieBracket I (V u) (V v) x = 0 :=
    VectorField.mlieBracket_symmL_const hx u v
  rw [hb, sub_eq_zero] at h
  rw [hf, hf, hs, h]

/-!
## B. Local exactness
-/

/-- The Poincaré lemma for the metric dual of a vector field. At an interior point a
symmetric covariant derivative on a neighbourhood gives a local gradient. The
potential is C² when the field is C¹ at the point. -/
lemma exists_local_gradient_of_symmetric (hc : cov.IsPseudoLeviCivitaConnection)
    (hp : I.IsInteriorPoint p) (hX : ∀ᶠ x in 𝓝 p, MDiffAt (T% X) x ∧
      ∀ u v, pseudoInner ℝ (cov X x u) v = pseudoInner ℝ (cov X x v) u) :
    ∃ f : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 f p ∧
      (ContMDiffAt I I.tangent 1 (T% X) p → ContMDiffAt I 𝓘(ℝ) 2 f p) ∧
      ∀ᶠ x in 𝓝 p, gradient I f x = X x := by
  let e := extChartAt I p
  have ht : e.target ∈ 𝓝 (e p) := by
    have h := extChartAt_target_mem_nhdsWithin (I := I) p
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hp)] at h
  have hi : ContinuousAt e.symm (e p) :=
    (continuousOn_extChartAt_symm p _ (mem_extChartAt_target p)).continuousAt ht
  have h := hi.tendsto
  rw [show e.symm (e p) = p from e.left_inv (mem_extChartAt_source p)] at h
  have hh := (isOpen_interior.eventually_mem (mem_interior_iff_mem_nhds.mpr ht)).and
    (h.eventually hX)
  obtain ⟨s, hs, hso, hp'⟩ := mem_nhds_iff.mp hh
  have hw (z : E) (hz : z ∈ s) :=
    symmetric_flatInChart hc (hs hz).1 (hs hz).2.1 (hs hz).2.2
  obtain ⟨g, hg⟩ := hso.exists_locally_hasFDerivAt_of_symmetric
    (fun z hz ↦ (hw z hz).1.differentiableWithinAt) (fun z hz ↦ (hw z hz).2) (e p) hp'
  have hg' : ContDiffAt ℝ 1 g (e p) := by
    refine contDiffAt_one_iff.mpr ⟨flatInChart X p, _, inter_mem (hso.mem_nhds hp') hg,
      fun z hz ↦ (hw z hz.1).1.continuousAt.continuousWithinAt, fun _ hz ↦ hz.2⟩
  refine ⟨g ∘ e, hg'.contMDiffAt.comp p contMDiffAt_extChartAt, ?_, ?_⟩
  · intro hd
    have hc' : ContDiffAt ℝ 1 (flatInChart X p) (e p) := by
      refine ((finBasis ℝ E).contDiffAt_clm_iff).mpr fun i ↦ ?_
      let t := trivializationAt E (TangentSpace I) p
      have hv := (t.contMDiffOn_symmL_const (I := I) (n := 1) (finBasis ℝ E i)).contMDiffAt
        (t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) p))
      have hw : CMDiffAt 1 (fun y ↦ pseudoInner ℝ (X y) (t.symmL ℝ y (finBasis ℝ E i)))
          (e.symm (e p)) := by
        rw [e.left_inv (mem_extChartAt_source p)]
        exact hd.pseudoInner_bundle hv
      have hd' := (contMDiffOn_extChartAt_symm (I := I) (n := 1) p).contMDiffAt ht
      exact contMDiffAt_iff_contDiffAt.mp (hw.comp (e p) hd')
    have hg₂ : ContDiffAt ℝ 2 g (e p) :=
      (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ⟨_, ⟨_, hg, fun _ hx ↦ hx⟩, hc'⟩
    exact hg₂.contMDiffAt.comp p contMDiffAt_extChartAt
  have he : ContinuousAt e p := continuousAt_extChartAt p
  filter_upwards [he.eventually hg, chart_source_mem_nhds H p] with x hx hx'
  refine gradient_eq_iff.mpr fun u ↦ ?_
  rw [mvfderiv_comp_extChartAt hx' hx.differentiableAt, hx.fderiv, flatInChart_apply X hx',
    Trivialization.symmL_continuousLinearMapAt _ hx']

end PseudoRiemannian
