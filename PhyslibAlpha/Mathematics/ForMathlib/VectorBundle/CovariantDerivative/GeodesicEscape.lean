/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Escape
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Convex

/-!
# Finite affine endpoints of geodesics

At a finite endpoint the tangent lift leaves every compact subset of the tangent bundle.

## i. Overview

The base curve cannot converge to an interior point. In a convex neighbourhood of such a
limit the inverse exponential turns a final segment of the geodesic into a straight line,
so the geodesic would reach the endpoint.

## ii. Key results

* `velocity_maximalGeodesic`
* `exists_geodesicDomain_endpoint_of_notMem`
* `mem_geodesicDomain_of_tendsto_nhdsLT`

## iii. Table of contents

- A. Finite affine endpoints of geodesics

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Escape`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Convex`
-/

/-!
## A. Finite affine endpoints of geodesics
-/

public section

open Bundle Set Filter Manifold
open scoped Manifold Topology ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [BoundarylessManifold I M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 1]

/-- At every time of existence the velocity of the maximal geodesic is the spray orbit. -/
lemma velocity_maximalGeodesic {v : TangentBundle I M} {t : ℝ} (ht : t ∈ cov.geodesicDomain v) :
    velocity I (cov.maximalGeodesic v) t = maximalIntegralCurve cov.geodesicSpray v t := by
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  have ho := cov.isOpen_geodesicDomain v
  rw [← velocityWithin_of_mem_nhds (ho.mem_nhds ht)]
  have h := isMIntegralCurveOn_maximalIntegralCurve cov.contMDiff_geodesicSpray_one v
  exact h.velocityWithin_proj_eq ht (ho.uniqueDiffOn _ ht)

/-- A missing positive affine time bounds the exact forward lifetime of a geodesic.
The tangent lift escapes every compact set as the upper endpoint is approached. -/
lemma exists_geodesicDomain_endpoint_of_notMem {v : TangentBundle I M} {T : ℝ}
    (hT : 0 < T) (ht : T ∉ cov.geodesicDomain v) :
    ∃ b ∈ Ioc (0 : ℝ) T, cov.geodesicDomain v ∩ Ici 0 = Ico 0 b ∧
      Tendsto (velocity I (cov.maximalGeodesic v)) (𝓝[<] b) (cocompact (TangentBundle I M)) := by
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  obtain ⟨b, hb, he, hlim⟩ := exists_maximalIntegralCurve_endpoint_of_notMem
    cov.contMDiff_geodesicSpray_one (isTangentToBoundary_of_boundaryless _) (x := v) hT ht
  refine ⟨b, hb, he, hlim.congr' ?_⟩
  filter_upwards [Ico_mem_nhdsLT hb.1] with t ht
  rw [← he] at ht
  exact (cov.velocity_maximalGeodesic ht.1).symm

omit [BoundarylessManifold I M] in
/-- A geodesic with an interior limit at a finite future time reaches that time. In a convex
neighbourhood of the limit the inverse exponential based at a fixed point of the tail
turns the whole remaining arc into a straight line. -/
lemma mem_geodesicDomain_of_tendsto_nhdsLT {v : TangentBundle I M} {b : ℝ} {p : M}
    (hint : I.IsInteriorPoint p) (hd : cov.geodesicDomain v ∈ 𝓝[<] b)
    (hp : Tendsto (cov.maximalGeodesic v) (𝓝[<] b) (𝓝 p)) :
    b ∈ cov.geodesicDomain v := by
  have : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  obtain ⟨U, -, hpU, hU⟩ := cov.exists_isConvexOpen_subset (p := p)
    hint univ_mem
  obtain ⟨c, hcb, hc⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (inter_mem hd (hp (hU.isOpen.mem_nhds hpU)))
  obtain ⟨a, hca, hab⟩ := exists_between hcb
  let w := maximalIntegralCurve cov.geodesicSpray v a
  have ha := hc ⟨hca, hab⟩
  have hw : w.proj ∈ U := ha.2
  obtain ⟨hD, hγ⟩ := maximalIntegralCurveDomain_maximalIntegralCurve
    cov.contMDiff_geodesicSpray_one (x := v) (s := a) ha.1
  have hexp (t : ℝ) (ht : t ∈ Ico a b) :
      (t - a) • w.2 ∈ cov.expDomainAt w.proj ∧
        cov.expAt w.proj ((t - a) • w.2) = cov.maximalGeodesic v t := by
    have hm : t - a ∈ maximalIntegralCurveDomain cov.geodesicSpray w := by
      rw [hD, mem_ofPred, sub_add_cancel]
      exact (hc ⟨hca.trans_le ht.1, ht.2⟩).1
    obtain ⟨he, heq⟩ := cov.maximalGeodesic_eq_expAt (v := w) hm
    have hf := hγ (t - a) hm
    rw [sub_add_cancel] at hf
    exact ⟨he, heq.symm.trans (congrArg TotalSpace.proj hf)⟩
  have hN := hU.isNormalDomain_normalDomain hw
  have hlog := hN.continuousOn_logAt
  rw [hU.image_normalDomain hw] at hlog
  have he : cov.logAt w.proj (cov.normalDomain w.proj U) p = (b - a) • w.2 := by
    have hlim : Tendsto (fun t ↦ (t - a) • w.2) (𝓝[<] b) (𝓝 ((b - a) • w.2)) :=
      (continuousWithinAt_id.sub continuousWithinAt_const).smul continuousWithinAt_const
    refine tendsto_nhds_unique ((hlog.continuousAt (hU.isOpen.mem_nhds hpU)).tendsto.comp hp)
      (hlim.congr' ?_)
    filter_upwards [Ico_mem_nhdsLT hab] with t ht
    rw [Function.comp_apply, ← (hexp t ht).2]
    symm
    apply hN.logAt_expAt
    refine ⟨(hexp t ht).1, fun r hr ↦ ?_⟩
    have hu : r * (t - a) + a ∈ Ico a b := by
      constructor <;> nlinarith [hr.1, hr.2, ht.1, ht.2]
    rw [smul_smul, ← add_sub_cancel_right (r * (t - a)) a, (hexp _ hu).2]
    exact (hc ⟨hca.trans_le hu.1, hu.2⟩).2
  have hm := hN.subset_expDomainAt (logAt_mem (hU.mem_image_normalDomain hw hpU))
  rw [he, mem_expDomainAt, cov.mem_geodesicDomain_smul (v := w), mul_one] at hm
  rw [geodesicDomain, hD, mem_ofPred, sub_add_cancel] at hm
  exact hm

end CovariantDerivative
