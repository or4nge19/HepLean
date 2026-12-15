/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Cosmology.FLRW.Spacetime
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.CauchySlice

/-!
# Exact causal cuts of a closed dust spacetime

In the closed Λ–dust FLRW spacetime, two events are causally related exactly when their angular
distance on the unit three-sphere is at most their conformal time difference: the causal cut on
every spatial slice is the closed angular ball of that radius.

## i. Overview

A great-circle segment traversed
at constant conformal speed realizes every pair in this ball, including antipodes. Consequently
the domain of dependence of radial initial data is decided by inclusion of one closed interval of
polar angles, and the deformed constraint data of `FLRW/DeformedData.lean` agree with the FLRW
data on every past cut that misses the deformation annulus.

**Conventions**

The metric `g` keeps O'Neill's signature `(-, +, +, +)`; the causal relation is that of the
spacetime metric `-g` (`PseudoRiemannian.negMetric`), so that its physical meaning is unchanged.

## ii. Key results

* `PseudoRiemannian.FLRW.IsFriedmannScale.causalLE_iff_arccos_inner_le`: causal order is
  angular distance at most elapsed conformal time.
* `PseudoRiemannian.FLRW.IsFriedmannScale.angle_image_causalCut`,
  `isGreatest_angle_causalCut`: the polar angles of a past cut form a closed interval, and its
  largest value is attained.
* `PseudoRiemannian.FLRW.IsFriedmannScale.causalCut_subset_openCap_iff`,
  `causalCut_subset_closedCap_iff`: when a past cut lies in a cap.
* `PseudoRiemannian.FLRW.IsFriedmannScale.forall_maxChain_meets_radial_iff`: the domain of
  dependence of radial initial data, tested on inextendible causal chains.
* `PseudoRiemannian.FLRW.IsFriedmannScale.deformedData_eq_of_causalCut_disjoint_annulus`: the
  deformed data are the FLRW data on every past cut disjoint from the annulus.

## iii. Table of contents

- A. Exact causal cuts of a closed dust spacetime

## iv. References

* `PhyslibAlpha.Cosmology.FLRW.Spacetime`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.CauchySlice`
-/

/-!
## A. Exact causal cuts of a closed dust spacetime
-/

public section

open Set Real Function PseudoRiemannian
open scoped Manifold ContDiff Topology EuclideanSpace

namespace PseudoRiemannian.FLRW.IsFriedmannScale

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => Metric.sphere (0 : E) 1
local notation "Iₘ" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)
variable {Λ G ρ₀ a t₀ t₁ : ℝ} {s : ℝ → ℝ} (h : IsFriedmannScale Λ G ρ₀ a t₀ t₁ s)
include h

/-- Conformal time strictly orders the physical time slices: an instance of
`RobertsonWalker.strictMonoOn_conformalParameter`. -/
lemma strictMonoOn_conformalTime : StrictMonoOn (conformalTime s t₀) (Ioi t₁) :=
  RobertsonWalker.strictMonoOn_conformalParameter (J := timeAxis t₁)
    (f := s ∘ (Subtype.val : timeAxis t₁ → ℝ)) (fun b ↦ h.pos b b.2)
    (fun b ↦ h.hasDerivAt_conformalTime b.2) (convex_Ioi t₁)

variable {C : Manifold.ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3))
    (timeAxis t₁ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  (hC : ∀ (p : timeAxis t₁ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p), w ∈ C.cone p ↔
      (letI := (flrwMetric h).toPseudoInnerProductSpace
      letI := negMetric (𝓘(ℝ, ℝ).prod (𝓡 3))
        (timeAxis t₁ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      PseudoInnerProductSpace.IsFutureCausal
        (liftB 𝓘(ℝ, ℝ) (𝓡 3) (RobertsonWalker.unitTime (timeAxis t₁)) p) w))
include hC

/-- Two events in the closed dust solution are causally related precisely when their angular
separation is at most the elapsed conformal time, for the cone structure of the future causal
cones of `∂_t`. Equality includes the null boundary. -/
lemma causalLE_iff_arccos_inner_le {u v : timeAxis t₁} {x y : S³} :
    C.CausalLE (u,x) (v,y) ↔
      arccos (inner ℝ (y : E) (x : E)) ≤ conformalTime s t₀ v - conformalTime s t₀ u := by
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  have hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) S³ (s ∘ (Subtype.val : timeAxis t₁ → ℝ)) :=
    RobertsonWalker.isWarpedProduct_metric h.contDiffAt h.pos
  refine RobertsonWalker.causalLE_iff_arccos_inner_le hW (fun b ↦ h.hasDerivAt_conformalTime b.2)
    h.contMDiff_conformalTime (convex_Ioi _) ?_ hC
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- Every intermediate polar angle in the past cut is attained. The formula also
applies to a slice later than the event, in which case the interval is empty. -/
lemma angle_image_causalCut (u v : timeAxis t₁) (e x : S³) :
    {a : ℝ | ∃ y : S³, C.CausalLE (u,y) (v,x) ∧
      InnerProductGeometry.angle (e : E) y = a} =
        Icc (max 0 (InnerProductGeometry.angle (e : E) x -
            (conformalTime s t₀ v - conformalTime s t₀ u)))
                (min π (InnerProductGeometry.angle (e : E) x +
                    (conformalTime s t₀ v - conformalTime s t₀ u))) := by
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hr : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  simp_rw [h.causalLE_iff_arccos_inner_le hC]
  simpa only [InnerProductGeometry.angle, norm_eq_of_mem_sphere, one_mul, div_one] using
    InnerProductGeometry.angle_image_closedBall hr e x (conformalTime s t₀ v - conformalTime s t₀ u)

/-- On every earlier slice the past cut actually attains its largest angle from any
chosen cap center. The formula saturates at the antipode. -/
lemma isGreatest_angle_causalCut {u v : timeAxis t₁} (huv : u ≤ v) (e x : S³) :
    IsGreatest {a : ℝ | ∃ y : S³,
      C.CausalLE (u,y) (v,x) ∧
        InnerProductGeometry.angle (e : E) y = a}
      (min π (InnerProductGeometry.angle (e : E) x +
        (conformalTime s t₀ v - conformalTime s t₀ u))) := by
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hr : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have ht := sub_nonneg.mpr (h.strictMonoOn_conformalTime.monotoneOn u.2 v.2 huv)
  simp_rw [h.causalLE_iff_arccos_inner_le hC]
  simpa only [InnerProductGeometry.angle, norm_eq_of_mem_sphere, one_mul, div_one] using
    InnerProductGeometry.isGreatest_angle_closedBall hr e x ht

/-- The past cut lies in an open initial cap exactly up to the strict angular threshold.
This includes the slice at the event time and cuts that reach the antipode. -/
lemma causalCut_subset_openCap_iff {u v : timeAxis t₁} (huv : u ≤ v) (e x : S³) {R : ℝ}
    (hR : R ≤ π) :
    (∀ y : S³, C.CausalLE (u,y) (v,x) → InnerProductGeometry.angle (e : E) y < R) ↔
      InnerProductGeometry.angle (e : E) x + (conformalTime s t₀ v - conformalTime s t₀ u) < R := by
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  obtain ⟨⟨y, hy, he⟩, hmax⟩ := h.isGreatest_angle_causalCut hC huv e x
  constructor
  · intro hc
    exact (min_lt_iff.mp (he ▸ hc y hy)).resolve_left hR.not_gt
  · intro ht z hz
    exact (hmax ⟨z, hz, rfl⟩).trans_lt ((min_le_right ..).trans_lt ht)

/-- The closed initial cap includes its boundary. At radius π it contains every cut. -/
lemma causalCut_subset_closedCap_iff {u v : timeAxis t₁} (huv : u ≤ v) (e x : S³) (R : ℝ) :
    (∀ y : S³, C.CausalLE (u,y) (v,x) → InnerProductGeometry.angle (e : E) y ≤ R) ↔
      min π (InnerProductGeometry.angle (e : E) x + (conformalTime s t₀ v - conformalTime s t₀ u)) ≤
          R := by
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  obtain ⟨⟨y, hy, he⟩, hmax⟩ := h.isGreatest_angle_causalCut hC huv e x
  exact ⟨fun hall ↦ he ▸ hall y hy, fun hR z hz ↦ (hmax ⟨z, hz, rfl⟩).trans hR⟩

/-- The future domain of dependence of arbitrary radial initial data, tested on all
inextendible causal histories, is determined by inclusion of a single closed interval. -/
lemma forall_maxChain_meets_radial_iff {u v : timeAxis t₁} (huv : u ≤ v) (e x : S³) (B : Set ℝ) :
    (∀ c : Set (timeAxis t₁ × S³), IsMaxChain C.CausalLE c → (v,x) ∈ c →
      ∃ y : S³, InnerProductGeometry.angle (e : E) y ∈ B ∧ (u,y) ∈ c) ↔
      Icc (max 0 (InnerProductGeometry.angle (e : E) x -
          (conformalTime s t₀ v - conformalTime s t₀ u)))
              (min π (InnerProductGeometry.angle (e : E) x +
                  (conformalTime s t₀ v - conformalTime s t₀ u))) ⊆ B := by
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  let _ := (RobertsonWalker.base (timeAxis t₁)).toPseudoInnerProductSpace
  have hW : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) S³ (s ∘ (Subtype.val : timeAxis t₁ → ℝ)) :=
    RobertsonWalker.isWarpedProduct_metric h.contDiffAt h.pos
  have hr : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have he := RobertsonWalker.forall_maxChain_meets_slice_iff hW
      (fun b ↦ h.hasDerivAt_conformalTime b.2) h.contMDiff_conformalTime (convex_Ioi _) hr hC huv x
          {y : S³ | InnerProductGeometry.angle (e : E) y ∈ B}
  rw [← h.angle_image_causalCut hC u v e x]
  refine he.trans ⟨?_,?_⟩
  · rintro hall _ ⟨y,hy,rfl⟩
    exact hall y hy
  · exact fun hsub y hy ↦ hsub ⟨y,hy,rfl⟩

/-- For any observer, disjointness of the exact radial cut from the open seed annulus
makes every component of the deformed constraint data agree with FLRW throughout the
initial past cut. This applies on either side of the annulus and at a grazing endpoint. -/
lemma deformedData_eq_of_causalCut_disjoint_annulus (ha : 0 < a) (hG : G ≠ 0) {H₀ : ℝ}
    (hH₀ : H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3)
    {χ₀ χ₁ : ℝ} (h₀ : 0 ≤ χ₀) (h₀₁ : χ₀ < χ₁) (h₁ : χ₁ ≤ π)
    {k : ℕ} {ψ : Fin k → ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hsupp : ∀ i, tsupport (ψ i) ⊆ Ioo (a * cos χ₁) (a * cos χ₀))
    (q p : Fin k → ℝ) (v : timeAxis t₁) (x : S³)
    (hd : Disjoint (Icc (max 0 (InnerProductGeometry.angle (pole : E) x - conformalTime s t₀ v))
      (min π (InnerProductGeometry.angle (pole : E) x + conformalTime s t₀ v))) (Ioo χ₀ χ₁))
    {y : S³} (hc : C.CausalLE ((⟨t₀, h.lt⟩ : timeAxis t₁),y) (v,x)) :
    (deformedMetric ha.ne' hψ q).pseudoInner y = (roundMetric ha.ne').pseudoInner y ∧
      deformedShear ha.ne' hψ q p y = 0 ∧ deformedDensity ha.ne' hψ Λ G H₀ q p y = ρ₀ ∧
      deformedCurrent ha.ne' hψ G q p y = 0 := by
  let _ := (flrwMetric h).toPseudoInnerProductSpace
  have hmem := (Set.ext_iff.mp (h.angle_image_causalCut hC ⟨t₀,h.lt⟩ v pole x)
    (InnerProductGeometry.angle (pole : E) y)).mp ⟨y,hc,rfl⟩
  have hα := Set.disjoint_left.mp hd (by simpa [conformalTime] using hmem)
  refine deformedData_eq_of_notMem ha.ne' hψ hG hH₀ q p fun i hi ↦ hα ?_
  simpa [InnerProductGeometry.angle, pole, EuclideanSpace.inner_single_left] using
    arccos_mem_Ioo_of_mul_mem_Ioo ha h₀ h₀₁ h₁ (hsupp i hi)

end PseudoRiemannian.FLRW.IsFriedmannScale
