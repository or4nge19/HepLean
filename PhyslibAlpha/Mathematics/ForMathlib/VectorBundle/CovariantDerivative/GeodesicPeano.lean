/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.Peano
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Geodesic

/-!
# Geodesics with inward initial data

Continuous coefficients suffice for one-sided existence, including at a corner.

## i. Overview

Convexity of the model range supplies an open family of possible velocities.

## ii. Key results

* `isGeodesicOn_symm_of_hasDerivWithinAt`
* `exists_isGeodesicOn_Icc_of_mem_interior`
* `exists_eventually_isGeodesicOn_Icc`
* `continuousOn_connectionCoeff_target`

## iii. Table of contents

- A. Geodesics with inward initial data

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.Peano`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Geodesic`
-/

/-!
## A. Geodesics with inward initial data
-/

public noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}

/-- A solution of the coordinate system within an interval gives an intrinsic
geodesic with the prescribed one-sided velocity, including both endpoints. -/
lemma isGeodesicOn_symm_of_hasDerivWithinAt {s : Set ℝ} (hu : UniqueDiffOn ℝ s)
    {z w : ℝ → E} (hz : MapsTo z s (extChartAt I x).target)
    (hd : ∀ t ∈ s, HasDerivWithinAt z (w t) s t)
    (hw : ∀ t ∈ s, HasDerivWithinAt w (-cov.connectionCoeff x (z t) (w t) (w t)) s t)
    (hc : ContinuousOn (fun t ↦ cov.connectionCoeff x (z t) (w t) (w t)) s) :
    let γ := (extChartAt I x).symm ∘ z
    cov.IsGeodesicOn γ s ∧ ∀ t ∈ s,
      velocityWithin I γ s t =
        ⟨γ t, (trivializationAt E (TangentSpace I) x).symmL ℝ (γ t) (w t)⟩ := by
  let γ := (extChartAt I x).symm ∘ z
  have hw₁ : ContDiffOn ℝ 1 w s :=
    (contDiffOn_one_iff_derivWithin hu).mpr
      ⟨fun t ht ↦ (hw t ht).differentiableWithinAt,
        hc.neg.congr fun t ht ↦ (hw t ht).derivWithin (hu _ ht)⟩
  have hz₂ : ContDiffOn ℝ 2 z s := by
    rw [← one_add_one_eq_two, contDiffOn_succ_iff_derivWithin hu]
    exact ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, by simp,
      hw₁.congr fun t ht ↦ (hd t ht).derivWithin (hu _ ht)⟩
  have hγ : ContMDiffOn 𝓘(ℝ) I 2 γ s :=
    (contMDiffOn_extChartAt_symm (n := 2) x).comp hz₂.contMDiffOn hz
  have hp (t) (ht : t ∈ s) : γ t ∈ (chartAt H x).source := by
    simpa [γ] using (extChartAt I x).map_target (hz ht)
  have he : EqOn (extChartAt I x ∘ γ) z s :=
    fun _ ht ↦ (extChartAt I x).right_inv (hz ht)
  have hv : EqOn (derivWithin (extChartAt I x ∘ γ) s) w s :=
    fun t ht ↦ ((hd t ht).congr he (he ht)).derivWithin (hu _ ht)
  let e := trivializationAt E (TangentSpace I) x
  have hi (t) (ht : t ∈ s) (v : TangentSpace I (γ t)) :
      e.symmL ℝ (γ t) (e.continuousLinearMapAt ℝ (γ t) v) = v :=
    e.symmL_continuousLinearMapAt (by simpa [e] using hp t ht) _
  refine ⟨isGeodesicOn_iff_accelerationWithin_eq_zero.mpr ⟨fun t ht ↦
    ((hγ t ht).velocityWithin (m := 1) (by norm_num) ht hu).mdifferentiableWithinAt
      one_ne_zero, ?_⟩, ?_⟩
  · intro t ht
    have ha := cov.continuousLinearMapAt_accelerationWithin (hp t ht) (hγ t ht) ht hu
    dsimp only at ha
    rw [((hw t ht).congr hv (hv ht)).derivWithin (hu _ ht), hv ht, he ht, neg_add_cancel] at ha
    exact (hi t ht _).symm.trans ((congrArg (e.symmL ℝ (γ t)) ha).trans (map_zero _))
  · intro t ht
    have h := continuousLinearMapAt_velocityWithin (hp t ht)
      ((hγ t ht).mdifferentiableWithinAt two_ne_zero) (hu _ ht)
    rw [hv ht] at h
    exact congrArg (TotalSpace.mk (F := E) (γ t))
      ((hi t ht _).symm.trans (congrArg (e.symmL ℝ (γ t)) h))

/-- **One-sided Peano existence at a corner.** A chord from the centre of the
chart into the interior determines an admissible initial velocity. No Lipschitz
estimate or separation axiom on the manifold is required. -/
lemma exists_isGeodesicOn_Icc_of_mem_interior
    (hΓ : ContinuousOn (cov.connectionCoeff x) (extChartAt I x).target)
    (v : E) (hv : extChartAt I x x + (v : E) ∈ interior (range I)) :
    ∃ T > (0 : ℝ), ∃ γ : ℝ → M, velocityWithin I γ (Icc 0 T) 0 = ⟨x, v⟩ ∧
      cov.IsGeodesicOn γ (Icc 0 T) := by
  let a := extChartAt I x x
  let F : E × E → E × E := fun q ↦ (q.2, -cov.connectionCoeff x q.1 q.2 q.2)
  let S : Set (E × E) := (extChartAt I x).target ×ˢ univ
  have hS : (a, v) ∈ S := ⟨(extChartAt I x).map_source (mem_extChartAt_source x), trivial⟩
  have hF : ContinuousOn F S :=
    continuousOn_snd.prodMk ((((hΓ.comp (s := S) continuousOn_fst fun _ h ↦ h.1).clm_apply
      continuousOn_snd).clm_apply continuousOn_snd).neg)
  have hc : ∀ᶠ q : ℝ × (E × E) in 𝓝 (0, F (a, v)), 0 ≤ q.1 →
      (a, (v : E)) + q.1 • q.2 ∈ S := by
    have h₁ : Tendsto (fun q : ℝ × (E × E) ↦ a + q.2.1) (𝓝 (0, F (a, v)))
        (𝓝 (a + (v : E))) :=
      (continuous_const.add continuous_snd.fst).continuousAt
    have h₂ : Tendsto (fun q : ℝ × (E × E) ↦ a + q.1 • q.2.1) (𝓝 (0, F (a, v)))
        (𝓝 a) := by
      have ht : Continuous (fun q : ℝ × (E × E) ↦ a + q.1 • q.2.1) := by fun_prop
      simpa using ht.tendsto ((0 : ℝ), F (a, v))
    filter_upwards [h₁ (mem_interior_iff_mem_nhds.mp hv),
      h₂.eventually (eventually_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin x)),
      continuous_fst.continuousAt.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with q hq hq' ht
    intro ht'
    refine ⟨hq' ?_, trivial⟩
    have h := I.convex_range (x := a) ⟨chartAt H x x, rfl⟩ (y := a + q.2.1) hq
      (sub_nonneg.mpr (le_of_lt ht)) ht' (sub_add_cancel _ _)
    simpa only [smul_add, sub_smul, one_smul, ← add_assoc, sub_add_cancel] using h
  obtain ⟨T, hT, f, hf, h⟩ := ODE.exists_integralCurve_of_inward hS hF hc
  let z := fun t ↦ (f t).1
  let w := fun t ↦ (f t).2
  have hz : MapsTo z (Icc 0 T) (extChartAt I x).target := fun t ht ↦ (h _ ht).1.1
  have hd (t) (ht : t ∈ Icc 0 T) : HasDerivWithinAt z (w t) (Icc 0 T) t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (h _ ht).2
  have hw (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt w (-cov.connectionCoeff x (z t) (w t) (w t)) (Icc 0 T) t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (h _ ht).2
  have hwc : ContinuousOn w (Icc 0 T) := fun t ht ↦ (hw t ht).continuousWithinAt
  have hzc : ContinuousOn z (Icc 0 T) := fun t ht ↦ (hd t ht).continuousWithinAt
  obtain ⟨hg, hv'⟩ := cov.isGeodesicOn_symm_of_hasDerivWithinAt (uniqueDiffOn_Icc hT)
    hz hd hw (((hΓ.comp hzc hz).clm_apply hwc).clm_apply hwc)
  refine ⟨T, hT, _, ?_, hg⟩
  rw [hv' 0 (left_mem_Icc.mpr hT.le)]
  have h₀ : ((extChartAt I x).symm ∘ z) 0 = x := by
    simp only [Function.comp_apply, z, hf]
    exact (extChartAt I x).left_inv (mem_extChartAt_source x)
  rw [h₀, TangentBundle.symmL_trivializationAt_self]
  exact congrArg (TotalSpace.mk (F := E) x) (congrArg Prod.snd hf)

/-- The admissible one-sided velocities contain a nonempty open set. -/
lemma exists_eventually_isGeodesicOn_Icc
    (hΓ : ContinuousOn (cov.connectionCoeff x) (extChartAt I x).target) :
    ∃ u : E, ∀ᶠ v : E in 𝓝 u, ∃ T > (0 : ℝ), ∃ γ : ℝ → M,
      velocityWithin I γ (Icc 0 T) 0 = ⟨x, v⟩ ∧ cov.IsGeodesicOn γ (Icc 0 T) := by
  obtain ⟨w, hw⟩ := I.nonempty_interior
  let a := extChartAt I x x
  have he : a + (w - a) ∈ interior (range I) := by rwa [add_sub_cancel]
  have hn : ∀ᶠ v : E in 𝓝 (w - a), a + v ∈ interior (range I) :=
    (continuous_const.add continuous_id').continuousAt.eventually
      (isOpen_interior.eventually_mem he)
  exact ⟨w - a, hn.mono fun v hv ↦ cov.exists_isGeodesicOn_Icc_of_mem_interior hΓ v hv⟩

variable [T2Space M] [IsManifold I 3 M]

/-- A C¹ connection has continuous coefficients on the entire tangent chart. -/
lemma continuousOn_connectionCoeff_target (cov : CovariantDerivative I E
    (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 1] (x : M) :
    ContinuousOn (cov.connectionCoeff x) (extChartAt I x).target := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  exact ((cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) x).mono fun y hy ↦
    ⟨hy, by simpa using (extChartAt I x).map_target hy⟩).continuousOn

end CovariantDerivative
