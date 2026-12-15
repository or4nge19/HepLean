/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackWithin.Torsion
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.ContMDiff.FiniteDimension

/-!
# The commutator of partial covariant derivatives within a set

Let `∇` be a `C¹` connection on a finite-rank `C²` bundle `V → M` and `f : E' → M` a map from a
real normed space, with a section `Z` of `V` along `f`, both `C²` within a set `U` at `q`.

## i. Overview

For
directions `a b : E'`, the commutator of the partial covariant derivatives within `U` is the
curvature on the partial velocities:
`D_a D_b Z - D_b D_a Z = R(df_U a, df_U b) Z` at `q` (O'Neill, Proposition 4.44 (2), with
`R = -R^{O'Neill}`). As in 4.44 (1), `U` only has to be a set of unique differentiability with `q`
in the closure of its interior: rectangles with corners are included, and `M` may have corners as
well.

Everything is read in the chart and frame at `f q`, with the connection coefficients `Γ` of
`CovariantDerivative.connectionCoeff` regarded as a function on `M`. The second derivatives
within `U` of the readouts of `Z` and of `f` are symmetric by Schwarz's theorem within `U`, the
first-order cross terms cancel, and what remains is the curvature in coordinates
`∂_u Γ(v) - ∂_v Γ(u) + Γ(u) Γ(v) - Γ(v) Γ(u)`
(`CovariantDerivative.continuousLinearMapAt_curvatureTensor_eq_connectionCoeff`), which holds on
manifolds with corners because the coefficients are differentiated on `M`, not in the chart.

**Implementation notes**

The statement beats O'Neill's (smooth two-parameter maps on open sets with the interval
condition, the Levi-Civita connection of a semi-Riemannian manifold, vector fields on the map) by
allowing any parameter space, any set of unique differentiability accumulated by its interior,
data of class `C²` within it, a `C¹` connection on any finite-rank bundle, and a target with
corners.

## ii. Key results

* `CovariantDerivative.continuousLinearMapAt_curvatureTensor_eq_connectionCoeff`: the curvature
  tensor in the frame at `p`, corners allowed.
* `CovariantDerivative.pullbackWithin_pullbackWithin_sub`: O'Neill 4.44 (2) within `U`.
* `CovariantDerivative.pullbackWithin_pullbackWithin_sub_of_convex`: the same on a convex set with
  nonempty interior.
* `CovariantDerivative.continuousLinearMapAt_curvatureTensor_fderivWithin` computes the
  curvature in a fixed chart, using derivatives within its target even at corners.

## iii. Table of contents

- A. The commutator of partial covariant derivatives within a set

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 4.44 and Lemma 3.38.
-/

/-!
## A. The commutator of partial covariant derivatives within a set
-/

public section

open Bundle Set Filter NormedSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] (cov : CovariantDerivative I F V)

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M] [ContMDiffVectorBundle 2 F V I]
  [ContMDiffCovariantDerivative cov 1]


/-- The connection coefficients in the chart and frame at `p`, read as a function on `M`, are
differentiable at `p`. -/
lemma mdifferentiableAt_connectionCoeff_extChartAt (p : M) :
    MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)
      (fun r ↦ cov.connectionCoeff p (extChartAt I p r)) p := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) F V I := by norm_num; infer_instance
  have hT := cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) p
  have hp : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpV := FiberBundle.mem_baseSet_trivializationAt F V p
  have hS : (chartAt H p).source ∩ (trivializationAt F V p).baseSet ∈ 𝓝 p :=
    ((chartAt H p).open_source.inter (trivializationAt F V p).open_baseSet).mem_nhds ⟨hp, hpV⟩
  have hmaps : (chartAt H p).source ∩ (trivializationAt F V p).baseSet ⊆
      extChartAt I p ⁻¹' ((extChartAt I p).target ∩
        (extChartAt I p).symm ⁻¹' (trivializationAt F V p).baseSet) := by
    intro r hr
    have hr' : r ∈ (extChartAt I p).source := by rw [extChartAt_source]; exact hr.1
    exact ⟨(extChartAt I p).map_source hr', by
      rw [mem_preimage, (extChartAt I p).left_inv hr']; exact hr.2⟩
  have hcomp := (hT (extChartAt I p p) (hmaps ⟨hp, hpV⟩)).comp_contMDiffWithinAt
    ((contMDiffAt_extChartAt (n := 1)).contMDiffWithinAt
      (s := (chartAt H p).source ∩ (trivializationAt F V p).baseSet)) hmaps
  exact (hcomp.contMDiffAt hS).mdifferentiableAt one_ne_zero

/-- **The curvature tensor in a frame, corners allowed.** With `Γ` the connection coefficients in
the chart and frame at `p` read as a function on `M`, and `û`, `v̂` the chart readouts of
`u v ∈ T_p M`:
`R(u, v) σ_c = (dΓ u) v̂ c - (dΓ v) û c + Γ(û) Γ(v̂) c - Γ(v̂) Γ(û) c` in the frame (O'Neill,
Lemma 3.38, for any connection, with `R = -R^{O'Neill}`). -/
lemma continuousLinearMapAt_curvatureTensor_eq_connectionCoeff (p : M)
    (u v : TangentSpace I p) (c : F) :
    (trivializationAt F V p).continuousLinearMapAt ℝ p
        (cov.curvatureTensor p u v ((trivializationAt F V p).symmL ℝ p c)) =
      mvfderiv I (fun r ↦ cov.connectionCoeff p (extChartAt I p r)) p u
          ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p v) c -
        mvfderiv I (fun r ↦ cov.connectionCoeff p (extChartAt I p r)) p v
          ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p u) c +
        cov.connectionCoeff p (extChartAt I p p)
          ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p u)
          (cov.connectionCoeff p (extChartAt I p p)
            ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p v) c) -
        cov.connectionCoeff p (extChartAt I p p)
          ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p v)
          (cov.connectionCoeff p (extChartAt I p p)
            ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p u) c) := by
  have hp : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpV := FiberBundle.mem_baseSet_trivializationAt F V p
  have hpT : p ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p
  have hΓ := cov.mdifferentiableAt_connectionCoeff_extChartAt p
  have hFr (w : E) : MDiffAt (T% (fun y ↦ (trivializationAt E (TangentSpace I) p).symmL ℝ y w)) p :=
    (((trivializationAt E (TangentSpace I) p).contMDiffOn_symmL_const (n := 1) w).contMDiffAt
      ((trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds hpT)).mdifferentiableAt
        one_ne_zero
  have hS : CMDiffAt 2 (T% (fun y ↦ (trivializationAt F V p).symmL ℝ y c)) p :=
    ((trivializationAt F V p).contMDiffOn_symmL_const (n := 2) c).contMDiffAt
      ((trivializationAt F V p).open_baseSet.mem_nhds hpV)
  -- coordinate fields commute
  have hbr (w w' : E) : VectorField.mlieBracket I
      (fun y ↦ (trivializationAt E (TangentSpace I) p).symmL ℝ y w)
      (fun y ↦ (trivializationAt E (TangentSpace I) p).symmL ℝ y w') p = 0 := by
    have h := Bundle.Trivialization.flatCovariantDerivative_sub (p := p) hp (hFr w) (hFr w')
    rw [(trivializationAt E (TangentSpace I) p).flatCovariantDerivative_symmL_const w' hpT,
      (trivializationAt E (TangentSpace I) p).flatCovariantDerivative_symmL_const w hpT] at h
    simpa using h.symm
  -- `∇_{∂_w} σ_c` is the section with readout `Γ(w) c`
  have hin (w : E) {y : M} (hy : y ∈ (chartAt H p).source)
      (hyV : y ∈ (trivializationAt F V p).baseSet) :
      cov (fun y ↦ (trivializationAt F V p).symmL ℝ y c) y
          ((trivializationAt E (TangentSpace I) p).symmL ℝ y w) =
        (trivializationAt F V p).symmL ℝ y (cov.connectionCoeff p (extChartAt I p y) w c) := by
    rw [connectionCoeff_apply_eq_cov cov hy hyV,
      (trivializationAt F V p).symmL_continuousLinearMapAt hyV]
  -- the second covariant derivatives of the frame section in the frame
  have hout (w w' : E) :
      (trivializationAt F V p).continuousLinearMapAt ℝ p
        (cov (fun y ↦ cov (fun y ↦ (trivializationAt F V p).symmL ℝ y c) y
          ((trivializationAt E (TangentSpace I) p).symmL ℝ y w')) p
          ((trivializationAt E (TangentSpace I) p).symmL ℝ p w)) =
        mvfderiv I (fun r ↦ cov.connectionCoeff p (extChartAt I p r)) p
            ((trivializationAt E (TangentSpace I) p).symmL ℝ p w) w' c +
          cov.connectionCoeff p (extChartAt I p p) w
            (cov.connectionCoeff p (extChartAt I p p) w' c) := by
    have hτ := cov.mdifferentiableAt_apply hS (hFr w')
    have hev : (fun y ↦ (trivializationAt F V p).continuousLinearMapAt ℝ y
        (cov (fun y ↦ (trivializationAt F V p).symmL ℝ y c) y
          ((trivializationAt E (TangentSpace I) p).symmL ℝ y w'))) =ᶠ[𝓝 p]
          fun y ↦ cov.connectionCoeff p (extChartAt I p y) w' c := by
      filter_upwards [((chartAt H p).open_source.inter
        (trivializationAt F V p).open_baseSet).mem_nhds ⟨hp, hpV⟩] with y hy
      rw [hin w' hy.1 hy.2, (trivializationAt F V p).continuousLinearMapAt_symmL hy.2]
    rw [eq_flatCovariantDerivative_add_localConnectionForm _ cov.isCovariantDerivativeOn hpV hτ,
      add_apply, map_add]
    congr 1
    · have h1 : mvfderiv I (fun y ↦ cov.connectionCoeff p (extChartAt I p y) w' c) p
            ((trivializationAt E (TangentSpace I) p).symmL ℝ p w) =
          mvfderiv I (fun y ↦ cov.connectionCoeff p (extChartAt I p y) w') p
            ((trivializationAt E (TangentSpace I) p).symmL ℝ p w) c :=
        mvfderiv_clm_apply_const (hΓ.clm_apply (mdifferentiableAt_const (c := w'))) c _
      have h2 : mvfderiv I (fun y ↦ cov.connectionCoeff p (extChartAt I p y) w') p
            ((trivializationAt E (TangentSpace I) p).symmL ℝ p w) =
          mvfderiv I (fun r ↦ cov.connectionCoeff p (extChartAt I p r)) p
            ((trivializationAt E (TangentSpace I) p).symmL ℝ p w) w' :=
        mvfderiv_clm_apply_const hΓ w' _
      simp only [Bundle.Trivialization.flatCovariantDerivative, ContinuousLinearMap.comp_apply,
        (trivializationAt F V p).continuousLinearMapAt_symmL hpV, hev.mvfderiv_eq, h1, h2]
    · rw [hin w' hp hpV, ← cov.connectionCoeff_apply hp hpV]
  have hu : (trivializationAt E (TangentSpace I) p).symmL ℝ p
      ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p u) = u :=
    (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hpT u
  have hv : (trivializationAt E (TangentSpace I) p).symmL ℝ p
      ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p v) = v :=
    (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hpT v
  have hR := cov.curvatureTensor_apply
    (hFr ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p u))
    (hFr ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p v)) hS
  rw [hu, hv] at hR
  rw [hR, curvature_apply, hbr, map_zero, sub_zero, map_sub, hout, hout, hu, hv]
  abel



variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **O'Neill, Proposition 4.44 (2), within a set.** For a `C¹` connection and a section `Z` along
`f`, both `C²` within `U` at `q`, the commutator of the partial covariant derivatives within `U`
is the curvature on the partial velocities:
`D_a D_b Z - D_b D_a Z = R(df_U a, df_U b) Z` at `q`. -/
lemma pullbackWithin_pullbackWithin_sub {f : E' → M} {U : Set E'} {q : E'}
    {Z : Π y, V (f y)}
    (hZ : ContMDiffWithinAt 𝓘(ℝ, E') (I.prod 𝓘(ℝ, F)) 2
      (fun y ↦ (⟨f y, Z y⟩ : TotalSpace F V)) U q)
    (hU : UniqueDiffOn ℝ U) (hq : q ∈ closure (interior U)) (hqU : q ∈ U) (a b : E') :
    cov.pullbackWithin 𝓘(ℝ, E') f U
          (fun y ↦ cov.pullbackWithin 𝓘(ℝ, E') f U Z y ((fromTangentSpace (𝕜 := ℝ) y).symm b)) q
          ((fromTangentSpace (𝕜 := ℝ) q).symm a) -
        cov.pullbackWithin 𝓘(ℝ, E') f U
          (fun y ↦ cov.pullbackWithin 𝓘(ℝ, E') f U Z y ((fromTangentSpace (𝕜 := ℝ) y).symm a)) q
          ((fromTangentSpace (𝕜 := ℝ) q).symm b) =
      cov.curvatureTensor (f q)
        (mfderivWithin 𝓘(ℝ, E') I f U q ((fromTangentSpace (𝕜 := ℝ) q).symm a))
        (mfderivWithin 𝓘(ℝ, E') I f U q ((fromTangentSpace (𝕜 := ℝ) q).symm b)) (Z q) := by
  have hf : ContMDiffWithinAt 𝓘(ℝ, E') I 2 f U q := (contMDiffWithinAt_totalSpace_iff.1 hZ).1
  have hp : f q ∈ (chartAt H (f q)).source := mem_chart_source H (f q)
  have hpV := FiberBundle.mem_baseSet_trivializationAt F V (f q)
  have hpT : f q ∈ (trivializationAt E (TangentSpace I) (f q)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (f q)
  have hΓ := cov.mdifferentiableAt_connectionCoeff_extChartAt (f q)
  -- the readouts of `Z` and of `f` and their regularity within `U`
  have hζ : ContDiffWithinAt ℝ 2 (fun y ↦ (trivializationAt F V (f q)).continuousLinearMapAt ℝ
      (f y) (Z y)) U q := by
    refine contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffWithinAt_totalSpace_iff.1 hZ).2.congr_of_eventuallyEq ?_
        ((trivializationAt F V (f q)).continuousLinearMapAt_apply_of_mem (R := ℝ) hpV (Z q)))
    filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin
      ((trivializationAt F V (f q)).open_baseSet.mem_nhds hpV)] with y hy
    exact (trivializationAt F V (f q)).continuousLinearMapAt_apply_of_mem (R := ℝ) hy (Z y)
  have hg : ContDiffWithinAt ℝ 2 (extChartAt I (f q) ∘ f) U q :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_extChartAt' (n := 2) hp).comp_contMDiffWithinAt q hf)
  have hζ' :=
    (hζ.fderivWithin_right (m := 1) hU (by norm_num) hqU).differentiableWithinAt one_ne_zero
  have hg' :=
    (hg.fderivWithin_right (m := 1) hU (by norm_num) hqU).differentiableWithinAt one_ne_zero
  have hsζ := hζ.isSymmSndFDerivWithinAt (by simp) hU hq hqU
  have hsg := hg.isSymmSndFDerivWithinAt (by simp) hU hq hqU
  have huq : UniqueMDiffWithinAt 𝓘(ℝ, E') U q :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hU q hqU)
  -- near `q` within `U`
  obtain ⟨O, hO, hqO, hZO⟩ := hZ.contMDiffOn' (m := 1) (by norm_num) (by simp)
  have hnear : ∀ᶠ y in 𝓝[U] q, y ∈ U ∧ MDifferentiableWithinAt 𝓘(ℝ, E') (I.prod 𝓘(ℝ, F))
      (fun y ↦ (⟨f y, Z y⟩ : TotalSpace F V)) U y ∧ f y ∈ (chartAt H (f q)).source ∧
      f y ∈ (trivializationAt F V (f q)).baseSet := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hqO),
      hf.continuousWithinAt.preimage_mem_nhdsWithin
        (((chartAt H (f q)).open_source.inter
          (trivializationAt F V (f q)).open_baseSet).mem_nhds ⟨hp, hpV⟩)] with y hyU hyO hy
    have hyw : ContMDiffWithinAt 𝓘(ℝ, E') (I.prod 𝓘(ℝ, F)) 1
        (fun y ↦ (⟨f y, Z y⟩ : TotalSpace F V)) (U ∩ O) y :=
      (hZO y ⟨mem_insert_of_mem q hyU, hyO⟩).mono
        (inter_subset_inter_left O (subset_insert q U))
    exact ⟨hyU, ((contMDiffWithinAt_inter (hO.mem_nhds hyO)).1 hyw).mdifferentiableWithinAt
      one_ne_zero, hy.1, hy.2⟩
  -- the chart readouts of the partial velocities
  have hread {y : E'} (hyU : y ∈ U) (hyf : MDifferentiableWithinAt 𝓘(ℝ, E') I f U y)
      (hy : f y ∈ (chartAt H (f q)).source) (c : E') :
      (trivializationAt E (TangentSpace I) (f q)).continuousLinearMapAt ℝ (f y)
          (mfderivWithin 𝓘(ℝ, E') I f U y ((fromTangentSpace (𝕜 := ℝ) y).symm c)) =
        fderivWithin ℝ (extChartAt I (f q) ∘ f) U y c :=
    (Bundle.Trivialization.continuousLinearMapAt_trivializationAt_mfderivWithin hy hyf
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hU y hyU)) _).trans
      (DFunLike.congr_fun mvfderivWithin_eq_fderivWithin _)
  have hfq : MDifferentiableWithinAt 𝓘(ℝ, E') I f U q := hf.mdifferentiableWithinAt (by norm_num)
  -- the readout of `D_c Z` near `q`
  have hD1 (c : E') : (fun y ↦ (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f y)
      (cov.pullbackWithin 𝓘(ℝ, E') f U Z y ((fromTangentSpace (𝕜 := ℝ) y).symm c))) =ᶠ[𝓝[U] q]
        fun y ↦
        fderivWithin ℝ (fun y ↦ (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f y) (Z y))
          U y c + cov.connectionCoeff (f q) (extChartAt I (f q) (f y))
            (fderivWithin ℝ (extChartAt I (f q) ∘ f) U y c)
            ((trivializationAt F V (f q)).continuousLinearMapAt ℝ (f y) (Z y)) := by
    filter_upwards [hnear] with y hy
    have hyf : MDifferentiableWithinAt 𝓘(ℝ, E') I f U y :=
      ((mdifferentiableWithinAt_totalSpace I _).1 hy.2.1).1
    rw [cov.continuousLinearMapAt_pullbackWithin_eq_connectionCoeff hy.2.2.1 hy.2.2.2
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hU y hy.1)) hy.2.1,
      hread hy.1 hyf hy.2.2.1, mvfderivWithin_eq_fderivWithin]
    rfl
  -- the pieces are differentiable within `U` at `q`
  have huq : UniqueMDiffWithinAt 𝓘(ℝ, E') U q :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hU q hqU)
  have hζd : MDifferentiableWithinAt 𝓘(ℝ, E') 𝓘(ℝ, F)
      (fun y ↦ (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f y) (Z y)) U q :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mpr
      (hζ.differentiableWithinAt (by norm_num))
  have hζd' (c : E') : MDifferentiableWithinAt 𝓘(ℝ, E') 𝓘(ℝ, F) (fun y ↦ fderivWithin ℝ
      (fun y ↦ (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f y) (Z y)) U y c) U q :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mpr
      (hζ'.clm_apply (differentiableWithinAt_const c))
  have hξd (c : E') : MDifferentiableWithinAt 𝓘(ℝ, E') 𝓘(ℝ, E)
      (fun y ↦ fderivWithin ℝ (extChartAt I (f q) ∘ f) U y c) U q :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mpr
      (hg'.clm_apply (differentiableWithinAt_const c))
  have hΓf : MDifferentiableWithinAt 𝓘(ℝ, E') 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)
      (fun y ↦ cov.connectionCoeff (f q) (extChartAt I (f q) (f y))) U q :=
    hΓ.comp_mdifferentiableWithinAt q hfq
  have hdΓ (d : E') : mvfderivWithin 𝓘(ℝ, E')
      (fun y ↦ cov.connectionCoeff (f q) (extChartAt I (f q) (f y))) U q
        ((fromTangentSpace (𝕜 := ℝ) q).symm d) =
      mvfderiv I (fun r ↦ cov.connectionCoeff (f q) (extChartAt I (f q) r)) (f q)
        (mfderivWithin 𝓘(ℝ, E') I f U q ((fromTangentSpace (𝕜 := ℝ) q).symm d)) :=
    DFunLike.congr_fun (mvfderiv_comp_mfderivWithin q hΓ hfq huq) _
  have hdζ (d : E') : mvfderivWithin 𝓘(ℝ, E')
      (fun y ↦ (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f y) (Z y)) U q
        ((fromTangentSpace (𝕜 := ℝ) q).symm d) =
      fderivWithin ℝ (fun y ↦ (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f y) (Z y))
        U q d :=
    DFunLike.congr_fun mvfderivWithin_eq_fderivWithin _
  have hηq (c : E') : (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f q)
      (cov.pullbackWithin 𝓘(ℝ, E') f U Z q ((fromTangentSpace (𝕜 := ℝ) q).symm c)) =
      fderivWithin ℝ (fun y ↦ (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f y) (Z y))
          U q c + cov.connectionCoeff (f q) (extChartAt I (f q) (f q))
            (fderivWithin ℝ (extChartAt I (f q) ∘ f) U q c)
            ((trivializationAt F V (f q)).continuousLinearMapAt ℝ (f q) (Z q)) :=
    (hD1 c).self_of_nhdsWithin hqU
  -- the readout of `D_d (D_c Z)` at `q`
  have hD2 (c d : E') : (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f q)
      (cov.pullbackWithin 𝓘(ℝ, E') f U
        (fun y ↦ cov.pullbackWithin 𝓘(ℝ, E') f U Z y ((fromTangentSpace (𝕜 := ℝ) y).symm c)) q
        ((fromTangentSpace (𝕜 := ℝ) q).symm d)) =
      fderivWithin ℝ (fderivWithin ℝ
          (fun y ↦ (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f y) (Z y)) U) U q d c +
        (mvfderiv I (fun r ↦ cov.connectionCoeff (f q) (extChartAt I (f q) r)) (f q)
            (mfderivWithin 𝓘(ℝ, E') I f U q ((fromTangentSpace (𝕜 := ℝ) q).symm d))
            (fderivWithin ℝ (extChartAt I (f q) ∘ f) U q c)
            ((trivializationAt F V (f q)).continuousLinearMapAt ℝ (f q) (Z q)) +
          cov.connectionCoeff (f q) (extChartAt I (f q) (f q))
            (fderivWithin ℝ (fderivWithin ℝ (extChartAt I (f q) ∘ f) U) U q d c)
            ((trivializationAt F V (f q)).continuousLinearMapAt ℝ (f q) (Z q)) +
          cov.connectionCoeff (f q) (extChartAt I (f q) (f q))
            (fderivWithin ℝ (extChartAt I (f q) ∘ f) U q c)
            (fderivWithin ℝ (fun y ↦ (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f y)
              (Z y)) U q d)) +
        cov.connectionCoeff (f q) (extChartAt I (f q) (f q))
          (fderivWithin ℝ (extChartAt I (f q) ∘ f) U q d)
          (fderivWithin ℝ (fun y ↦ (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f y)
              (Z y)) U q c +
            cov.connectionCoeff (f q) (extChartAt I (f q) (f q))
              (fderivWithin ℝ (extChartAt I (f q) ∘ f) U q c)
              ((trivializationAt F V (f q)).continuousLinearMapAt ℝ (f q) (Z q))) := by
    rw [cov.continuousLinearMapAt_pullbackWithin_self, (hD1 c).mvfderivWithin_eq
      ((hD1 c).self_of_nhdsWithin hqU), mvfderivWithin_fun_add (hζd' c)
      ((hΓf.clm_apply (hξd c)).clm_apply hζd) huq, add_apply,
      mvfderivWithin_fderivWithin_apply (hU q hqU) hζ' c d,
      mvfderivWithin_clm_apply huq (hΓf.clm_apply (hξd c)) hζd,
      mvfderivWithin_clm_apply huq hΓf (hξd c), add_apply,
      mvfderivWithin_fderivWithin_apply (hU q hqU) hg' c d, hdΓ d, hdζ d, hηq c,
      hread hqU hfq hp d]
  -- the curvature on the partial velocities, in the frame
  have hR := cov.continuousLinearMapAt_curvatureTensor_eq_connectionCoeff (f q)
    (mfderivWithin 𝓘(ℝ, E') I f U q ((fromTangentSpace (𝕜 := ℝ) q).symm a))
    (mfderivWithin 𝓘(ℝ, E') I f U q ((fromTangentSpace (𝕜 := ℝ) q).symm b))
    ((trivializationAt F V (f q)).continuousLinearMapAt ℝ (f q) (Z q))
  rw [hread hqU hfq hp a, hread hqU hfq hp b,
    (trivializationAt F V (f q)).symmL_continuousLinearMapAt hpV] at hR
  have key : (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f q)
      (cov.pullbackWithin 𝓘(ℝ, E') f U
          (fun y ↦ cov.pullbackWithin 𝓘(ℝ, E') f U Z y ((fromTangentSpace (𝕜 := ℝ) y).symm b)) q
          ((fromTangentSpace (𝕜 := ℝ) q).symm a) -
        cov.pullbackWithin 𝓘(ℝ, E') f U
          (fun y ↦ cov.pullbackWithin 𝓘(ℝ, E') f U Z y ((fromTangentSpace (𝕜 := ℝ) y).symm a)) q
          ((fromTangentSpace (𝕜 := ℝ) q).symm b)) =
      (trivializationAt F V (f q)).continuousLinearMapAt ℝ (f q)
        (cov.curvatureTensor (f q)
          (mfderivWithin 𝓘(ℝ, E') I f U q ((fromTangentSpace (𝕜 := ℝ) q).symm a))
          (mfderivWithin 𝓘(ℝ, E') I f U q ((fromTangentSpace (𝕜 := ℝ) q).symm b)) (Z q)) := by
    rw [map_sub, hD2 b a, hD2 a b, hR, hsζ a b, hsg a b, map_add, map_add]
    abel
  have key' := congrArg ((trivializationAt F V (f q)).symmL ℝ (f q)) key
  rwa [(trivializationAt F V (f q)).symmL_continuousLinearMapAt hpV,
    (trivializationAt F V (f q)).symmL_continuousLinearMapAt hpV] at key'

/-- **O'Neill, Proposition 4.44 (2), on a convex set** with nonempty interior, such as a rectangle
with its corners: `D_a D_b Z - D_b D_a Z = R(df_U a, df_U b) Z` at every point of `U`. -/
lemma pullbackWithin_pullbackWithin_sub_of_convex {f : E' → M} {U : Set E'} {q : E'}
    {Z : Π y, V (f y)}
    (hZ : ContMDiffWithinAt 𝓘(ℝ, E') (I.prod 𝓘(ℝ, F)) 2
      (fun y ↦ (⟨f y, Z y⟩ : TotalSpace F V)) U q)
    (hU : Convex ℝ U) (hU' : (interior U).Nonempty) (hqU : q ∈ U) (a b : E') :
    cov.pullbackWithin 𝓘(ℝ, E') f U
          (fun y ↦ cov.pullbackWithin 𝓘(ℝ, E') f U Z y ((fromTangentSpace (𝕜 := ℝ) y).symm b)) q
          ((fromTangentSpace (𝕜 := ℝ) q).symm a) -
        cov.pullbackWithin 𝓘(ℝ, E') f U
          (fun y ↦ cov.pullbackWithin 𝓘(ℝ, E') f U Z y ((fromTangentSpace (𝕜 := ℝ) y).symm a)) q
          ((fromTangentSpace (𝕜 := ℝ) q).symm b) =
      cov.curvatureTensor (f q)
        (mfderivWithin 𝓘(ℝ, E') I f U q ((fromTangentSpace (𝕜 := ℝ) q).symm a))
        (mfderivWithin 𝓘(ℝ, E') I f U q ((fromTangentSpace (𝕜 := ℝ) q).symm b)) (Z q) :=
  cov.pullbackWithin_pullbackWithin_sub hZ (uniqueDiffOn_convex hU hU')
    (by rw [hU.closure_interior_eq_closure_of_nonempty_interior hU']; exact subset_closure hqU)
    hqU a b

open ContinuousLinearMap in
/-- **The curvature tensor in a chart, including corners.** With `Γ` the
connection coefficients in the chart and frame at `x₀`, at every point `z` of the chart
target over the frame domain,
`R(u, v) σ_w = (dΓ u) v w - (dΓ v) u w + Γ(u) Γ(v) w - Γ(v) Γ(u) w` in the frame.
Apply the pullback commutator to the inverse chart and a constant frame section. -/
lemma continuousLinearMapAt_curvatureTensor_fderivWithin {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hzV : (extChartAt I x₀).symm z ∈ (trivializationAt F V x₀).baseSet) (u v : E) (w : F) :
    (trivializationAt F V x₀).continuousLinearMapAt ℝ ((extChartAt I x₀).symm z)
        (cov.curvatureTensor ((extChartAt I x₀).symm z)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z) u)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z) v)
          ((trivializationAt F V x₀).symmL ℝ ((extChartAt I x₀).symm z) w)) =
      fderivWithin ℝ (cov.connectionCoeff x₀) (extChartAt I x₀).target z u v w -
        fderivWithin ℝ (cov.connectionCoeff x₀) (extChartAt I x₀).target z v u w +
        cov.connectionCoeff x₀ z u (cov.connectionCoeff x₀ z v w) -
        cov.connectionCoeff x₀ z v (cov.connectionCoeff x₀ z u w) := by
  set φ := extChartAt I x₀
  set eT := trivializationAt E (TangentSpace I) x₀
  set eV := trivializationAt F V x₀
  set Γ := cov.connectionCoeff x₀
  set U := φ.target
  set Z : Π y : E, V (φ.symm y) := fun y ↦ eV.symmL ℝ (φ.symm y) w
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_extChartAt_target x₀
  have hsrc {y : E} (hy : y ∈ U) : φ.symm y ∈ (chartAt H x₀).source := by
    simpa [φ] using φ.map_target hy
  have huniq {y : E} (hy : y ∈ U) : UniqueMDiffWithinAt 𝓘(ℝ, E) U y :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hU y hy)
  have hf : ContMDiffOn 𝓘(ℝ, E) I 2 φ.symm U := contMDiffOn_extChartAt_symm x₀
  have hframe {y : E} (hy : y ∈ U) (hyV : φ.symm y ∈ eV.baseSet) :
      ∀ᶠ r in 𝓝[U] y, φ.symm r ∈ eV.baseSet :=
    (hf y hy).continuousWithinAt.preimage_mem_nhdsWithin (eV.open_baseSet.mem_nhds hyV)
  have hZ {y : E} (hy : y ∈ U) (hyV : φ.symm y ∈ eV.baseSet) :
      ContMDiffWithinAt 𝓘(ℝ, E) (I.prod 𝓘(ℝ, F)) 2
        (fun y ↦ (⟨φ.symm y, Z y⟩ : TotalSpace F V)) U y :=
    ((eV.contMDiffOn_symmL_const (n := 2) w).contMDiffAt
      (eV.open_baseSet.mem_nhds hyV)).comp_contMDiffWithinAt y (hf y hy)
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) F V I := by norm_num; infer_instance
  have hΓ : DifferentiableWithinAt ℝ Γ U z :=
    ((cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) x₀).differentiableOn
      one_ne_zero z ⟨hz, hzV⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (hframe hz hzV))
  have hread {y : E} (hy : y ∈ U) (c : E) :
      eT.continuousLinearMapAt ℝ (φ.symm y)
        (mfderivWithin 𝓘(ℝ, E) I φ.symm U y ((fromTangentSpace (𝕜 := ℝ) y).symm c)) = c := by
    have hid : φ ∘ φ.symm =ᶠ[𝓝[U] y] id := by
      filter_upwards [self_mem_nhdsWithin] with r hr using φ.right_inv hr
    rw [Bundle.Trivialization.continuousLinearMapAt_trivializationAt_mfderivWithin (hsrc hy)
      ((hf y hy).mdifferentiableWithinAt two_ne_zero) (huniq hy),
      mvfderivWithin_eq_fderivWithin, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      hid.fderivWithin_eq_of_mem hy, fderivWithin_id (hU y hy), ContinuousLinearMap.id_apply]
  let D (b : E) (y : E) := cov.pullbackWithin 𝓘(ℝ, E) φ.symm U Z y
    ((fromTangentSpace (𝕜 := ℝ) y).symm b)
  have hD (b : E) {y : E} (hy : y ∈ U) (hyV : φ.symm y ∈ eV.baseSet) :
      eV.continuousLinearMapAt ℝ (φ.symm y) (D b y) = Γ y b w := by
    have hc : (fun r ↦ eV.continuousLinearMapAt ℝ (φ.symm r) (Z r)) =ᶠ[𝓝[U] y] fun _ ↦ w := by
      filter_upwards [hframe hy hyV] with r hr using eV.continuousLinearMapAt_symmL hr w
    unfold D
    rw [cov.continuousLinearMapAt_pullbackWithin_eq_connectionCoeff (hsrc hy) hyV (huniq hy)
      ((hZ hy hyV).mdifferentiableWithinAt two_ne_zero),
      hc.mvfderivWithin_eq (eV.continuousLinearMapAt_symmL hyV w), hread hy b,
      φ.right_inv hy, eV.continuousLinearMapAt_symmL hyV w]
    simp [Γ]
  have hDD (a b : E) :
      eV.continuousLinearMapAt ℝ (φ.symm z) (cov.pullbackWithin 𝓘(ℝ, E) φ.symm U (D b)
        z ((fromTangentSpace (𝕜 := ℝ) z).symm a)) =
        fderivWithin ℝ Γ U z a b w + Γ z a (Γ z b w) := by
    have he : (fun y ↦ eV.continuousLinearMapAt ℝ (φ.symm y) (D b y)) =ᶠ[𝓝[U] z]
        fun y ↦ Γ y b w := by
      filter_upwards [self_mem_nhdsWithin, hframe hz hzV] with y hy hyV using hD b hy hyV
    have hb := hΓ.clm_apply (differentiableWithinAt_const b)
    have hd := hb.clm_apply (differentiableWithinAt_const w)
    have hσ : MDifferentiableWithinAt 𝓘(ℝ, E) (I.prod 𝓘(ℝ, F))
        (fun y ↦ (⟨φ.symm y, D b y⟩ : TotalSpace F V)) U z := by
      rw [Trivialization.mdifferentiableWithinAt_totalSpace_iff I eV _ (eV.mem_source.mpr hzV)]
      refine ⟨(hf z hz).mdifferentiableWithinAt two_ne_zero, ?_⟩
      refine (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hd).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hframe hz hzV, he] with y hy hye
        exact (eV.continuousLinearMapAt_apply_of_mem ℝ hy (D b y)).symm.trans hye
      · exact (eV.continuousLinearMapAt_apply_of_mem ℝ hzV (D b z)).symm.trans (hD b hz hzV)
    rw [cov.continuousLinearMapAt_pullbackWithin_eq_connectionCoeff (hsrc hz) hzV (huniq hz)
      hσ, he.mvfderivWithin_eq (hD b hz hzV), hread hz a, φ.right_inv hz, hD b hz hzV,
      mvfderivWithin_eq_fderivWithin, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      fderivWithin_clm_apply (hU z hz) hb (differentiableWithinAt_const w),
      fderivWithin_clm_apply (hU z hz) hΓ (differentiableWithinAt_const b)]
    simp only [add_apply, flip_apply, comp_apply, fderivWithin_const_apply, zero_apply,
      map_zero, zero_add, Γ]
  have hdf (c : E) : mfderivWithin 𝓘(ℝ, E) I φ.symm U z ((fromTangentSpace (𝕜 := ℝ) z).symm c) =
      eT.symmL ℝ (φ.symm z) c :=
    (eT.symmL_continuousLinearMapAt (R := ℝ) (by simpa [eT] using hsrc hz) _).symm.trans
      (congrArg (eT.symmL ℝ (φ.symm z)) (hread hz c))
  have h := cov.pullbackWithin_pullbackWithin_sub (f := φ.symm) (Z := Z)
    (hZ hz hzV) hU (extChartAt_target_subset_closure_interior hz) hz u v
  rw [hdf, hdf] at h
  rw [← h, map_sub, hDD, hDD]
  abel

end CovariantDerivative
