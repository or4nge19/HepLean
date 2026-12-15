/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackWithin
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackTorsion
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Mixed partial covariant derivatives of a map within a set

Let `f : E' → M` be a map from a real normed space into a manifold, `C²` within a set `U` at a
point `q`, and `∇` a torsion-free connection on `TM`.

## i. Overview

For directions `a b : E'`, the partial
velocities `x_a = df_U a` and `x_b = df_U b` are sections of `TM` along `f`, and their mixed
covariant derivatives within `U` agree: `D_b x_a = D_a x_b` (O'Neill, Proposition 4.44 (1), for a
two-parameter map `ℝ × ℝ → M`). Here `U` only has to be a set of unique differentiability with
`q` in the closure of its interior, so rectangles with corners, closed half-planes and every
convex set with nonempty interior are included.

In the tangent chart at `f q`, `D_b x_a` is the second derivative within `U` of the chart
representative `φ ∘ f` in the directions `b, a`, plus the local connection form on `x_a, x_b`.
The first is symmetric by Schwarz's theorem within `U`
(`ContDiffWithinAt.isSymmSndFDerivWithinAt`), the second because the connection is torsion-free
(`CovariantDerivative.localConnectionForm_comm`).

**Implementation notes**

The statement beats O'Neill's (smooth two-parameter maps on open sets with the interval
condition, Levi-Civita connections) by allowing any parameter space, any set of unique
differentiability accumulated by its interior, maps of class `C²` within it, and any torsion-free
connection, with no metric. Torsion-freeness is forced: the identity is the vanishing of the
torsion on `x_a, x_b`.

## ii. Key results

* `Bundle.Trivialization.continuousLinearMapAt_trivializationAt_mfderivWithin`: the readout of a
  derivative within a set in a tangent chart is the derivative within the set of the chart
  representative.
* `CovariantDerivative.pullbackWithin_mfderivWithin_comm`: O'Neill 4.44 (1) within `U`.
* `CovariantDerivative.pullbackWithin_mfderivWithin_comm_of_convex`: the same on a convex set with
  nonempty interior, rectangles with corners included.

## iii. Table of contents

- A. Mixed partial covariant derivatives of a map within a set

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 4.44.
-/

/-!
## A. Mixed partial covariant derivatives of a map within a set
-/

public section

open Bundle Set Filter NormedSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

namespace Bundle.Trivialization

/-- The readout of a derivative within a set in a tangent chart is the derivative within the set of
the chart representative. -/
lemma continuousLinearMapAt_trivializationAt_mfderivWithin [IsManifold I 1 M] {f : N → M}
    {s : Set N} {p : M} {y : N} (hy : f y ∈ (chartAt H p).source)
    (hf : MDifferentiableWithinAt J I f s y) (hs : UniqueMDiffWithinAt J s y)
    (v : TangentSpace J y) :
    (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (f y)
        (mfderivWithin J I f s y v) =
      mvfderivWithin J (extChartAt I p ∘ f) s y v := by
  rw [mvfderiv_comp_mfderivWithin y (mdifferentiableAt_extChartAt hy) hf hs,
    ContinuousLinearMap.comp_apply]
  exact (VectorField.mfderiv_extChartAt_apply_eq_trivializationAt hy _).symm

end Bundle.Trivialization

namespace CovariantDerivative

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- **O'Neill, Proposition 4.44 (1), within a set.** For a torsion-free connection and a map `f`
that is `C²` within `U` at `q`, the mixed covariant derivatives within `U` of the partial
velocities agree: `D_b (df_U a) = D_a (df_U b)` at `q`. -/
lemma pullbackWithin_mfderivWithin_comm (hcov : cov.torsion = 0) {f : E' → M} {U : Set E'}
    {q : E'} (hf : ContMDiffWithinAt 𝓘(ℝ, E') I 2 f U q) (hU : UniqueDiffOn ℝ U)
    (hq : q ∈ closure (interior U)) (hqU : q ∈ U) (a b : E') :
    cov.pullbackWithin 𝓘(ℝ, E') f U
        (fun y ↦ mfderivWithin 𝓘(ℝ, E') I f U y ((fromTangentSpace (𝕜 := ℝ) y).symm a)) q
        ((fromTangentSpace (𝕜 := ℝ) q).symm b) =
      cov.pullbackWithin 𝓘(ℝ, E') f U
        (fun y ↦ mfderivWithin 𝓘(ℝ, E') I f U y ((fromTangentSpace (𝕜 := ℝ) y).symm b)) q
        ((fromTangentSpace (𝕜 := ℝ) q).symm a) := by
  have hp : f q ∈ (chartAt H (f q)).source := mem_chart_source H (f q)
  -- the chart representative and its regularity
  have hg : ContDiffWithinAt ℝ 2 (extChartAt I (f q) ∘ f) U q :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_extChartAt' (n := 2) hp).comp_contMDiffWithinAt q hf)
  have hg' : DifferentiableWithinAt ℝ (fderivWithin ℝ (extChartAt I (f q) ∘ f) U) U q :=
    (hg.fderivWithin_right (m := 1) hU (by norm_num) hqU).differentiableWithinAt one_ne_zero
  have hsymm : IsSymmSndFDerivWithinAt ℝ (extChartAt I (f q) ∘ f) U q :=
    hg.isSymmSndFDerivWithinAt (by simp) hU hq hqU
  -- near `q` within `U`, `f` is differentiable within `U` and maps into the chart at `f q`
  obtain ⟨O, hO, hqO, hfO⟩ := hf.contMDiffOn' (m := 1) (by norm_num) (by simp)
  have hnear : ∀ᶠ y in 𝓝[U] q, y ∈ U ∧ MDifferentiableWithinAt 𝓘(ℝ, E') I f U y ∧
      f y ∈ (chartAt H (f q)).source := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hqO),
      hf.continuousWithinAt.preimage_mem_nhdsWithin
        ((chartAt H (f q)).open_source.mem_nhds hp)] with y hyU hyO hy
    have hyw : ContMDiffWithinAt 𝓘(ℝ, E') I 1 f (U ∩ O) y :=
      (hfO y ⟨mem_insert_of_mem q hyU, hyO⟩).mono
        (inter_subset_inter_left O (subset_insert q U))
    exact ⟨hyU, ((contMDiffWithinAt_inter (hO.mem_nhds hyO)).1 hyw).mdifferentiableWithinAt
      one_ne_zero, hy⟩
  -- the chart readouts of the partial velocities are partial derivatives of `φ ∘ f`
  have hread {y : E'} (hy : y ∈ U ∧ MDifferentiableWithinAt 𝓘(ℝ, E') I f U y ∧
      f y ∈ (chartAt H (f q)).source) (c : E') :
      (trivializationAt E (TangentSpace I) (f q)).continuousLinearMapAt ℝ (f y)
          (mfderivWithin 𝓘(ℝ, E') I f U y ((fromTangentSpace (𝕜 := ℝ) y).symm c)) =
        fderivWithin ℝ (extChartAt I (f q) ∘ f) U y c :=
    (Bundle.Trivialization.continuousLinearMapAt_trivializationAt_mfderivWithin hy.2.2 hy.2.1
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hU y hy.1)) _).trans
      (DFunLike.congr_fun mvfderivWithin_eq_fderivWithin _)
  have hqnear : q ∈ U ∧ MDifferentiableWithinAt 𝓘(ℝ, E') I f U q ∧
      f q ∈ (chartAt H (f q)).source := ⟨hqU, hf.mdifferentiableWithinAt (by norm_num), hp⟩
  have hd (c d : E') : mvfderivWithin 𝓘(ℝ, E') (fun y ↦
      (trivializationAt E (TangentSpace I) (f q)).continuousLinearMapAt ℝ (f y)
        (mfderivWithin 𝓘(ℝ, E') I f U y ((fromTangentSpace (𝕜 := ℝ) y).symm c))) U q
        ((fromTangentSpace (𝕜 := ℝ) q).symm d) =
      fderivWithin ℝ (fderivWithin ℝ (extChartAt I (f q) ∘ f) U) U q d c := by
    have hev : (fun y ↦ (trivializationAt E (TangentSpace I) (f q)).continuousLinearMapAt ℝ (f y)
        (mfderivWithin 𝓘(ℝ, E') I f U y ((fromTangentSpace (𝕜 := ℝ) y).symm c))) =ᶠ[𝓝[U] q]
          fun y ↦ fderivWithin ℝ (extChartAt I (f q) ∘ f) U y c :=
      hnear.mono fun y hy ↦ hread hy c
    rw [hev.mvfderivWithin_eq (hread hqnear c),
      mvfderivWithin_fderivWithin_apply (hU q hqU) hg' c d]
  rw [cov.pullbackWithin_eq_localConnectionForm, cov.pullbackWithin_eq_localConnectionForm]
  simp only [add_apply, ContinuousLinearMap.comp_apply, hd]
  rw [hsymm b a, cov.localConnectionForm_comm hcov hp]

/-- **O'Neill, Proposition 4.44 (1), on a convex set** with nonempty interior, such as a rectangle
with its corners: `D_b (df_U a) = D_a (df_U b)` at every point of `U`. -/
lemma pullbackWithin_mfderivWithin_comm_of_convex (hcov : cov.torsion = 0) {f : E' → M}
    {U : Set E'} {q : E'} (hf : ContMDiffWithinAt 𝓘(ℝ, E') I 2 f U q) (hU : Convex ℝ U)
    (hU' : (interior U).Nonempty) (hqU : q ∈ U) (a b : E') :
    cov.pullbackWithin 𝓘(ℝ, E') f U
        (fun y ↦ mfderivWithin 𝓘(ℝ, E') I f U y ((fromTangentSpace (𝕜 := ℝ) y).symm a)) q
        ((fromTangentSpace (𝕜 := ℝ) q).symm b) =
      cov.pullbackWithin 𝓘(ℝ, E') f U
        (fun y ↦ mfderivWithin 𝓘(ℝ, E') I f U y ((fromTangentSpace (𝕜 := ℝ) y).symm b)) q
        ((fromTangentSpace (𝕜 := ℝ) q).symm a) :=
  pullbackWithin_mfderivWithin_comm hcov hf (uniqueDiffOn_convex hU hU')
    (by rw [hU.closure_interior_eq_closure_of_nonempty_interior hU']; exact subset_closure hqU)
    hqU a b

end CovariantDerivative
