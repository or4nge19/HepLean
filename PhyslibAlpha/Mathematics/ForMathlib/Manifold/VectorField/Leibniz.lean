/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.BracketRegularity

/-!
# The Jacobi identity for vector fields, without a complete model space

The Lie bracket of vector fields on a manifold of class `minSmoothness 𝕜 2` satisfies the Leibniz
identity `[U, [V, W]] = [[U, V], W] + [V, [U, W]]` at every point where the fields are of class
`minSmoothness 𝕜 2` (`VectorField.leibniz_identity_mlieBracket_apply'`).

## i. Overview

At `x` the bracket is the
model-space bracket of the chart representatives at the centre
(`VectorField.mlieBracket_eq_lieBracketWithin_extChartAt`). Near the centre, chart invariance
identifies the representative of an inner bracket with the model-space bracket of the
representatives (`VectorField.mpullbackWithin_extChartAt_symm_mlieBracket_eventuallyEq`), so the
model-space identity `VectorField.leibniz_identity_lieBracketWithin` at the centre is the identity
at `x`.

**Implementation notes**

`VectorField.leibniz_identity_mlieBracket_apply` assumes a complete model space and a manifold of
class `minSmoothness 𝕜 3`, because it transfers the model-space identity through the invariance of
the bracket under pullback, which inverts a derivative through the analyticity of operator
inversion. Here the transfer is the chart invariance
`VectorField.mfderiv_extChartAt_apply_mlieBracket`, where the transition is inverted by the inverse
chart, so neither assumption is needed. The primed names avoid the declarations they generalize.

## ii. Key results

* `VectorField.leibniz_identity_mlieBracket_apply'`: the Leibniz identity at a point.
* `VectorField.leibniz_identity_mlieBracket'`: the Leibniz identity for `C^n` vector fields.

## iii. Table of contents

- A. The Jacobi identity for vector fields, without a complete model space

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.BracketRegularity`
-/

/-!
## A. The Jacobi identity for vector fields, without a complete model space
-/

public section

open Bundle Set Filter
open scoped ContDiff Manifold Topology

namespace VectorField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (minSmoothness 𝕜 2) M]
  {n : ℕ∞ω}

/-- Near the centre of the chart at `x`, the chart representative of the bracket of two fields
that are `C^1` at `x` is the model-space bracket of their representatives. -/
lemma mpullbackWithin_extChartAt_symm_mlieBracket_eventuallyEq
    {V W : Π p : M, TangentSpace I p} {x : M}
    (hV : ContMDiffAt I I.tangent 1 (fun p ↦ (⟨p, V p⟩ : TangentBundle I M)) x)
    (hW : ContMDiffAt I I.tangent 1 (fun p ↦ (⟨p, W p⟩ : TangentBundle I M)) x) :
    mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (mlieBracket I V W) (range I)
      =ᶠ[𝓝[range I] extChartAt I x x]
        lieBracketWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
          (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I)) (range I) := by
  have hxr : extChartAt I x x ∈ range I := mem_range_self _
  -- the representatives in the chart at `x` stay differentiable near the centre
  have hnear : ∀ U : Π p : M, TangentSpace I p,
      ContMDiffAt I I.tangent 1 (fun p ↦ (⟨p, U p⟩ : TangentBundle I M)) x →
      ∀ᶠ p in 𝓝 x, DifferentiableWithinAt 𝕜
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (range I)) (range I)
        (extChartAt I x p) := by
    intro U hU
    rw [← Filter.eventually_map, map_extChartAt_nhds x]
    have hev := (contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt I x
      hU).eventually (by simp)
    rw [insert_eq_of_mem hxr] at hev
    filter_upwards [hev] with z hz using hz.differentiableWithinAt one_ne_zero
  -- a field that is `C^1` at `x` is `C^1` near `x`, the tangent bundle being `C^1`
  have hV' := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hV
  have hW' := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hW
  have key : ∀ᶠ p in 𝓝 x,
      mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (mlieBracket I V W) (range I)
          (extChartAt I x p) =
        lieBracketWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
          (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I)) (range I)
          (extChartAt I x p) := by
    filter_upwards [hV', hW', hnear V hV, hnear W hW,
      (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with p hVp hWp hVxp hWxp hp
    rw [mpullbackWithin_extChartAt_symm_eq_mfderiv _ (by rwa [extChartAt_source (I := I)])]
    exact mfderiv_extChartAt_apply_mlieBracket V W hp
      ((contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt I p
        hVp).differentiableWithinAt one_ne_zero)
      ((contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt I p
        hWp).differentiableWithinAt one_ne_zero) hVxp hWxp
  have hmap : ∀ᶠ z in map (extChartAt I x) (𝓝 x),
      mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (mlieBracket I V W) (range I) z =
        lieBracketWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
          (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I)) (range I) z :=
    Filter.eventually_map.2 key
  rwa [map_extChartAt_nhds x] at hmap

/-- The **Leibniz identity** (Jacobi identity) for the Lie bracket of vector fields,
`[U, [V, W]] = [[U, V], W] + [V, [U, W]]`, at a point where the fields are `C^n` with
`minSmoothness 𝕜 2 ≤ n`, on a manifold of class `minSmoothness 𝕜 2`. The model space need not be
complete. -/
lemma leibniz_identity_mlieBracket_apply' (hn : minSmoothness 𝕜 2 ≤ n)
    {U V W : Π p : M, TangentSpace I p} {x : M}
    (hU : ContMDiffAt I I.tangent n (fun p ↦ (⟨p, U p⟩ : TangentBundle I M)) x)
    (hV : ContMDiffAt I I.tangent n (fun p ↦ (⟨p, V p⟩ : TangentBundle I M)) x)
    (hW : ContMDiffAt I I.tangent n (fun p ↦ (⟨p, W p⟩ : TangentBundle I M)) x) :
    mlieBracket I U (mlieBracket I V W) x =
      mlieBracket I (mlieBracket I U V) W x + mlieBracket I V (mlieBracket I U W) x := by
  have h1 : (1 : ℕ∞ω) ≤ n := (by norm_num : (1 : ℕ∞ω) ≤ 2).trans (le_minSmoothness.trans hn)
  have hxr : extChartAt I x x ∈ range I := mem_range_self _
  have eUV := mpullbackWithin_extChartAt_symm_mlieBracket_eventuallyEq (hU.of_le h1) (hV.of_le h1)
  have eUW := mpullbackWithin_extChartAt_symm_mlieBracket_eventuallyEq (hU.of_le h1) (hW.of_le h1)
  have eVW := mpullbackWithin_extChartAt_symm_mlieBracket_eventuallyEq (hV.of_le h1) (hW.of_le h1)
  exact (mlieBracket_eq_lieBracketWithin_extChartAt U (mlieBracket I V W) x).trans <|
    (EventuallyEq.rfl.lieBracketWithin_vectorField_eq rfl eVW
      (mpullbackWithin_extChartAt_symm_mlieBracket V W x)).trans <|
    (leibniz_identity_lieBracketWithin (E := E) hn I.uniqueDiffOn
      (I.range_subset_closure_interior hxr) hxr
      (contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt I x hU)
      (contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt I x hV)
      (contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt I x hW)).trans <|
    congrArg₂ (· + ·)
      ((eUV.lieBracketWithin_vectorField_eq (mpullbackWithin_extChartAt_symm_mlieBracket U V x)
        EventuallyEq.rfl rfl).symm.trans
        (mlieBracket_eq_lieBracketWithin_extChartAt (mlieBracket I U V) W x).symm)
      ((EventuallyEq.rfl.lieBracketWithin_vectorField_eq rfl eUW
        (mpullbackWithin_extChartAt_symm_mlieBracket U W x)).symm.trans
        (mlieBracket_eq_lieBracketWithin_extChartAt V (mlieBracket I U W) x).symm)

/-- The **Leibniz identity** (Jacobi identity) for `C^n` vector fields, `minSmoothness 𝕜 2 ≤ n`, on
a manifold of class `minSmoothness 𝕜 2`. The model space need not be complete. -/
lemma leibniz_identity_mlieBracket' (hn : minSmoothness 𝕜 2 ≤ n)
    {U V W : Π p : M, TangentSpace I p}
    (hU : ContMDiff I I.tangent n (fun p ↦ (⟨p, U p⟩ : TangentBundle I M)))
    (hV : ContMDiff I I.tangent n (fun p ↦ (⟨p, V p⟩ : TangentBundle I M)))
    (hW : ContMDiff I I.tangent n (fun p ↦ (⟨p, W p⟩ : TangentBundle I M))) :
    mlieBracket I U (mlieBracket I V W) =
      mlieBracket I (mlieBracket I U V) W + mlieBracket I V (mlieBracket I U W) := by
  ext x
  exact leibniz_identity_mlieBracket_apply' hn (hU x) (hV x) (hW x)

end VectorField
