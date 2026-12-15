/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.Related

/-!
# Regularity of the Lie bracket of vector fields, without a complete model space

`VectorField.mlieBracketWithin I V W s x₀` is defined by transporting the model-space bracket
through `extChartAt I x₀`, so pulling it back along that chart returns the model-space bracket, on
any `C¹` manifold (`VectorField.mpullbackWithin_extChartAt_symm_mlieBracketWithin`).

## i. Overview

Comparing
different charts is the substantial statement: on a manifold of class `minSmoothness 𝕜 2`, the
bracket read in the chart at `x`, at any point of that chart, is the model-space bracket of the
chart representatives (`VectorField.mfderiv_extChartAt_apply_mlieBracket`). Consequently the
bracket of `C^n` vector fields is `C^m` whenever `m + 1 ≤ n`.

* `ContMDiffSection.mlieBracket`: the Lie bracket of two `C^n` vector fields, as a `C^m` vector
  field for `m + 1 ≤ n`.

**Implementation notes**

`ContMDiffWithinAt.mlieBracketWithin_vectorField` compares charts through the invariance of the
bracket under pullback, which inverts the derivative of a `C²` map through the analyticity of
operator inversion, and so assumes a complete model space and a `C^{n+1}` manifold. Here the map is
a chart transition, whose derivative is inverted by the inverse chart: the only analytic input is
the symmetry of the second derivative of the transition, and neither completeness nor more than
class `minSmoothness 𝕜 2` is needed. That class provides the `C¹` structure of the tangent bundle;
over `ℝ` or `ℂ` it is `2`, and `instLEInftyMinSmoothness` lets a `C^∞` manifold supply it.

## ii. Key results

* `VectorField.mfderiv_extChartAt_apply_mlieBracket`: chart invariance of the Lie bracket.
* `VectorField.contMDiffAt_mlieBracket`: the bracket of `C^n` vector fields is `C^m` for
  `m + 1 ≤ n`.
* `contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt`: the chart representative of a
  vector field `C^n` at the centre of the chart is `C^n` there.

## iii. Table of contents

- A. Regularity of the Lie bracket of vector fields, without a complete model space

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
-/

/-!
## A. Regularity of the Lie bracket of vector fields, without a complete model space
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology

section PullbackRegularity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ∞ω}

/-- The chart representative of a vector field that is `C^n` at `x₀` is `C^n` within `range I` at
the centre of the chart at `x₀`. No completeness is needed: at the centre the inverse derivative
of the chart is the tangent trivialization. -/
lemma contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt
    {X : Π y : M, TangentSpace I y} (x₀ : M)
    (hX : ContMDiffAt I I.tangent n (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) x₀) :
    ContDiffWithinAt 𝕜 n
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I))
      (range I) (extChartAt I x₀ x₀) := by
  have hsec : ContMDiffAt I 𝓘(𝕜, E) n
      (fun y ↦ (trivializationAt E (TangentSpace I) x₀ ⟨y, X y⟩).2) x₀ :=
    (contMDiffAt_section_iff (F := E) (E := TangentSpace I) (s := X) x₀).mp hX
  have hiff := contMDiffAt_iff.mp hsec
  have hw : ContDiffWithinAt 𝕜 n
      (fun z ↦ (trivializationAt E (TangentSpace I) x₀
        ⟨(extChartAt I x₀).symm z, X ((extChartAt I x₀).symm z)⟩).2)
      (range I) (extChartAt I x₀ x₀) := by
    simpa [writtenInExtChartAt, Function.comp_def, extChartAt_model_space_eq_id,
      chartAt_self_eq] using hiff.2
  refine hw.congr_of_eventuallyEq_of_mem ?_
    (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀))
  exact ((mpullbackWithin_extChartAt_symm_eqOn I X x₀).eventuallyEq_of_mem
    (extChartAt_target_mem_nhdsWithin x₀))

/-- The chart representative of a `C^n` section of the tangent bundle is `C^n` within `range I`
at the centre of the chart. -/
lemma contDiffWithinAt_mpullbackWithin_extChartAt_symm
    (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (x₀ : M) :
    ContDiffWithinAt 𝕜 n
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (X ·) (range I))
      (range I) (extChartAt I x₀ x₀) :=
  contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt I x₀ (X.contMDiff x₀)

end PullbackRegularity

/-- Over `ℝ` or `ℂ`, `minSmoothness 𝕜 n = n`, which is at most `∞` whenever `n` is. -/
instance instLEInftyMinSmoothness {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {n : ℕ∞ω} [ENat.LEInfty n] : ENat.LEInfty (minSmoothness 𝕜 n) :=
  ⟨minSmoothness_of_isRCLikeNormedField.trans_le ENat.LEInfty.out⟩

namespace VectorField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section ChartRepresentative

variable [IsManifold I 1 M]

/-- At its own centre, the chart pullback of the manifold Lie bracket is the model-space Lie
bracket of the chart pullbacks. -/
lemma mpullbackWithin_extChartAt_symm_mlieBracketWithin (V W : Π y : M, TangentSpace I y)
    (s : Set M) (x₀ : M) :
    mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (mlieBracketWithin I V W s) (range I)
        (extChartAt I x₀ x₀) =
      lieBracketWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm V (range I))
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm W (range I))
        ((extChartAt I x₀).symm ⁻¹' s ∩ range I) (extChartAt I x₀ x₀) := by
  rw [mpullbackWithin_extChartAt_symm_self, mlieBracketWithin_apply,
    mfderiv_extChartAt_self]
  change (ContinuousLinearMap.id 𝕜 E).inverse _ = _
  simp only [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]

/-- At its own centre, the chart pullback of the manifold Lie bracket is the model-space Lie
bracket of the chart pullbacks, within the model range. -/
lemma mpullbackWithin_extChartAt_symm_mlieBracket (V W : Π y : M, TangentSpace I y) (x₀ : M) :
    mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (mlieBracket I V W) (range I)
        (extChartAt I x₀ x₀) =
      lieBracketWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm V (range I))
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm W (range I))
        (range I) (extChartAt I x₀ x₀) := by
  rw [← mlieBracketWithin_univ (I := I) (V := V) (W := W),
    mpullbackWithin_extChartAt_symm_mlieBracketWithin, preimage_univ, univ_inter]

/-- The within-derivative of the inverse chart is the inverse of the chart derivative. -/
lemma inverse_mfderiv_extChartAt {x y : M} (hy : y ∈ (extChartAt I x).source) :
    (mfderiv I 𝓘(𝕜, E) (extChartAt I x) y).inverse =
      mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) (extChartAt I x y) :=
  ContinuousLinearMap.inverse_eq
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hy)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy)

/-- The transition map between two charts differentiates as the derivative of the second chart
after the within-derivative of the inverse of the first. -/
lemma fderivWithin_extChartAt_comp_extChartAt_symm {x y : M} {z : E}
    (hz : z ∈ (extChartAt I y).target)
    (hp : (extChartAt I y).symm z ∈ (chartAt H x).source) :
    fderivWithin 𝕜 (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (range I) z =
      (mfderiv I 𝓘(𝕜, E) (extChartAt I x) ((extChartAt I y).symm z)).comp
        (mfderivWithin 𝓘(𝕜, E) I (extChartAt I y).symm (range I) z) := by
  refine ContinuousLinearMap.ext fun v ↦ (DFunLike.congr_fun (mfderivWithin_eq_fderivWithin
    (f := ⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (s := range I) (x := z)) v).symm.trans ?_
  exact DFunLike.congr_fun (mfderiv_comp_mfderivWithin _ (mdifferentiableAt_extChartAt hp)
    (mdifferentiableWithinAt_extChartAt_symm hz)
    (I.uniqueDiffOn _ (extChartAt_target_subset_range y hz)).uniqueMDiffWithinAt) v

/-- The transition derivative carries the chart representative at `y` to the chart representative
at `x`: the two representatives of one vector field differ by the transition derivative. -/
lemma fderivWithin_extChartAt_comp_extChartAt_symm_apply (V : Π p : M, TangentSpace I p)
    {x y : M} {z : E} (hz : z ∈ (extChartAt I y).target)
    (hp : (extChartAt I y).symm z ∈ (chartAt H x).source) :
    fderivWithin 𝕜 (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (range I) z
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm V (range I) z) =
      mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)
        ((⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) z) := by
  have hps : (extChartAt I y).symm z ∈ (extChartAt I x).source := by
    rwa [extChartAt_source (I := I)]
  have hself : mfderivWithin 𝓘(𝕜, E) I (extChartAt I y).symm (range I) z
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm V (range I) z) =
        V ((extChartAt I y).symm z) :=
    (isInvertible_mfderivWithin_extChartAt_symm hz).self_apply_inverse _
  rw [fderivWithin_extChartAt_comp_extChartAt_symm hz hp, Function.comp_apply,
    mpullbackWithin_extChartAt_symm_eq_mfderiv V hps]
  exact congrArg _ hself

end ChartRepresentative

variable [IsManifold I (minSmoothness 𝕜 2) M]

section ChartInvariance

/-- Chart invariance of the Lie bracket: read in the chart at `x`, the bracket of two vector fields
at any point `y` of that chart is the model-space bracket of the chart representatives. The chart
transition is inverted by the inverse chart, so no completeness of the model space is needed; the
only analytic input is the symmetry of the second derivative of the transition. -/
lemma mfderiv_extChartAt_apply_mlieBracket (V W : Π p : M, TangentSpace I p) {x y : M}
    (hy : y ∈ (chartAt H x).source)
    (hVy : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm V (range I)) (range I) (extChartAt I y y))
    (hWy : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm W (range I)) (range I) (extChartAt I y y))
    (hVx : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)) (range I) (extChartAt I x y))
    (hWx : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I)) (range I) (extChartAt I x y)) :
    mfderiv I 𝓘(𝕜, E) (extChartAt I x) y (mlieBracket I V W y) =
      lieBracketWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I)) (range I)
        (extChartAt I x y) := by
  have hne : (minSmoothness 𝕜 2 : ℕ∞ω) ≠ 0 := by
    intro h
    simpa [h] using (le_minSmoothness : (2 : ℕ∞ω) ≤ minSmoothness 𝕜 2)
  have hz₀ : extChartAt I y y ∈ range I := mem_range_self _
  have htgt : extChartAt I y y ∈ (extChartAt I y).target := mem_extChartAt_target y
  have hinv₀ : (extChartAt I y).symm (extChartAt I y y) = y := extChartAt_to_inv y
  have hy' : (extChartAt I y).symm (extChartAt I y y) ∈ (chartAt H x).source := by rwa [hinv₀]
  have huniq : UniqueDiffWithinAt 𝕜 (range I) (extChartAt I y y) := I.uniqueDiffOn _ hz₀
  -- the chart transition is `C^2` at the centre of the chart at `y`
  have hτ : ContDiffWithinAt 𝕜 (minSmoothness 𝕜 2)
      (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (range I) (extChartAt I y y) := by
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    exact (contMDiffAt_extChartAt' (n := minSmoothness 𝕜 2) hy').comp_contMDiffWithinAt _
      (contMDiffWithinAt_extChartAt_symm_range_self y)
  have hsym : IsSymmSndFDerivWithinAt 𝕜 (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm)
      (range I) (extChartAt I y y) :=
    hτ.isSymmSndFDerivWithinAt le_rfl I.uniqueDiffOn
      (I.range_subset_closure_interior hz₀) hz₀
  have hmain := fderivWithin_apply_lieBracket_of_isSymmSndFDerivWithinAt
    (f := ⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm)
    (V := mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm V (range I))
    (W := mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm W (range I))
    (hτ.of_le le_minSmoothness) hsym I.uniqueDiffOn hz₀ hVy hWy
  -- on a neighbourhood of the centre, the transported representative is the one at `x`
  have hnhds : (extChartAt I y).target ∩ ⇑(extChartAt I y).symm ⁻¹' (chartAt H x).source
      ∈ 𝓝[range I] (extChartAt I y y) :=
    Filter.inter_mem (extChartAt_target_mem_nhdsWithin y)
      (nhdsWithin_le_nhds ((continuousAt_extChartAt_symm y).preimage_mem_nhds
        ((chartAt H x).open_source.mem_nhds hy')))
  have heqV : (fun z ↦ fderivWithin 𝕜 (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (range I) z
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm V (range I) z)) =ᶠ[𝓝[range I]
        (extChartAt I y y)]
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)) ∘
        (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) := by
    filter_upwards [hnhds] with z hz using
      fderivWithin_extChartAt_comp_extChartAt_symm_apply V hz.1 hz.2
  have heqW : (fun z ↦ fderivWithin 𝕜 (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (range I) z
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm W (range I) z)) =ᶠ[𝓝[range I]
        (extChartAt I y y)]
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I)) ∘
        (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) := by
    filter_upwards [hnhds] with z hz using
      fderivWithin_extChartAt_comp_extChartAt_symm_apply W hz.1 hz.2
  rw [heqV.fderivWithin_eq_of_mem hz₀, heqW.fderivWithin_eq_of_mem hz₀] at hmain
  have hτz : (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (extChartAt I y y) =
      extChartAt I x y := by rw [Function.comp_apply, hinv₀]
  have hmaps : MapsTo (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (range I) (range I) :=
    fun _ _ ↦ mem_range_self _
  have hdτ : DifferentiableWithinAt 𝕜 (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (range I)
      (extChartAt I y y) := hτ.differentiableWithinAt hne
  rw [fderivWithin_comp_of_eq _ hVx hdτ hmaps huniq hτz,
    fderivWithin_comp_of_eq _ hWx hdτ hmaps huniq hτz] at hmain
  change fderivWithin 𝕜 (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (range I)
      (extChartAt I y y)
      (lieBracketWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm V (range I))
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm W (range I)) (range I)
        (extChartAt I y y)) =
    fderivWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I))
      (range I) ((⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (extChartAt I y y))
      (fderivWithin 𝕜 (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (range I)
        (extChartAt I y y)
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm V (range I) (extChartAt I y y))) -
    fderivWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      (range I) ((⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (extChartAt I y y))
      (fderivWithin 𝕜 (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (range I)
        (extChartAt I y y)
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm W (range I) (extChartAt I y y))) at hmain
  rw [fderivWithin_extChartAt_comp_extChartAt_symm_apply V htgt hy',
    fderivWithin_extChartAt_comp_extChartAt_symm_apply W htgt hy', hτz] at hmain
  -- the left-hand side is the bracket read in the chart at `x`
  have hchain := fderivWithin_extChartAt_comp_extChartAt_symm (x := x) htgt hy'
  rw [hinv₀] at hchain
  have hbr : mfderiv I 𝓘(𝕜, E) (extChartAt I x) y (mlieBracket I V W y) =
      fderivWithin 𝕜 (⇑(extChartAt I x) ∘ ⇑(extChartAt I y).symm) (range I) (extChartAt I y y)
        (lieBracketWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm V (range I))
          (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm W (range I)) (range I)
          (extChartAt I y y)) := by
    rw [hchain, ← mlieBracketWithin_univ, mlieBracketWithin_apply, preimage_univ, univ_inter,
      inverse_mfderiv_extChartAt (mem_extChartAt_source y)]
    rfl
  rw [hbr, hmain]
  rfl

end ChartInvariance

section Smoothness

variable {m n : ℕ∞ω}

/-- The Lie bracket of `C^n` vector fields is `C^m` for `m + 1 ≤ n`, on a manifold of class
`minSmoothness 𝕜 2` with any model space. The bracket at `x` is read in the chart at `x`
(`mfderiv_extChartAt_apply_mlieBracket`), so the fields are only differentiated near `x`: the
hypotheses are eventual along `𝓝 x`, and global fields pass `Filter.Eventually.of_forall`. -/
lemma contMDiffAt_mlieBracket {V W : Π p : M, TangentSpace I p} (hmn : m + 1 ≤ n) (x : M)
    (hV : ∀ᶠ p in 𝓝 x, ContMDiffAt I I.tangent n (fun q ↦ (⟨q, V q⟩ : TangentBundle I M)) p)
    (hW : ∀ᶠ p in 𝓝 x, ContMDiffAt I I.tangent n (fun q ↦ (⟨q, W q⟩ : TangentBundle I M)) p) :
    ContMDiffAt I I.tangent m (fun p ↦ (⟨p, mlieBracket I V W p⟩ : TangentBundle I M)) x := by
  have hn1 : (1 : ℕ∞ω) ≤ n := le_add_self.trans hmn
  have hn0 : n ≠ 0 := fun h ↦ by simp [h] at hn1
  have hxr : extChartAt I x x ∈ range I := mem_range_self _
  have hVx := _root_.contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt I x
    hV.self_of_nhds
  have hWx := _root_.contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt I x
    hW.self_of_nhds
  -- the chart representatives stay `C^1` at nearby points of the same chart
  have hnear : ∀ U : Π p : M, TangentSpace I p,
      ContDiffWithinAt 𝕜 n (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (range I))
        (range I) (extChartAt I x x) →
      ∀ᶠ p in 𝓝 x, DifferentiableWithinAt 𝕜
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (range I)) (range I)
        (extChartAt I x p) := by
    intro U hU
    rw [← Filter.eventually_map, map_extChartAt_nhds x]
    have hev := (hU.of_le hn1).eventually (by simp)
    rw [insert_eq_of_mem hxr] at hev
    filter_upwards [hev] with z hz using hz.differentiableWithinAt one_ne_zero
  refine contMDiffAt_iff_le_ne_infty.2 fun m₀ hm₀ _ ↦ ?_
  have hm₀n : m₀ + 1 ≤ n := le_trans (by gcongr) hmn
  have hbr : ContDiffWithinAt 𝕜 m₀ (lieBracketWithin 𝕜
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I)) (range I))
      (range I) (extChartAt I x x) :=
    hVx.lieBracketWithin_vectorField hWx I.uniqueDiffOn hm₀n hxr
  have hcomp : ContMDiffAt I 𝓘(𝕜, E) m₀ (lieBracketWithin 𝕜
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I)) (range I) ∘
      ⇑(extChartAt I x)) x :=
    (contMDiffWithinAt_iff_contDiffWithinAt.2 hbr).comp x
      contMDiffAt_extChartAt.contMDiffWithinAt fun p _ ↦ mem_range_self _
  refine (contMDiffAt_section_iff (F := E) (E := TangentSpace I)
    (s := fun p ↦ mlieBracket I V W p) x).2 (hcomp.congr_of_eventuallyEq ?_)
  filter_upwards [hnear V hVx, hnear W hWx, hV, hW,
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with p hVp hWp hVs hWs hp
  have hpb : p ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hp
  have hps : p ∈ (extChartAt I x).source := by rwa [extChartAt_source (I := I)]
  have key := mfderiv_extChartAt_apply_mlieBracket V W hp
    ((_root_.contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt I p
      hVs).differentiableWithinAt hn0)
    ((_root_.contDiffWithinAt_mpullbackWithin_extChartAt_symm_of_contMDiffAt I p
      hWs).differentiableWithinAt hn0) hVp hWp
  rw [Function.comp_apply, ← key, ← mpullbackWithin_extChartAt_symm_eq_mfderiv _ hps,
    _root_.mpullbackWithin_extChartAt_symm_apply I _ hp]
  exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hpb _).symm

variable (I) in
/-- The Lie bracket of two `C^n` sections of the tangent bundle, as a `C^m` section, for
`m + 1 ≤ n`. The model space need not be complete. -/
@[expose]
noncomputable def _root_.ContMDiffSection.mlieBracket (hmn : m + 1 ≤ n)
    (V W : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^m⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun p := VectorField.mlieBracket I (V ·) (W ·) p
  contMDiff_toFun p :=
    contMDiffAt_mlieBracket hmn p (.of_forall fun q ↦ V.contMDiff q)
      (.of_forall fun q ↦ W.contMDiff q)

@[simp]
lemma _root_.ContMDiffSection.mlieBracket_apply (hmn : m + 1 ≤ n)
    (V W : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) (p : M) :
    ContMDiffSection.mlieBracket I hmn V W p =
      VectorField.mlieBracket I (V ·) (W ·) p := rfl

end Smoothness

end VectorField
