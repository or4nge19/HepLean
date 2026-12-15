/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.VectorField
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.Pullback

/-!
# The Lie bracket of related vector fields

A vector field `V` on `M` is *`f`-related* to a vector field `V'` on `M'` when
`mfderiv I I' f y (V y) = V' (f y)` for all `y` (Bourbaki, *Variétés* 8.2.6).

## i. Overview

Related fields have
related brackets: if `V` and `W` are related to `V'` and `W'` near `x`, the tangent map of `f` at
`x` carries `mlieBracket I V W x` to `mlieBracket I' V' W' (f x)`
(`VectorField.mfderiv_apply_mlieBracket_of_related`). In particular fields with values in the
kernel of the tangent map of `f` have their bracket in that kernel
(`VectorField.mfderiv_apply_mlieBracket_eq_zero`); this makes the vertical fields of a bundle a
Lie subalgebra.

**Implementation notes**

Both brackets are read at their own chart centres, so only the `C¹` charts of the two manifolds
enter, and neither completeness of the model spaces nor invertibility of the tangent map of `f` is
needed; `VectorField.mpullback_mlieBracket` is the case of a map with invertible derivative over a
complete model space. Bourbaki (*Variétés* 8.5.6) asks for Banach model spaces, a morphism of class
`C^{r+1}` and fields of class `C^r` related everywhere; here `f` is `C²` at `x` only, and the
fields are differentiable at `x` and at `f x` and related near `x`.

## ii. Key results

* `VectorField.mfderiv_apply_mlieBracket_of_related_of_isSymmSndFDerivWithinAt`: related fields
  have related brackets, for `f` that is `C²` at `x` with a symmetric second derivative in charts.
* `VectorField.mfderiv_apply_mlieBracket_of_related`: the same for `f` of class
  `minSmoothness 𝕜 2` at `x`.
* `VectorField.mfderiv_apply_mlieBracket_eq_zero`: the kernel form.
* `VectorField.mlieBracket_eq_lieBracketWithin_extChartAt`: the bracket at `x₀` is the model-space
  bracket of the chart representatives at the centre.

## iii. Table of contents

- A. The Lie bracket of related vector fields

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques*, 8.2.6 and 8.5.6.
-/

/-!
## A. The Lie bracket of related vector fields
-/

public section

open Bundle Set Filter
open scoped ContDiff Manifold Topology

namespace VectorField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The derivative of a chart is the inverse of the within-derivative of the inverse chart. -/
lemma inverse_mfderivWithin_extChartAt_symm {x y : M} (hy : y ∈ (extChartAt I x).source) :
    (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) (extChartAt I x y)).inverse =
      mfderiv I 𝓘(𝕜, E) (extChartAt I x) y :=
  ContinuousLinearMap.inverse_eq
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy)
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hy)

/-- The chart representative is the chart derivative applied to the field on the chart source. -/
lemma mpullbackWithin_extChartAt_symm_eq_mfderiv (V : Π p : M, TangentSpace I p) {x y : M}
    (hy : y ∈ (extChartAt I x).source) :
    mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I) (extChartAt I x y) =
      mfderiv I 𝓘(𝕜, E) (extChartAt I x) y (V y) := by
  change ((mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I)
      (extChartAt I x y) : E →L[𝕜] E).inverse)
      (V ((extChartAt I x).symm (extChartAt I x y))) = _
  rw [(extChartAt I x).left_inv hy]
  exact congrArg (fun A : E →L[𝕜] E ↦ A (V y)) (inverse_mfderivWithin_extChartAt_symm hy)

/-- At its own centre the chart representative of a vector field is the field itself.

Use with care as it abuses the defeq `TangentSpace I x₀ = E`. -/
lemma mpullbackWithin_extChartAt_symm_self (V : Π p : M, TangentSpace I p) (x₀ : M) :
    mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm V (range I) (extChartAt I x₀ x₀) = V x₀ := by
  rw [mpullbackWithin_apply, extChartAt_to_inv]
  exact mfderivWithin_extChartAt_symm_inverse_apply _

/-- The chart derivative at a point of the chart source is the tangent trivialization readout.

Use with care as it abuses the defeq `TangentSpace I y = E`. -/
lemma mfderiv_extChartAt_apply_eq_trivializationAt {x y : M} (hy : y ∈ (chartAt H x).source)
    (v : TangentSpace I y) :
    mfderiv I 𝓘(𝕜, E) (extChartAt I x) y v =
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 y v := by
  have hy' : y ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  have h := mpullbackWithin_extChartAt_symm_eq_mfderiv (I := I) (fun _ => v) hy'
  rw [_root_.mpullbackWithin_extChartAt_symm_apply I (fun _ => v) hy] at h
  exact h.symm

/-- The bracket at `x₀` is the model-space bracket of the chart representatives at the centre.

Use with care as it abuses the defeq `TangentSpace I x₀ = E`. -/
lemma mlieBracket_eq_lieBracketWithin_extChartAt (V W : Π p : M, TangentSpace I p) (x₀ : M) :
    mlieBracket I V W x₀ =
      lieBracketWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm V (range I))
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm W (range I))
        (range I) (extChartAt I x₀ x₀) := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_apply, mfderiv_extChartAt_self]
  change (ContinuousLinearMap.id 𝕜 E).inverse
      (lieBracketWithin 𝕜 _ _ ((extChartAt I x₀).symm ⁻¹' univ ∩ range I)
        (extChartAt I x₀ x₀)) = _
  simp only [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
    preimage_univ, univ_inter]

/-- Related fields have related brackets (Bourbaki, *Variétés* 8.5.6): if `V` and `W` on `M` are
`f`-related to `V'` and `W'` on `M'` near `x`, the tangent map of `f` at `x` carries
`mlieBracket I V W x` to `mlieBracket I' V' W' (f x)`. Here `f` is `C²` at `x`, with a symmetric
second derivative of its chart representative at the chart point of `x`, and the fields are
differentiable in the charts at `x` and at `f x`; neither completeness nor invertibility of the
tangent map of `f` is needed. -/
lemma mfderiv_apply_mlieBracket_of_related_of_isSymmSndFDerivWithinAt {f : M → M'} {x : M}
    (hf : ContMDiffAt I I' 2 f x)
    (hsymm : IsSymmSndFDerivWithinAt 𝕜 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x x))
    {V W : Π p : M, TangentSpace I p} {V' W' : Π p : M', TangentSpace I' p}
    (hV : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)) (range I) (extChartAt I x x))
    (hW : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I)) (range I) (extChartAt I x x))
    (hV' : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E') I' (extChartAt I' (f x)).symm V' (range I')) (range I')
      (extChartAt I' (f x) (f x)))
    (hW' : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E') I' (extChartAt I' (f x)).symm W' (range I')) (range I')
      (extChartAt I' (f x) (f x)))
    (hVV' : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (V y) = V' (f y))
    (hWW' : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (W y) = W' (f y)) :
    mfderiv I I' f x (mlieBracket I V W x) = mlieBracket I' V' W' (f x) := by
  have hτ : ContDiffWithinAt 𝕜 2 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x x) := (contMDiffAt_iff.1 hf).2
  have hc : extChartAt I x x ∈ range I := mem_range_self _
  -- `f` is differentiable near `x`
  have hfd : ∀ᶠ y in 𝓝 x, MDifferentiableAt I I' f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
      (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).mono fun y hy => hy.mdifferentiableAt one_ne_zero
  have hmf : mfderiv I I' f x =
      fderivWithin 𝕜 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x x) :=
    hfd.self_of_nhds.mfderiv
  have hτx : (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (extChartAt I x x) =
      extChartAt I' (f x) (f x) := by
    simp only [Function.comp_apply, (extChartAt I x).left_inv (mem_extChartAt_source x)]
  have hmaps : MapsTo (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I) (range I') :=
    fun _ _ => mem_range_self _
  -- relatedness, transported to the charts
  have hrel : ∀ (U : Π p : M, TangentSpace I p) (U' : Π p : M', TangentSpace I' p),
      (∀ᶠ y in 𝓝 x, mfderiv I I' f y (U y) = U' (f y)) →
      ∀ᶠ z in 𝓝[range I] (extChartAt I x x),
        fderivWithin 𝕜 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I) z
          (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (range I) z) =
        mpullbackWithin 𝓘(𝕜, E') I' (extChartAt I' (f x)).symm U' (range I')
          ((extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) z) := by
    intro U U' hUU'
    have hS : {y | MDifferentiableAt I I' f y ∧ mfderiv I I' f y (U y) = U' (f y) ∧
        f y ∈ (chartAt H' (f x)).source} ∈ 𝓝 x := by
      filter_upwards [hfd, hUU', hf.continuousAt.preimage_mem_nhds
        ((chartAt H' (f x)).open_source.mem_nhds (mem_chart_source H' (f x)))] with y h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hS' : {y | MDifferentiableAt I I' f y ∧ mfderiv I I' f y (U y) = U' (f y) ∧
        f y ∈ (chartAt H' (f x)).source} ∈ 𝓝 ((extChartAt I x).symm (extChartAt I x x)) := by
      rw [extChartAt_to_inv]; exact hS
    have hnhds : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
        {y | MDifferentiableAt I I' f y ∧ mfderiv I I' f y (U y) = U' (f y) ∧
          f y ∈ (chartAt H' (f x)).source} ∈ 𝓝[range I] (extChartAt I x x) :=
      Filter.inter_mem (extChartAt_target_mem_nhdsWithin x)
        (nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds hS'))
    filter_upwards [hnhds] with z hz
    obtain ⟨hz, hyd, hyU, hys⟩ := hz
    have hys' : f ((extChartAt I x).symm z) ∈ (extChartAt I' (f x)).source := by
      rwa [extChartAt_source]
    have huniq : UniqueMDiffWithinAt 𝓘(𝕜, E) (range I) z :=
      (I.uniqueDiffOn _ (extChartAt_target_subset_range x hz)).uniqueMDiffWithinAt
    have hchain : fderivWithin 𝕜 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I) z =
        (mfderiv I' 𝓘(𝕜, E') (extChartAt I' (f x)) (f ((extChartAt I x).symm z))).comp
          ((mfderiv I I' f ((extChartAt I x).symm z)).comp
            (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) z)) := by
      refine ContinuousLinearMap.ext fun v ↦ (DFunLike.congr_fun (mfderivWithin_eq_fderivWithin
        (f := extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (s := range I) (x := z))
        v).symm.trans ?_
      rw [mfderiv_comp_mfderivWithin z (mdifferentiableAt_extChartAt hys)
          (hyd.comp_mdifferentiableWithinAt z (mdifferentiableWithinAt_extChartAt_symm hz)) huniq,
        mfderiv_comp_mfderivWithin z hyd (mdifferentiableWithinAt_extChartAt_symm hz) huniq]
      rfl
    have hself : mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) z
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (range I) z) =
          U ((extChartAt I x).symm z) :=
      (isInvertible_mfderivWithin_extChartAt_symm hz).self_apply_inverse _
    rw [hchain]
    show mfderiv I' 𝓘(𝕜, E') (extChartAt I' (f x)) (f ((extChartAt I x).symm z))
      (mfderiv I I' f ((extChartAt I x).symm z)
        (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) z
          (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (range I) z))) = _
    rw [hself, hyU]
    exact (mpullbackWithin_extChartAt_symm_eq_mfderiv U' hys').symm
  have hL : fderivWithin 𝕜 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x x) (mlieBracket I V W x) =
      fderivWithin 𝕜 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x x)
        (lieBracketWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
          (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I))
          (range I) (extChartAt I x x)) :=
    congrArg _ (mlieBracket_eq_lieBracketWithin_extChartAt V W x)
  refine (DFunLike.congr_fun hmf (mlieBracket I V W x)).trans (hL.trans ?_)
  rw [mlieBracket_eq_lieBracketWithin_extChartAt V' W' (f x)]
  exact (fderivWithin_apply_lieBracketWithin_related_of_isSymmSndFDerivWithinAt hτ hsymm
    I.uniqueDiffOn hc hmaps hV hW (by rw [hτx]; exact hV') (by rw [hτx]; exact hW')
    (hrel V V' hVV') (hrel W W' hWW')).trans (by rw [hτx])

/-- Related fields have related brackets (Bourbaki, *Variétés* 8.5.6), for `f` of class `C^n` at
`x` with `minSmoothness 𝕜 2 ≤ n`, whose chart representative then has a symmetric second
derivative on the model range. The fields are differentiable in the charts at `x` and at `f x`;
neither completeness nor invertibility of the tangent map of `f` is needed. -/
lemma mfderiv_apply_mlieBracket_of_related {n : ℕ∞ω} {f : M → M'} {x : M}
    (hf : ContMDiffAt I I' n f x) (hn : minSmoothness 𝕜 2 ≤ n)
    {V W : Π p : M, TangentSpace I p} {V' W' : Π p : M', TangentSpace I' p}
    (hV : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)) (range I) (extChartAt I x x))
    (hW : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I)) (range I) (extChartAt I x x))
    (hV' : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E') I' (extChartAt I' (f x)).symm V' (range I')) (range I')
      (extChartAt I' (f x) (f x)))
    (hW' : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E') I' (extChartAt I' (f x)).symm W' (range I')) (range I')
      (extChartAt I' (f x) (f x)))
    (hVV' : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (V y) = V' (f y))
    (hWW' : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (W y) = W' (f y)) :
    mfderiv I I' f x (mlieBracket I V W x) = mlieBracket I' V' W' (f x) :=
  mfderiv_apply_mlieBracket_of_related_of_isSymmSndFDerivWithinAt
    (hf.of_le (le_minSmoothness.trans hn))
    ((contMDiffAt_iff.1 hf).2.isSymmSndFDerivWithinAt hn I.uniqueDiffOn
      (I.range_subset_closure_interior (mem_range_self _)) (mem_range_self _))
    hV hW hV' hW' hVV' hWW'

/-- Fields killed by the tangent map of `f` near `x` have their bracket at `x` killed by it: the
case `V' = W' = 0` of `mfderiv_apply_mlieBracket_of_related`. -/
lemma mfderiv_apply_mlieBracket_eq_zero {n : ℕ∞ω} {f : M → M'} {x : M}
    (hf : ContMDiffAt I I' n f x) (hn : minSmoothness 𝕜 2 ≤ n)
    {V W : Π p : M, TangentSpace I p}
    (hV : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)) (range I) (extChartAt I x x))
    (hW : DifferentiableWithinAt 𝕜
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I)) (range I) (extChartAt I x x))
    (hVf : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (V y) = 0)
    (hWf : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (W y) = 0) :
    mfderiv I I' f x (mlieBracket I V W x) = 0 := by
  have h0 : mpullbackWithin 𝓘(𝕜, E') I' (extChartAt I' (f x)).symm
      (0 : Π p : M', TangentSpace I' p) (range I') = 0 := by
    funext z
    simp [mpullbackWithin_apply]
  have h := mfderiv_apply_mlieBracket_of_related hf hn (V' := 0) (W' := 0) hV hW
    (by rw [h0]; exact differentiableWithinAt_const 0)
    (by rw [h0]; exact differentiableWithinAt_const 0) hVf hWf
  rw [h, mlieBracket_zero_left]
  rfl

/-- Related fields have related brackets, for vector fields differentiable at `x` and at `f x`. -/
lemma mfderiv_apply_mlieBracket_of_related_of_mdifferentiableAt
    {n : ℕ∞ω} {f : M → M'} {x : M}
    (hf : ContMDiffAt I I' n f x) (hn : minSmoothness 𝕜 2 ≤ n)
    {V W : Π p : M, TangentSpace I p} {V' W' : Π p : M', TangentSpace I' p}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hV' : MDiffAt (T% V') (f x)) (hW' : MDiffAt (T% W') (f x))
    (hVV' : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (V y) = V' (f y))
    (hWW' : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (W y) = W' (f y)) :
    mfderiv I I' f x (mlieBracket I V W x) = mlieBracket I' V' W' (f x) :=
  mfderiv_apply_mlieBracket_of_related hf hn
    (hV.differentiableWithinAt_mpullbackWithin_vectorField I)
    (hW.differentiableWithinAt_mpullbackWithin_vectorField I)
    (hV'.differentiableWithinAt_mpullbackWithin_vectorField I')
    (hW'.differentiableWithinAt_mpullbackWithin_vectorField I') hVV' hWW'

/-- Differentiable vector fields killed by the tangent map of `f` near `x` have their bracket at `x`
killed by it. -/
lemma mfderiv_apply_mlieBracket_eq_zero_of_mdifferentiableAt
    {n : ℕ∞ω} {f : M → M'} {x : M}
    (hf : ContMDiffAt I I' n f x) (hn : minSmoothness 𝕜 2 ≤ n)
    {V W : Π p : M, TangentSpace I p}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hVf : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (V y) = 0)
    (hWf : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (W y) = 0) :
    mfderiv I I' f x (mlieBracket I V W x) = 0 :=
  mfderiv_apply_mlieBracket_eq_zero hf hn
    (hV.differentiableWithinAt_mpullbackWithin_vectorField I)
    (hW.differentiableWithinAt_mpullbackWithin_vectorField I) hVf hWf

end VectorField
