/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Covariance
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# Regularity of local isometries

A `C²` map `F` that pulls a field of forms `h` back to a field of forms `g`,
`g(a, b) = h_F(DF a, DF b)`, between spaces of the same finite dimension, with `g` nondegenerate,
satisfies the **transformation law of the Christoffel symbols**
`D²F(a, b) = DF (Γ_g(a, b)) - Γ_h(DF a, DF b)` (Kobayashi–Nomizu I, Proposition III.7.2, for the
chart `F`). Differentiating the pullback once and combining the three cyclic permutations, as in
the Koszul formula, gives it. Only `h` is differentiated: the derivative of `g` comes from the
pullback, and `D²F` is symmetric because `F` is twice differentiable. Equal dimension makes `DF`
onto, so the law determines `D²F` and not only its `DF`-tangential part.

## i. Overview

The right side is one derivative smoother than `F` and the metrics allow, so the law bootstraps:
a `C²` local isometry between `C^n` metrics is `C^(n + 1)`, and between `C^∞` metrics it is
`C^∞`, at every interior point of the source and with no condition on the boundary of the target.
In particular a `C²` local isometry of `C²` metrics is `C³`, the regularity asked by the naturality
of curvature
(`CovariantDerivative.IsPseudoLeviCivitaConnection.mfderiv_curvatureTensor_of_isometry`), which
therefore holds for `C²` local isometries.

**Implementation notes**

This is the differentiable step, at every finite order and in every signature, of the regularity
theorems of Myers–Steenrod (Kobayashi–Nomizu I, Theorem IV.3.10) and Calabi–Hartman, which start
from distance-preserving maps of Riemannian manifolds. Equal dimension cannot be dropped: the
curve `t ↦ (t, t², 0)` is isometric into `ℝ³` with the flat form `u₁v₁ + u₂v₃ + u₃v₂` and
violates the law (`IsometryRegularityTest.nullCurve_falsifies_finrank`). The law is stated with
`fderiv`, so the statements here concern interior points of the source. At corners,
`PseudoRiemannian.IsLocalIsometryAt.fderivWithin_fderivWithin_apply` in
`IsometryRigidity` gives the transformation law with both derivatives taken within `range I`.

## ii. Key results

* `ContinuousLinearMap.IsInvertible.surjective_of_apply_eq_apply`,
  `ContinuousLinearMap.IsInvertible.isInvertible_of_apply_eq_apply`: a nondegenerate pullback
  `A = D^* B` of equal dimension makes `D` onto and `B` nondegenerate.
* `ContDiffAt.christoffel`: the Christoffel symbols of a `C^(n + 1)` form are `C^n` at a
  nondegenerate point.
* `PseudoRiemannian.fderiv_fderiv_apply_eq_christoffel`: the **transformation law of the
  Christoffel symbols** for a twice differentiable map pulling `h` back to `g`.
* `PseudoRiemannian.contDiffAt_of_eventually_fderiv_fderiv_eq`,
  `PseudoRiemannian.contDiffAt_succ_of_eventually_apply_eq`: the bootstrap, a `C²` solution of the
  law is as regular as the symbols allow, and a `C²` map pulling a `C^n` form back to a `C^n` form
  is `C^(n + 1)`.
* `PseudoRiemannian.eventually_metricInChart_apply_eq`: near an interior point the metric in the
  chart at `x` is the pullback of the metric in the chart at `f x` by the chart representative.
* `PseudoRiemannian.fderiv_fderiv_writtenInExtChartAt_eq_christoffel`: the law in charts,
  `D²F = DF Γ_M - Γ_N(DF, DF)` with the Christoffel symbols of `metricInChart`.
* `PseudoRiemannian.contMDiffAt_succ_of_isometry`, `PseudoRiemannian.contMDiffAt_three_of_isometry`,
  `PseudoRiemannian.contMDiffAt_infty_of_isometry`: a `C²` local isometry of `C^n` metrics is
  `C^(n + 1)`, of `C²` metrics `C³`, of `C^∞` metrics `C^∞`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.mfderiv_curvatureTensor_of_isometry_of_two`,
  `IsPseudoLeviCivitaConnection.einsteinTensor_add_smul_eq_iff_of_isometry_of_two`,
  `PseudoRiemannian.satisfiesEinstein_mpullbackBilin_iff_of_two`: naturality of the curvature
  and of the Einstein tensor, and invariance of Einstein's equation, under `C²` local isometries.

## iii. Table of contents

- A. Pullbacks of nondegenerate forms
- B. The transformation law of the Christoffel symbols
- C. Local isometries in charts
- D. Naturality under `C²` local isometries
- E. The isometry group

## iv. References

* Shoshichi Kobayashi, Katsumi Nomizu, *Foundations of Differential Geometry*, Volume I,
  Interscience (1963), Proposition III.7.2 and Theorem IV.3.10.
* Eugenio Calabi, Philip Hartman, *On the smoothness of isometries*, Duke Math. J. 37 (1970),
  741–750.
-/

public section

open ContinuousLinearMap Filter Module Set
open scoped ContDiff Topology Manifold

/-!
## A. Pullbacks of nondegenerate forms
-/

section Pullback

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {A : V →L[ℝ] V →L[ℝ] ℝ} {B : W →L[ℝ] W →L[ℝ] ℝ} {D : V →L[ℝ] W}

/-- If a nondegenerate form is the pullback `B (D ·, D ·)` along `D` between spaces of the same
dimension, then `D` is onto. -/
lemma ContinuousLinearMap.IsInvertible.surjective_of_apply_eq_apply (hA : A.IsInvertible)
    (hAB : ∀ a b, A a b = B (D a) (D b)) (hdim : finrank ℝ V = finrank ℝ W) :
    Function.Surjective D :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := D.toLinearMap)).1 <|
    (injective_iff_map_eq_zero D).2 fun a ha ↦ hA.injective (ext fun b ↦ by simp [hAB, ha])

/-- If a nondegenerate form is the pullback `B (D ·, D ·)` along `D` between spaces of the same
dimension, then `B` is nondegenerate. -/
lemma ContinuousLinearMap.IsInvertible.isInvertible_of_apply_eq_apply (hA : A.IsInvertible)
    (hAB : ∀ a b, A a b = B (D a) (D b)) (hdim : finrank ℝ V = finrank ℝ W) :
    B.IsInvertible := by
  refine PseudoRiemannian.isInvertible_of_nondegenerate fun w hw ↦ ?_
  obtain ⟨a, rfl⟩ := hA.surjective_of_apply_eq_apply hAB hdim w
  have ha : A a = A 0 := ext fun b ↦ by simp [hAB, hw]
  rw [hA.injective ha, map_zero]

end Pullback

namespace PseudoRiemannian

/-!
## B. The transformation law of the Christoffel symbols
-/

section VectorSpace

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {g : V → V →L[ℝ] V →L[ℝ] ℝ} {h : W → W →L[ℝ] W →L[ℝ] ℝ} {F : V → W} {z : V}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The derivative of a pulled-back form: `∂_c (F^* h)(a, b) = (∂_{DF c} h)(DF a, DF b) +
h(D²F(c, a), DF b) + h(DF a, D²F(c, b))`, for `F` twice differentiable at `z`. -/
lemma fderiv_apply_eq_of_eventually_apply_eq (hF : DifferentiableAt ℝ F z)
    (hF' : DifferentiableAt ℝ (fderiv ℝ F) z) (hh : DifferentiableAt ℝ h (F z))
    (hpull : ∀ᶠ y in 𝓝 z, ∀ a b, g y a b = h (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (c a b : V) :
    fderiv ℝ g z c a b =
      fderiv ℝ h (F z) (fderiv ℝ F z c) (fderiv ℝ F z a) (fderiv ℝ F z b) +
        h (F z) (fderiv ℝ (fderiv ℝ F) z c a) (fderiv ℝ F z b) +
        h (F z) (fderiv ℝ F z a) (fderiv ℝ (fderiv ℝ F) z c b) := by
  obtain ⟨G, hG⟩ : ∃ G : V → V →L[ℝ] V →L[ℝ] ℝ,
      G = fun y ↦ ((compL ℝ V W ℝ).flip (fderiv ℝ F y)).comp ((h (F y)).comp (fderiv ℝ F y)) :=
    ⟨_, rfl⟩
  have hGapp (y a b : V) : G y a b = h (F y) (fderiv ℝ F y a) (fderiv ℝ F y b) := by
    simp [hG]
  have hgG : g =ᶠ[𝓝 z] G := hpull.mono fun y hy ↦ ext fun a ↦ ext fun b ↦ by rw [hy, hGapp]
  have hGd : DifferentiableAt ℝ G z := by
    rw [hG]
    exact ((compL ℝ V W ℝ).flip.differentiableAt.comp z hF').clm_comp
      ((hh.comp z hF).clm_comp hF')
  have h1 := (DifferentiableAt.comp (g := h) z hh hF).hasFDerivAt
  have h2 (a : V) := hF'.hasFDerivAt.clm_apply (hasFDerivAt_const a z)
  have hfun : (fun y ↦ G y a b) = fun y ↦ (h ∘ F) y (fderiv ℝ F y a) (fderiv ℝ F y b) :=
    funext fun y ↦ hGapp y a b
  rw [hgG.fderiv_eq, fderiv_apply₂ hGd, hfun, ((h1.clm_apply (h2 a)).clm_apply (h2 b)).fderiv]
  simp only [fderiv_comp (g := h) z hh hF, add_apply, comp_apply, flip_apply, comp_zero,
    zero_add, Function.comp_apply]
  ring

/-- The **transformation law of the Christoffel symbols** (Kobayashi–Nomizu I, Proposition
III.7.2, for the chart `F`): if `F`, twice differentiable at `z`, pulls `h` back to `g` near `z`,
`g` is nondegenerate at `z` and the dimensions agree, then
`D²F(a, b) = DF (Γ_g(a, b)) - Γ_h(DF a, DF b)`. -/
lemma fderiv_fderiv_apply_eq_christoffel (hF : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ F y)
    (hF' : DifferentiableAt ℝ (fderiv ℝ F) z) (hh : DifferentiableAt ℝ h (F z))
    (hs : ∀ a b, h (F z) a b = h (F z) b a)
    (hpull : ∀ᶠ y in 𝓝 z, ∀ a b, g y a b = h (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (hg : (g z).IsInvertible) (hdim : finrank ℝ V = finrank ℝ W) (a b : V) :
    fderiv ℝ (fderiv ℝ F) z a b =
      fderiv ℝ F z (christoffel g z a b) -
        christoffel h (F z) (fderiv ℝ F z a) (fderiv ℝ F z b) := by
  have hdG := fderiv_apply_eq_of_eventually_apply_eq hF.self_of_nhds hF' hh hpull
  have hsym (u v : V) : fderiv ℝ (fderiv ℝ F) z u v = fderiv ℝ (fderiv ℝ F) z v u :=
    second_derivative_symmetric_of_eventually (hF.mono fun y hy ↦ hy.hasFDerivAt)
      hF'.hasFDerivAt u v
  have hsurj := hg.surjective_of_apply_eq_apply hpull.self_of_nhds hdim
  have hhi := hg.isInvertible_of_apply_eq_apply hpull.self_of_nhds hdim
  have hkey (c : V) : h (F z) (fderiv ℝ F z (christoffel g z a b) -
      christoffel h (F z) (fderiv ℝ F z a) (fderiv ℝ F z b) - fderiv ℝ (fderiv ℝ F) z a b)
        (fderiv ℝ F z c) = 0 := by
    rw [map_sub, map_sub, sub_apply, sub_apply, ← hpull.self_of_nhds, apply_christoffel hg,
      apply_christoffel hhi, hdG, hdG, hdG, hsym b a, hsym c a, hsym c b, hs (fderiv ℝ F z b)]
    ring
  refine (sub_eq_zero.mp (hhi.injective (ext fun w ↦ ?_))).symm
  obtain ⟨c, rfl⟩ := hsurj w
  rw [hkey c, map_zero, zero_apply]

omit [FiniteDimensional ℝ W] in
/-- Bootstrap of the transformation law: if `D²F = DF Γ - Γ'(DF, DF)` near `z`, for `F` of
class `C²` near `z` and `Γ`, `Γ'` of class `C^m` at `z` and `F z`, then `F` is `C^(m + 2)` at
`z`: the right side is as regular as `DF` and the symbols. -/
lemma contDiffAt_of_eventually_fderiv_fderiv_eq {m : ℕ} {Γ : V → V →L[ℝ] V →L[ℝ] V}
    {Γ' : W → W →L[ℝ] W →L[ℝ] W} (hΓ : ContDiffAt ℝ m Γ z) (hΓ' : ContDiffAt ℝ m Γ' (F z))
    (hF : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 F y)
    (hlaw : ∀ᶠ y in 𝓝 z, ∀ a b, fderiv ℝ (fderiv ℝ F) y a b =
      fderiv ℝ F y (Γ y a b) - Γ' (F y) (fderiv ℝ F y a) (fderiv ℝ F y b)) :
    ContDiffAt ℝ ((m + 1 : ℕ) + 1) F z := by
  induction m with
  | zero => exact hF.self_of_nhds.of_le (by norm_num)
  | succ m ih =>
    have hFm := ih (hΓ.of_le (by exact_mod_cast m.le_succ))
      (hΓ'.of_le (by exact_mod_cast m.le_succ))
    have hDF := hFm.fderiv_right (m := (m + 1 : ℕ)) le_rfl
    have hD2 : ContDiffAt ℝ (m + 1 : ℕ) (fderiv ℝ (fderiv ℝ F)) z := by
      rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
      intro a
      rw [contDiffWithinAt_clm_apply]
      intro b
      rw [contDiffWithinAt_univ]
      refine ContDiffAt.congr_of_eventuallyEq ?_ (hlaw.mono fun y hy ↦ hy a b)
      exact (hDF.clm_apply ((hΓ.clm_apply contDiffAt_const).clm_apply contDiffAt_const)).sub
        (((hΓ'.comp z (hFm.of_le le_self_add)).clm_apply
          (hDF.clm_apply contDiffAt_const)).clm_apply (hDF.clm_apply contDiffAt_const))
    have hDF2 : ContDiffAt ℝ ((m + 1 : ℕ) + 1) (fderiv ℝ F) z :=
      contDiffAt_succ_iff_hasFDerivAt.2 ⟨fderiv ℝ (fderiv ℝ F), ⟨_, hF.mono fun y hy ↦
        (hy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp),
          fun y hy ↦ hy.hasFDerivAt⟩, hD2⟩
    rw [← Nat.cast_succ] at hDF2
    exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨fderiv ℝ F, ⟨_, hF.mono fun y hy ↦
      hy.differentiableAt (by simp), fun y hy ↦ hy.hasFDerivAt⟩, hDF2⟩

/-- The bootstrap: a `C²` map `F` that pulls a `C^n` form `h`, symmetric near `F z`, back to
a `C^n` form `g` nondegenerate at `z`, between spaces of the same dimension, is `C^(n + 1)` at
`z`. By the transformation law, `D²F = DF Γ_g - Γ_h(DF, DF)` near `z`, and the right side is as
regular as `DF` and the Christoffel symbols. -/
lemma contDiffAt_succ_of_eventually_apply_eq {n : ℕ} (hg : ContDiffAt ℝ n g z)
    (hgz : (g z).IsInvertible) (hh : ContDiffAt ℝ n h (F z))
    (hs : ∀ᶠ w in 𝓝 (F z), ∀ a b, h w a b = h w b a) (hF : ContDiffAt ℝ 2 F z)
    (hpull : ∀ᶠ y in 𝓝 z, ∀ a b, g y a b = h (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (hdim : finrank ℝ V = finrank ℝ W) : ContDiffAt ℝ (n + 1) F z := by
  obtain _ | _ | m := n
  · exact hF.of_le (by norm_num)
  · exact hF.of_le (by norm_num)
  have hg' : ContDiffAt ℝ (m + 1 + 1) g z := by exact_mod_cast hg
  have hh' : ContDiffAt ℝ (m + 1 + 1) h (F z) := by exact_mod_cast hh
  have hF2 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 F y := hF.eventually (by simp)
  have hgi : ∀ᶠ y in 𝓝 z, (g y).IsInvertible :=
    hg.continuousAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hgz)
  have hhd : ∀ᶠ w in 𝓝 (F z), DifferentiableAt ℝ h w :=
    (hh'.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by simp)
  have hlaw : ∀ᶠ y in 𝓝 z, ∀ a b, fderiv ℝ (fderiv ℝ F) y a b =
      fderiv ℝ F y (christoffel g y a b) -
        christoffel h (F y) (fderiv ℝ F y a) (fderiv ℝ F y b) := by
    filter_upwards [hF2, hpull.eventually_nhds, hgi, hF.continuousAt.tendsto.eventually hhd,
      hF.continuousAt.tendsto.eventually hs] with y h1 h2 h3 h4 h5 a b
    exact fderiv_fderiv_apply_eq_christoffel
      ((h1.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
      ((h1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)) h4 (h5 ·) h2 h3 hdim
      a b
  exact contDiffAt_of_eventually_fderiv_fderiv_eq (m := m + 1)
    (by exact_mod_cast hg'.christoffel hgz)
    (by exact_mod_cast hh'.christoffel (hgz.isInvertible_of_apply_eq_apply hpull.self_of_nhds hdim))
    hF2 hlaw

end VectorSpace

/-!
## C. Local isometries in charts
-/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [instM : ∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [instN : ∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  {f : M → N} {x : M}

/-- The metric in charts pulls back: near an interior point `x` where `f` is differentiable
and isometric, the metric in the chart at `x` is the pullback of the metric in the chart at `f x`
by the derivative of `f` written in these charts. -/
lemma eventually_metricInChart_apply_eq [IsManifold I 1 M] [IsManifold J 1 N]
    (hx : I.IsInteriorPoint x) (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt I J f y)
    (hiso : ∀ᶠ y in 𝓝 x, IsIsometricAt I J f y) :
    ∀ᶠ z in 𝓝 (extChartAt I x x), ∀ a b, metricInChart I x z a b =
      metricInChart J (f x) (writtenInExtChartAt I J x f z)
        (fderiv ℝ (writtenInExtChartAt I J x f) z a)
        (fderiv ℝ (writtenInExtChartAt I J x f) z b) := by
  rw [← nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hx), ← map_extChartAt_nhds,
    eventually_map]
  filter_upwards [chart_source_mem_nhds H x,
    hf.self_of_nhds.continuousAt.preimage_mem_nhds (chart_source_mem_nhds H' (f x)), hf, hiso,
    (continuousAt_extChartAt x).preimage_mem_nhds (isOpen_interior.mem_nhds hx)]
    with y hy hfy hdy hisoy hint a b
  have hy' : y ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  have hW : writtenInExtChartAt I J x f (extChartAt I x y) = extChartAt J (f x) (f y) := by
    simp only [writtenInExtChartAt, Function.comp_apply, (extChartAt I x).left_inv hy']
  have hD (v : E) : (trivializationAt E' (TangentSpace J) (f x)).continuousLinearMapAt ℝ (f y)
      (mfderiv I J f y ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)) =
        fderiv ℝ (writtenInExtChartAt I J x f) (extChartAt I x y) v :=
    (DFunLike.congr_fun (inTangentCoordinates_mfderiv_eq_fderivWithin hy hfy hdy) v).trans
      (by rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint)])
  rw [metricInChart_apply hy, ← hisoy, inner_eq_metricInChart hfy, hW, hD, hD]

/-- A map that is differentiable at an interior point `x` and isometric near `x`, between
manifolds of the same dimension, sends `x` to an interior point. -/
lemma isInteriorPoint_of_isometry [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hx : I.IsInteriorPoint x) (hf : MDifferentiableAt I J f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, IsIsometricAt I J f y) :
    J.IsInteriorPoint (f x) :=
  hf.isInteriorPoint_of_surjective_mfderiv
    (CovariantDerivative.IsPseudoLeviCivitaConnection.eventually_isInvertible_mfderiv hdim
      hiso).self_of_nhds.surjective hx

/-- The **transformation law of the Christoffel symbols** in charts: for `f` of class `C²` at an
interior point `x` and isometric near `x`, between manifolds of the same dimension, with `F` the
chart representative of `f` at `x`, `D²F(a, b) = DF (Γ_M(a, b)) - Γ_N(DF a, DF b)` with the
Christoffel symbols of `metricInChart`. The metric of `M` needs no regularity. -/
lemma fderiv_fderiv_writtenInExtChartAt_eq_christoffel [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [IsManifold I 2 M] [IsManifold J 2 N]
    [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
    (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I J 2 f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, IsIsometricAt I J f y) (a b : E) :
    fderiv ℝ (fderiv ℝ (writtenInExtChartAt I J x f)) (extChartAt I x x) a b =
      fderiv ℝ (writtenInExtChartAt I J x f) (extChartAt I x x)
          (christoffel (metricInChart I x) (extChartAt I x x) a b) -
        christoffel (metricInChart J (f x)) (extChartAt J (f x) (f x))
          (fderiv ℝ (writtenInExtChartAt I J x f) (extChartAt I x x) a)
          (fderiv ℝ (writtenInExtChartAt I J x f) (extChartAt I x x) b) := by
  have : IsManifold J (1 + 1) N := by norm_num; infer_instance
  have hd : ∀ᶠ y in 𝓝 x, MDifferentiableAt I J f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hf).mono
      fun _ hy ↦ hy.mdifferentiableAt two_ne_zero
  have hW : writtenInExtChartAt I J x f (extChartAt I x x) = extChartAt J (f x) (f x) := by
    simp [writtenInExtChartAt]
  have hT : (extChartAt J (f x)).target ∈ 𝓝 (writtenInExtChartAt I J x f (extChartAt I x x)) := by
    rw [hW, ← nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint
      (isInteriorPoint_of_isometry hx hd.self_of_nhds hdim hiso))]
    exact extChartAt_target_mem_nhdsWithin (f x)
  have hF : ContDiffAt ℝ 2 (writtenInExtChartAt I J x f) (extChartAt I x x) :=
    (contMDiffAt_iff.1 hf).2.contDiffAt (range_mem_nhds_isInteriorPoint hx)
  rw [← hW]
  exact fderiv_fderiv_apply_eq_christoffel
    ((hF.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    (((contDiffOn_metricInChart (n := 1) (f x)).differentiableOn one_ne_zero).differentiableAt hT)
    (metricInChart_comm (mem_of_mem_nhds hT)) (eventually_metricInChart_apply_eq hx hd hiso)
    (isInvertible_metricInChart (mem_extChartAt_target x)) hdim a b

/-- A `C²` local isometry of `C^n` metrics is `C^(n + 1)`: at an interior point `x` of the
source, a map of class `C²` at `x` and isometric near `x`, between manifolds of the same
dimension, is `C^(n + 1)` at `x`. -/
lemma contMDiffAt_succ_of_isometry [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {n : ℕ}
    [IsManifold I 1 M] [IsManifold J 1 N] [IsManifold I (n + 1) M] [IsManifold J (n + 1) N]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)]
    [IsContMDiffPseudoRiemannianBundle J n E' (TangentSpace J : N → Type _)]
    (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I J 2 f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, IsIsometricAt I J f y) :
    ContMDiffAt I J (n + 1) f x := by
  obtain _ | n := n
  · exact hf.of_le (by norm_num)
  have h2 : (2 : ℕ∞ω) ≤ (n + 1 : ℕ) + 1 := by exact_mod_cast (by omega : 2 ≤ n + 1 + 1)
  have : IsManifold I 2 M := .of_le h2
  have : IsManifold J 2 N := .of_le h2
  have hd : ∀ᶠ y in 𝓝 x, MDifferentiableAt I J f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hf).mono
      fun _ hy ↦ hy.mdifferentiableAt two_ne_zero
  have hW : writtenInExtChartAt I J x f (extChartAt I x x) = extChartAt J (f x) (f x) := by
    simp [writtenInExtChartAt]
  have hT : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) := by
    rw [← nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hx)]
    exact extChartAt_target_mem_nhdsWithin x
  have hT' : (extChartAt J (f x)).target ∈ 𝓝 (writtenInExtChartAt I J x f (extChartAt I x x)) := by
    rw [hW, ← nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint
      (isInteriorPoint_of_isometry hx hd.self_of_nhds hdim hiso))]
    exact extChartAt_target_mem_nhdsWithin (f x)
  rw [contMDiffAt_iff] at hf ⊢
  refine ⟨hf.1, (contDiffAt_succ_of_eventually_apply_eq (n := n + 1)
    ((contDiffOn_metricInChart x).contDiffAt hT)
    (isInvertible_metricInChart (mem_extChartAt_target x))
    ((contDiffOn_metricInChart (f x)).contDiffAt hT') ?_
    (hf.2.contDiffAt (range_mem_nhds_isInteriorPoint hx))
    (eventually_metricInChart_apply_eq hx hd hiso) hdim).contDiffWithinAt⟩
  filter_upwards [hT'] with w hw a b
  exact metricInChart_comm hw a b

/-- A `C²` local isometry of `C²` metrics is `C³` at every interior point of the source: the
regularity that the covariance theorems take. -/
lemma contMDiffAt_three_of_isometry [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [IsManifold I 3 M] [IsManifold J 3 N]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    [IsContMDiffPseudoRiemannianBundle J 2 E' (TangentSpace J : N → Type _)]
    (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I J 2 f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, IsIsometricAt I J f y) :
    ContMDiffAt I J 3 f x := by
  have : IsManifold I ((2 : ℕ) + 1) M := by norm_num; infer_instance
  have : IsManifold J ((2 : ℕ) + 1) N := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (2 : ℕ) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle J (2 : ℕ) E' (TangentSpace J : N → Type _) := by
    norm_num; infer_instance
  have h := contMDiffAt_succ_of_isometry (n := 2) hx hf hdim hiso
  norm_num at h
  exact h

/-- A `C²` local isometry of smooth metrics is smooth at every interior point of the
source. -/
lemma contMDiffAt_infty_of_isometry [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    [IsContMDiffPseudoRiemannianBundle J ∞ E' (TangentSpace J : N → Type _)]
    (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I J 2 f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, IsIsometricAt I J f y) :
    ContMDiffAt I J ∞ f x :=
  contMDiffAt_infty.2 fun n ↦
    have : ENat.LEInfty ((n : ℕ∞ω) + 1) := ⟨mod_cast le_top⟩
    (contMDiffAt_succ_of_isometry hx hf hdim hiso).of_le le_self_add

end Manifold

end PseudoRiemannian

/-!
## D. Naturality under `C²` local isometries
-/

section Covariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [instM : ∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J 3 N]
  [instN : ∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [IsContMDiffPseudoRiemannianBundle J 2 E' (TangentSpace J : N → Type _)]
  {f : M → N} {x : M}

namespace CovariantDerivative

namespace IsPseudoLeviCivitaConnection

open PseudoRiemannian

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)}
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative covN 1]

/-- Curvature is natural under `C²` local isometries of `C²` metrics, at interior points:
`df (R(u, v) w) = R'(df u, df v)(df w)`. A corollary of `mfderiv_curvatureTensor_of_isometry` via
`contMDiffAt_three_of_isometry`. -/
lemma mfderiv_curvatureTensor_of_isometry_of_two (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I J 2 f x) (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, IsIsometricAt I J f y)
    (u v w : TangentSpace I x) :
    mfderiv I J f x (cov.curvatureTensor x u v w) =
      covN.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
        (mfderiv I J f x w) :=
  hcov.mfderiv_curvatureTensor_of_isometry hcovN (contMDiffAt_three_of_isometry hx hf hdim hiso)
    hdim hiso u v w

/-- Einstein's equation is invariant at a point under `C²` local isometries of `C²` metrics:
`G + Λ g = κ f^* T` holds at an interior point `x` iff `G + Λ g = κ T` holds at `f x`. A corollary
of `einsteinTensor_add_smul_eq_iff_of_isometry` via `contMDiffAt_three_of_isometry`. -/
lemma einsteinTensor_add_smul_eq_iff_of_isometry_of_two (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I J 2 f x) (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, IsIsometricAt I J f y) {Λ κ : ℝ}
    {T : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ} :
    cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • mpullbackBilin I J f T x ↔
      covN.einsteinTensor (f x) + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace J (f x) →L[ℝ] TangentSpace J (f x) →L[ℝ] ℝ) = κ • T (f x) :=
  hcov.einsteinTensor_add_smul_eq_iff_of_isometry hcovN
    (contMDiffAt_three_of_isometry hx hf hdim hiso) hdim hiso

end IsPseudoLeviCivitaConnection

end CovariantDerivative

namespace PseudoRiemannian

open CovariantDerivative

/-- Solutions of Einstein's equation pull back along `C²` local isometries of `C²` metrics, on a
manifold without boundary: `G + Λ g = κ T` on `N` gives `G + Λ g = κ f^* T` on `M`. A corollary
of `PseudoRiemannian.satisfiesEinstein_mpullbackBilin` via `contMDiffAt_three_of_isometry`. -/
lemma satisfiesEinstein_mpullbackBilin_of_two [BoundarylessManifold I M]
    (hf : ContMDiff I J 2 f) (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ x, IsIsometricAt I J f x) {Λ κ : ℝ}
    {T : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ}
    (h : PseudoRiemannian.SatisfiesEinstein J N Λ κ T) :
    PseudoRiemannian.SatisfiesEinstein I M Λ κ (mpullbackBilin I J f T) :=
  satisfiesEinstein_mpullbackBilin (fun x ↦ contMDiffAt_three_of_isometry
    BoundarylessManifold.isInteriorPoint (hf x) hdim (.of_forall hiso)) hdim hiso h

/-- Einstein's equation is invariant under surjective `C²` local isometries of `C²` metrics, on
a manifold without boundary: `G + Λ g = κ f^* T` holds on `M` iff `G + Λ g = κ T` holds on `N`.
A corollary of `PseudoRiemannian.satisfiesEinstein_mpullbackBilin_iff` via
`contMDiffAt_three_of_isometry`. -/
lemma satisfiesEinstein_mpullbackBilin_iff_of_two [BoundarylessManifold I M]
    (hf : ContMDiff I J 2 f) (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ x, IsIsometricAt I J f x)
    (hsurj : Function.Surjective f) {Λ κ : ℝ}
    {T : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ} :
    PseudoRiemannian.SatisfiesEinstein I M Λ κ (mpullbackBilin I J f T) ↔
      PseudoRiemannian.SatisfiesEinstein J N Λ κ T :=
  satisfiesEinstein_mpullbackBilin_iff (fun x ↦ contMDiffAt_three_of_isometry
    BoundarylessManifold.isInteriorPoint (hf x) hdim (.of_forall hiso)) hdim hiso hsurj

end PseudoRiemannian

end Covariance

/-!
## E. The isometry group
-/

section IsometryGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] {k : ℕ∞} [IsManifold I 1 M]
  [IsManifold I (k + 1) M] [IsContMDiffPseudoRiemannianBundle I k E (TangentSpace I : M → Type _)]

namespace Diffeomorph.IsIsometry

open PseudoRiemannian

/-- Regularity is free for isometries: a `C²` isometry of a manifold without boundary whose
metric is `C^k` is `C^(k + 1)`, by the transformation law of the Christoffel symbols
(`PseudoRiemannian.contMDiffAt_succ_of_isometry`). -/
lemma contMDiff_succ {Φ : M ≃ₘ^2⟮I, I⟯ M} (hΦ : Φ.IsIsometry) : ContMDiff I I (k + 1) Φ := by
  intro x
  have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hiso : ∀ᶠ y in 𝓝 x, IsIsometricAt I I Φ y := .of_forall hΦ
  rcases eq_or_ne k ⊤ with rfl | hk
  · have he : (((⊤ : ℕ∞) : ℕ∞ω) + 1) = ∞ := by
      rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
    have : IsManifold I ∞ M := .of_le (n := ((⊤ : ℕ∞) : ℕ∞ω) + 1) le_self_add
    exact (contMDiffAt_infty_of_isometry hx Φ.contMDiffAt rfl hiso).of_le he.le
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 hk
    have hm : (((m : ℕ∞)) : ℕ∞ω) = (m : ℕ∞ω) := rfl
    have : IsManifold I ((m : ℕ) + 1) M := by rw [← hm]; infer_instance
    have : IsContMDiffPseudoRiemannianBundle I (m : ℕ) E (TangentSpace I : M → Type _) := by
      rw [← hm]; infer_instance
    rw [hm]
    exact contMDiffAt_succ_of_isometry (n := m) hx Φ.contMDiffAt rfl hiso

/-- A `C²` isometry of a manifold without boundary whose metric is `C^k` is a `C^(k + 1)`
isometry, with the same underlying map. -/
lemma exists_coe_eq {Φ : M ≃ₘ^2⟮I, I⟯ M} (hΦ : Φ.IsIsometry) :
    ∃ Ψ : M ≃ₘ^(k + 1)⟮I, I⟯ M, (Ψ : M → M) = Φ ∧ Ψ.IsIsometry :=
  ⟨⟨Φ.toEquiv, hΦ.contMDiff_succ, (hΦ.symm (by norm_num)).contMDiff_succ⟩, rfl, hΦ⟩

end Diffeomorph.IsIsometry

namespace PseudoRiemannian

/-- **The isometry group does not depend on the regularity** (the bootstrap as a group statement):
for a `C^k` metric on a manifold without boundary and `2 ≤ m ≤ k + 1`, every `C^m` isometry is a
`C^(k + 1)` one, so forgetting regularity maps `I(M)` of class `k + 1` onto `I(M)` of class `m`.
Beats O'Neill and the competitors (`C^∞` isometries of `C^∞` metrics only) by allowing `C²`
isometries of `C^k` metrics in every signature. -/
lemma isometryGroup_eq {m : ℕ∞ω} (hm : 2 ≤ m) (hmk : m ≤ k + 1) :
    (isometryGroup I M (k + 1)).map (Diffeomorph.ofLEHom hmk) = isometryGroup I M m := by
  have hm0 : m ≠ 0 := (lt_of_lt_of_le (by norm_num) hm).ne'
  have hk0 : (k : ℕ∞ω) + 1 ≠ 0 := (lt_of_lt_of_le hm0.bot_lt hmk).ne'
  ext Φ
  rw [Subgroup.mem_map, mem_isometryGroup_iff hm0]
  constructor
  · rintro ⟨Ψ, hΨ, rfl⟩
    exact ((mem_isometryGroup_iff hk0).1 hΨ).ofLE hmk
  · intro hΦ
    obtain ⟨Ψ, hΨΦ, hΨ⟩ := (hΦ.ofLE hm).exists_coe_eq (k := k)
    exact ⟨Ψ, (mem_isometryGroup_iff hk0).2 hΨ, Diffeomorph.coeFn_injective hΨΦ⟩

end PseudoRiemannian

end IsometryGroup
