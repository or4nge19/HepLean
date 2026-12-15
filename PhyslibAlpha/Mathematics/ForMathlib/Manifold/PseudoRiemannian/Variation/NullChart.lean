/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Exponential
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.IndexForm

/-!
# Second variation of signed squared speed

Fix a curve parameter and vary the point `X` and velocity `Y` with respect to `r`.

## i. Overview

Metric
compatibility gives the first derivative of `g(X)(Y,Y)` as twice the pairing of `DᵣY` with `Y`.
When these data come from a variation, commuting its derivatives gives a curvature term
and the covariant derivative along the curve of the variation acceleration.

## ii. Key results

* `PseudoRiemannian.hasDerivAt_deriv_sq_speed` computes this derivative for a strong metric
  on a real normed space. The mixed derivatives enter as the two derivatives of `Y`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.indexFormIntegrand_eq_metricInChart`
  identifies the first two terms of the half second derivative at interior chart points.
  The sign follows from the skew symmetry of curvature in the metric pairing.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.hasDerivAt_sq_speed_of_variation` gives
  both speed derivatives in terms of covariant derivatives and the index density. It uses
  the two one-sided longitudinal derivatives of the prescribed transverse fields.

## iii. Table of contents

- A. Second variation of signed squared speed

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Exponential`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.IndexForm`
-/

/-!
## A. Second variation of signed squared speed
-/

public section

open Bundle ContinuousLinearMap Filter Set NormedSpace
open scoped Topology ContDiff Manifold

namespace PseudoRiemannian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}

/-- The derivative of the Christoffel symbols of a form symmetric near `x` is symmetric in its
last two arguments. -/
lemma fderiv_christoffel_comm (hs : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = g y v u) (h u v : V) :
    fderiv ℝ (christoffel g) x h u v = fderiv ℝ (christoffel g) x h v u := by
  by_cases hd : DifferentiableAt ℝ (christoffel g) x
  · have he : (fun y ↦ christoffel g y u v) =ᶠ[𝓝 x] fun y ↦ christoffel g y v u := by
      filter_upwards [hs.eventually_nhds] with y hy using christoffel_comm hy u v
    rw [fderiv_apply₂ hd, fderiv_apply₂ hd, he.fderiv_eq]
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- **The second variation in coordinates, the curvature step.** With `Γ = christoffel g x` and
`Γ₁ = fderiv (christoffel g) x`, the coordinate form `a' + Γ₁(v)(v, T) + Γ(a, T) + Γ(v, v') +
Γ(v, v' + Γ(v, T))` of `D_r D_r ∂_t x` exceeds the coordinate covariant derivative
`a' + Γ₁(T)(v, v) + Γ(v', v) + Γ(v, v') + Γ(T, a + Γ(v, v))` of the acceleration along `T` by the
curvature `R(v, T) v` in coordinates, where `g` is symmetric near `x`. -/
lemma christoffel_secondVariation_eq (hs : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = g y v u)
    (T v v' a a' : V) :
    a' + fderiv ℝ (christoffel g) x v v T + christoffel g x a T + christoffel g x v v' +
        christoffel g x v (v' + christoffel g x v T) =
      (fderiv ℝ (christoffel g) x v T v - fderiv ℝ (christoffel g) x T v v +
          christoffel g x v (christoffel g x T v) - christoffel g x T (christoffel g x v v)) +
        (a' + fderiv ℝ (christoffel g) x T v v + christoffel g x v' v + christoffel g x v v' +
          christoffel g x T (a + christoffel g x v v)) := by
  have hΓ := christoffel_comm hs
  simp only [map_add, hΓ a T, hΓ v' v, hΓ T v, fderiv_christoffel_comm hs v v T]
  abel

section Variation

variable {X Y : ℝ → V} {v y : V} {r : ℝ}

/-- First variation of signed squared speed. Here `X` records the point and `Y` the velocity
as functions of the variation parameter, with the curve parameter fixed. -/
lemma hasDerivAt_sq_speed (hs : ∀ᶠ p in 𝓝 (X r), ∀ u v, g p u v = g p v u)
    (hx : (g (X r)).IsInvertible) (hg : DifferentiableAt ℝ g (X r))
    (hX : HasDerivAt X v r) (hY : HasDerivAt Y y r) :
    HasDerivAt (fun s ↦ g (X s) (Y s) (Y s))
      (2 * g (X r) (y + christoffel g (X r) v (Y r)) (Y r)) r := by
  have h := hasDerivAt_apply_apply_christoffel hg hs hx hX hY hY
  rw [hs.self_of_nhds (Y r) (y + christoffel g (X r) v (Y r)), ← two_mul] at h
  exact h

/-- Pointwise second variation of the signed squared speed. The curve velocity `Y` and the
point `X` need only have second derivatives in the variation parameter. When the derivatives
of `Y` are the corresponding mixed derivatives, the last term pairs the covariant derivative
of the variation acceleration with the velocity. -/
lemma hasDerivAt_deriv_sq_speed {X₁ Y₁ : ℝ → V} {a a' : V}
    (hs : ∀ᶠ p in 𝓝 (X r), ∀ u v, g p u v = g p v u)
    (hx : (g (X r)).IsInvertible) (hg : ContDiffAt ℝ 2 g (X r))
    (hX : ∀ᶠ s in 𝓝 r, HasDerivAt X (X₁ s) s) (hY : ∀ᶠ s in 𝓝 r, HasDerivAt Y (Y₁ s) s)
    (hX₁ : HasDerivAt X₁ a r) (hY₁ : HasDerivAt Y₁ a' r) :
    let x := X r
    let T := Y r
    let v := X₁ r
    let w := Y₁ r
    let Γ := christoffel g x
    let D := w + Γ T v
    let A := a + Γ v v
    let A' := a' + fderiv ℝ (christoffel g) x T v v + Γ w v + Γ v w
    HasDerivAt (deriv (fun s ↦ g (X s) (Y s) (Y s)))
      (2 * (g x D D + g x (riemannInChartLM g x T v v) T + g x (A' + Γ T A) T)) r := by
  have : CompleteSpace V :=
    (completeSpace_congr (e := hx.choose.toLinearEquiv.toEquiv)
      hx.choose.isUniformEmbedding).mpr inferInstance
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := toNormedAddCommGroup
  let : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := toNormedSpace
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := toNormedAddCommGroup
  let : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := toNormedSpace
  have hXr : HasDerivAt X (X₁ r) r := hX.self_of_nhds
  have hYr : HasDerivAt Y (Y₁ r) r := hY.self_of_nhds
  have hG := hg.differentiableAt two_ne_zero
  have hΓ : DifferentiableAt ℝ (christoffel g) (X r) :=
    (ContDiffAt.christoffel (n := 1) (hg.of_le (by norm_num)) hx).differentiableAt one_ne_zero
  let W := fun s ↦ Y₁ s + christoffel g (X s) (X₁ s) (Y s)
  have he : deriv (fun s ↦ g (X s) (Y s) (Y s)) =ᶠ[𝓝 r]
      fun s ↦ 2 * g (X s) (W s) (Y s) := by
    have hi : ∀ᶠ p in 𝓝 (X r), (g p).IsInvertible :=
      hG.continuousAt.eventually hx.eventually_nhds
    filter_upwards [hX, hY, hXr.continuousAt.eventually hs.eventually_nhds,
      hXr.continuousAt.eventually hi, hXr.continuousAt.eventually (hg.eventually (by simp))]
      with s hsX hsY hsym hinv hgs
    exact (hasDerivAt_sq_speed hsym hinv (hgs.differentiableAt two_ne_zero) hsX hsY).deriv
  have hΓ' : HasDerivAt (fun s ↦ christoffel g (X s))
      (fderiv ℝ (christoffel g) (X r) (X₁ r)) r := hΓ.hasFDerivAt.comp_hasDerivAt r hXr
  have hW := hY₁.add ((hΓ'.clm_apply hX₁).clm_apply hYr)
  rw [add_apply, ← add_assoc, ← add_assoc] at hW
  have h := (hasDerivAt_apply_apply_christoffel hG hs hx hXr hW hYr).const_mul 2
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  refine h.congr_deriv ?_
  rw [Pi.add_apply, christoffel_secondVariation_eq hs]
  simp only [riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk, map_add, add_apply,
    map_sub, sub_apply, christoffel_comm hs (X₁ r) (Y r)]
  ring

end Variation

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian PseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {x₀ x : M}

/-- The coordinate Riemann tensor at an interior chart point. Only this point must be
interior, even when the model has corners. -/
lemma continuousLinearMapAt_curvatureTensor_of_mem_interior
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hcov : cov.IsPseudoLeviCivitaConnection) (hx : x ∈ (chartAt H x₀).source)
    (hz : extChartAt I x₀ x ∈ interior (extChartAt I x₀).target) (u v w : E) :
    let e := trivializationAt E (TangentSpace I) x₀
    e.continuousLinearMapAt ℝ x
      (cov.curvatureTensor x (e.symmL ℝ x u) (e.symmL ℝ x v) (e.symmL ℝ x w)) =
        riemannInChartLM (metricInChart I x₀) (extChartAt I x₀ x) v w u := by
  have he : cov.connectionCoeff x₀ =ᶠ[𝓝 (extChartAt I x₀ x)]
      christoffel (metricInChart I x₀) := by
    filter_upwards [isOpen_interior.mem_nhds hz] with y hy using
      hcov.connectionCoeff_eq_christoffel_of_mem_interior hy
  have hi := (extChartAt I x₀).left_inv (x := x) (by rwa [extChartAt_source])
  have h := cov.continuousLinearMapAt_curvatureTensor_fderivWithin (interior_subset hz)
    (by rw [hi]; simpa using hx) u v w
  rw [hi, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz),
    he.fderiv_eq, he.self_of_nhds] at h
  exact h

/-- The curvature contribution to the second variation in a chart is minus the tidal
pairing. This fixes the sign independently of the metric signature. -/
lemma metricInChart_riemannInChartLM_eq_neg_inner_tidalMap
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : cov.IsPseudoLeviCivitaConnection) (hx : x ∈ (chartAt H x₀).source)
    (hz : extChartAt I x₀ x ∈ interior (extChartAt I x₀).target) (T V : TangentSpace I x) :
    let g := metricInChart I x₀
    let z := extChartAt I x₀ x
    let e := (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x
    g z (riemannInChartLM g z (e T) (e V) (e V)) (e T) =
      -pseudoInner ℝ (cov.tidalMap x T V) V := by
  have hxT : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  dsimp only
  rw [← hcov.continuousLinearMapAt_curvatureTensor_of_mem_interior hx hz,
    Trivialization.symmL_continuousLinearMapAt _ hxT,
    Trivialization.symmL_continuousLinearMapAt _ hxT, ← inner_eq_metricInChart hx,
    hcov.isPseudoMetricCompatible.inner_curvatureTensor, real_pseudoInner_comm V]
  rfl

section Index

variable {γ : ℝ → M} {s : Set ℝ} {t : ℝ} {V : ∀ u, TangentSpace I (γ u)}

omit [T2Space M] [ContMDiffCovariantDerivative cov 1]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I] in
/-- Read the covariant derivative along a curve within an arbitrary parameter set.
In particular the formula uses the one-sided derivative at either endpoint. -/
lemma continuousLinearMapAt_covDerivWithin_eq_christoffel
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hcov : cov.IsPseudoLeviCivitaConnection) (hx : γ t ∈ (chartAt H x₀).source)
    (hz : extChartAt I x₀ (γ t) ∈ interior (extChartAt I x₀).target)
    (hu : UniqueDiffWithinAt ℝ s t)
    (hV : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨γ u, V u⟩ : TangentBundle I M)) s t) :
    let e := trivializationAt E (TangentSpace I) x₀
    let T := e.continuousLinearMapAt ℝ (γ t) (velocityWithin I γ s t).2
    let v := fun u ↦ e.continuousLinearMapAt ℝ (γ u) (V u)
    e.continuousLinearMapAt ℝ (γ t) (cov.covDerivWithin γ s V t) =
      derivWithin v s t + christoffel (metricInChart I x₀) (extChartAt I x₀ (γ t)) T (v t) := by
  have hxT : γ t ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have h := cov.continuousLinearMapAt_pullbackWithin_eq_connectionCoeff hx hxT
    hu.uniqueMDiffWithinAt hV ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
  rw [← covDerivWithin_def, mvfderivWithin_eq_fderivWithin, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    hcov.connectionCoeff_eq_christoffel_of_mem_interior hz] at h
  exact h

/-- Coordinate expression of the diagonal index density along any differentiable field.
The curvature term uses the library's Riemann tensor with the last two slots interchanged
inside the metric pairing. -/
lemma indexFormIntegrand_eq_metricInChart
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : cov.IsPseudoLeviCivitaConnection) (hx : γ t ∈ (chartAt H x₀).source)
    (hz : extChartAt I x₀ (γ t) ∈ interior (extChartAt I x₀).target)
    (hu : UniqueDiffWithinAt ℝ s t)
    (hV : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨γ u, V u⟩ : TangentBundle I M)) s t) :
    let g := metricInChart I x₀
    let z := extChartAt I x₀ (γ t)
    let e := trivializationAt E (TangentSpace I) x₀
    let T := e.continuousLinearMapAt ℝ (γ t) (velocityWithin I γ s t).2
    let v := fun u ↦ e.continuousLinearMapAt ℝ (γ u) (V u)
    let D := derivWithin v s t + christoffel g z T (v t)
    cov.indexFormIntegrand γ s V V t =
      g z D D + g z (riemannInChartLM g z T (v t) (v t)) T := by
  dsimp only [indexFormIntegrand]
  rw [inner_eq_metricInChart hx, hcov.continuousLinearMapAt_covDerivWithin_eq_christoffel
    hx hz hu hV, sub_eq_add_neg]
  exact congrArg (_ + ·) (hcov.metricInChart_riemannInChartLM_eq_neg_inner_tidalMap hx hz
    (velocityWithin I γ s t).2 (V t)).symm

end Index

end CovariantDerivative.IsPseudoLeviCivitaConnection

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {x v a : ℝ → E} {s : Set ℝ} {t : ℝ}

/-- The two derivatives of signed squared speed for a prescribed variation in a chart.
`Z` pairs position and longitudinal velocity, and `U` is its transverse derivative.
Only the prescribed fields need a longitudinal derivative, possibly one-sided. -/
lemma hasDerivAt_sq_speed_of_variation
    (hs : ∀ᶠ p in 𝓝 (x t), ∀ u v, g p u v = g p v u)
    (hi : (g (x t)).IsInvertible) (hg : ContDiffAt ℝ 2 g (x t))
    (hu : UniqueDiffWithinAt ℝ s t)
    (hx : DifferentiableWithinAt ℝ x s t) (hv : DifferentiableWithinAt ℝ v s t)
    (ha : DifferentiableWithinAt ℝ a s t) {Z U : ℝ → E × E}
    (hZ : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt Z (U r) r)
    (hz : Z 0 = (x t, derivWithin x s t)) (hv₀ : U 0 = (v t, derivWithin v s t))
    (hU : let w := fun u ↦ a u - christoffel g (x u) (v u) (v u)
          HasDerivAt U (w t, derivWithin w s t) 0) :
    let T := derivWithin x s t
    let D := derivWithin v s t + christoffel g (x t) T (v t)
    let B := derivWithin a s t + christoffel g (x t) T (a t)
    let f := fun r ↦ g (Z r).1 (Z r).2 (Z r).2
    HasDerivAt f (2 * g (x t) D T) 0 ∧ HasDerivAt (deriv f)
      (2 * (g (x t) D D + g (x t) (riemannInChartLM g (x t) T (v t) (v t)) T +
        g (x t) B T)) 0 := by
  have : CompleteSpace E :=
    (completeSpace_congr (e := hi.choose.toLinearEquiv.toEquiv)
      hi.choose.isUniformEmbedding).mpr inferInstance
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := toNormedSpace
  let T := derivWithin x s t
  let v' := derivWithin v s t
  let Γ := christoffel g
  let w := fun u ↦ a u - Γ (x u) (v u) (v u)
  have hΓ : DifferentiableAt ℝ Γ (x t) :=
    (ContDiffAt.christoffel (n := 1) (hg.of_le (by norm_num)) hi).differentiableAt one_ne_zero
  have hw : derivWithin w s t + fderiv ℝ Γ (x t) T (v t) (v t) + Γ (x t) v' (v t) +
      Γ (x t) (v t) v' = derivWithin a s t := by
    have hc := (hΓ.hasFDerivAt.comp_hasDerivWithinAt t hx.hasDerivWithinAt).clm_apply
      hv.hasDerivWithinAt
    have hd := (ha.hasDerivWithinAt.sub (hc.clm_apply hv.hasDerivWithinAt)).derivWithin hu
    simp only [Function.comp_apply, add_apply] at hd
    have hd' : derivWithin w s t = _ := hd
    rw [hd']
    unfold T v'
    abel
  have hX : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun u ↦ (Z u).1) (U r).1 r :=
    hZ.mono fun r h ↦ (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r h
  have hY : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun u ↦ (Z u).2) (U r).2 r :=
    hZ.mono fun r h ↦ (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt r h
  have hX₁ : HasDerivAt (fun r ↦ (U r).1) (w t) 0 :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hU
  have hY₁ : HasDerivAt (fun r ↦ (U r).2) (derivWithin w s t) 0 :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hU
  have he : (Z 0).1 = x t := congrArg Prod.fst hz
  have hs' : ∀ᶠ p in 𝓝 (Z 0).1, ∀ u v, g p u v = g p v u := by rw [he]; exact hs
  have hi' : (g (Z 0).1).IsInvertible := by rw [he]; exact hi
  have hg' : ContDiffAt ℝ 2 g (Z 0).1 := by rw [he]; exact hg
  constructor
  · have h := hasDerivAt_sq_speed hs' hi' (hg'.differentiableAt two_ne_zero)
      hX.self_of_nhds hY.self_of_nhds
    simp only [hz, hv₀, christoffel_comm hs (v t) (derivWithin x s t)] at h
    exact h
  · have h := hasDerivAt_deriv_sq_speed hs' hi' hg' hX hY hX₁ hY₁
    have hw₀ : w t + Γ (x t) (v t) (v t) = a t := sub_add_cancel _ _
    dsimp only at h
    unfold T v' Γ at hw
    unfold Γ at hw₀
    simp only [hz, hv₀, hw, hw₀] at h
    exact h

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian PseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {p : M}
  {γ : ℝ → M} {s : Set ℝ} {t : ℝ} {V A : ∀ u, TangentSpace I (γ u)}

/-- The second variation of signed squared speed is twice the diagonal index density
plus twice the pairing of the covariant derivative of the variation acceleration with
the velocity. This is a pointwise identity even when the central curve is not geodesic. -/
lemma hasDerivAt_sq_speed_of_variation
    (hcov : cov.IsPseudoLeviCivitaConnection) (hp : γ t ∈ (chartAt H p).source)
    (hz : extChartAt I p (γ t) ∈ interior (extChartAt I p).target)
    (hu : UniqueDiffWithinAt ℝ s t)
    (hV : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨γ u, V u⟩ : TangentBundle I M)) s t)
    (hA : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨γ u, A u⟩ : TangentBundle I M)) s t)
    {Z U : ℝ → E × E} (hZ : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt Z (U r) r) :
    let e := trivializationAt E (TangentSpace I) p
    let x := extChartAt I p ∘ γ
    let v := fun u ↦ e.continuousLinearMapAt ℝ (γ u) (V u)
    let w := fun u ↦ e.continuousLinearMapAt ℝ (γ u) (A u) -
      cov.connectionCoeff p (x u) (v u) (v u)
    let T := (velocityWithin I γ s t).2
    let f := fun r ↦ metricInChart I p (Z r).1 (Z r).2 (Z r).2
    Z 0 = (x t, derivWithin x s t) → U 0 = (v t, derivWithin v s t) →
    HasDerivAt U (w t, derivWithin w s t) 0 →
    HasDerivAt f (2 * pseudoInner ℝ (cov.covDerivWithin γ s V t) T) 0 ∧
      HasDerivAt (deriv f) (2 * (cov.indexFormIntegrand γ s V V t +
        pseudoInner ℝ (cov.covDerivWithin γ s A t) T)) 0 := by
  intro e x v w T f hz₀ hv₀ hU
  let g := metricInChart I p
  let a := fun u ↦ e.continuousLinearMapAt ℝ (γ u) (A u)
  have he : γ t ∈ e.baseSet := by simpa [e] using hp
  have hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ s t :=
    (Trivialization.mdifferentiableWithinAt_totalSpace_iff_trivializationAt.mp hV).1
  have hx : DifferentiableWithinAt ℝ x s t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      ((mdifferentiableAt_extChartAt hp).comp_mdifferentiableWithinAt t hγ)
  have hv : DifferentiableWithinAt ℝ v s t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      (e.mdifferentiableWithinAt_continuousLinearMapAt he hV)
  have ha : DifferentiableWithinAt ℝ a s t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      (e.mdifferentiableWithinAt_continuousLinearMapAt he hA)
  have htar : (extChartAt I p).target ∈ 𝓝 (x t) := mem_interior_iff_mem_nhds.mp hz
  have hg : ContDiffAt ℝ 2 g (x t) :=
    (contDiffOn_metricInChart_of_contMDiffVectorBundle p).contDiffAt htar
  have hs : ∀ᶠ y in 𝓝 (x t), ∀ u v, g y u v = g y v u := by
    filter_upwards [htar] with y hy using metricInChart_comm hy
  have hw : w =ᶠ[𝓝[s] t] fun u ↦ a u - christoffel g (x u) (v u) (v u) := by
    filter_upwards [hx.continuousWithinAt.preimage_mem_nhdsWithin
      (isOpen_interior.mem_nhds hz)] with u h
    unfold w
    rw [hcov.connectionCoeff_eq_christoffel_of_mem_interior (z := x u) (x₀ := p) h]
  have hw₀ : w t = a t - christoffel g (x t) (v t) (v t) := by
    unfold w
    rw [hcov.connectionCoeff_eq_christoffel_of_mem_interior (z := x t) hz]
  rw [hw.derivWithin_eq hw₀, hw₀] at hU
  have h := PseudoRiemannian.hasDerivAt_sq_speed_of_variation hs
    (isInvertible_metricInChart (mem_of_mem_nhds htar)) hg hu hx hv ha hZ hz₀ hv₀ hU
  rw [hcov.indexFormIntegrand_eq_metricInChart hp hz hu hV,
    inner_eq_metricInChart hp (cov.covDerivWithin γ s V t) T,
    inner_eq_metricInChart hp (cov.covDerivWithin γ s A t) T,
    hcov.continuousLinearMapAt_covDerivWithin_eq_christoffel hp hz hu hV,
    hcov.continuousLinearMapAt_covDerivWithin_eq_christoffel hp hz hu hA]
  dsimp only [T]
  rw [continuousLinearMapAt_velocityWithin hp hγ hu]
  exact h

end CovariantDerivative.IsPseudoLeviCivitaConnection
