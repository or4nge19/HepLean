/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Submanifold
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackComposition
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.FlowSmooth
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Killing fields and isometric flows

A one-parameter family of maps `F : ℝ × M → M`, `x ↦ F (t, x)` its stage at time `t`, carries the
two coordinate fields `∂_t` and `U` (the vertical lift of a field on `M`) of `ℝ × M`, whose bracket
vanishes; the torsion identity of the pullback connection `D = F^* ∇` then exchanges the two
derivatives, `D_{∂_t} (dF U) = D_U (dF ∂_t)`. Metric compatibility of `D` gives the first
variation of the stage metric (`hasDerivAt_inner_mfderiv_slice`):
`d/dt ⟪dF_t u, dF_t v⟫ = ⟪D_u (∂_t F), dF_t v⟫ + ⟪dF_t u, D_v (∂_t F)⟫`, for every torsion-free
metric connection. Both directions of O'Neill's Proposition 9.23 follow, with Mathlib's integral
curves (`IsMIntegralCurveAt`) as the flow equation:

## i. Overview

* the stages of every `C²` local flow of a Killing field are isometries
  (`IsKilling.isIsometricAt_slice`): along a flow `∂_t F = X ∘ F`, so `D_u (∂_t F) = ∇_{dF u} X`
  and the derivative of `⟪dF_t u, dF_t v⟫` is the Killing form, which vanishes;
* the velocity field of a `C²` family of isometries through the identity is Killing
  (`lieDerivativeMetric_eq_zero_of_isIsometricAt_slice` pointwise,
  `isKilling_of_isIsometricAt_slice` globally): at `t = 0`, `D_u (∂_t F) = ∇_u X` by the chain
  rule through `x ↦ (0, x)`, so the vanishing derivative is the Killing equation. No flow property
  is needed.

Every `C²` field has, near every point, a `C²` local flow
(`exists_contMDiff_isMIntegralCurveOn`, smooth dependence of ODE solutions on initial data, here
globalized to a family on all of `ℝ × M` by a bump function), so a `C²` field is Killing iff the
stages of some, equivalently every, local flow of it are isometries
(`isKilling_iff_forall_exists_isIsometricAt_slice`, `isKilling_iff_forall_isIsometricAt_slice`).
The maximal flow of a complete Killing field preserves the metric (`IsKilling.isIsometricAt_flow`),
and for a smooth one every `IsMComplete.flowDiffeomorph t` is an isometry, an element of the
isometry group (`IsKilling.isIsometry_flowDiffeomorph`,
`IsKilling.flowDiffeomorph_mem_isometryGroup`).

## ii. Key results

* `PseudoRiemannian.mfderiv_slice_eq`, `PseudoRiemannian.mfderiv_inlT_eq_of_hasMFDerivAt`: stage
  and time derivatives of a family through the product chart.
* `PseudoRiemannian.hasDerivAt_inner_mfderiv_slice`: the first variation of the stage metric.
* `PseudoRiemannian.IsKilling.isIsometricAt_slice`: local flows of Killing fields are local
  isometries (O'Neill, Proposition 9.23, "only if").
* `PseudoRiemannian.mdifferentiableAt_of_hasMFDerivAt_slice`,
  `PseudoRiemannian.lieDerivativeMetric_eq_zero_of_isIsometricAt_slice`,
  `PseudoRiemannian.isKilling_of_isIsometricAt_slice`: generators of isometric families are
  Killing (O'Neill, Propositions 9.21 and 9.23, "if").
* `PseudoRiemannian.isKilling_iff_forall_exists_isIsometricAt_slice`,
  `PseudoRiemannian.isKilling_iff_forall_isIsometricAt_slice`: a `C²` field is Killing iff its
  local flows are isometric.
* `PseudoRiemannian.IsKilling.isIsometricAt_flow`,
  `PseudoRiemannian.IsKilling.isIsometry_flowDiffeomorph`,
  `PseudoRiemannian.IsKilling.flowDiffeomorph_mem_isometryGroup`: the flow of a complete
  Killing field preserves the metric, and its time-`t` diffeomorphisms are isometries.

## iii. Table of contents

- A. Stage and time derivatives of a family
- B. The first variation of the stage metric
- C. Killing fields and isometric flows
- D. Killing fields are the generators of isometric flows

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Propositions 9.21 and 9.23.
-/

public section

open Bundle NormedSpace FiberBundle Filter Set CovariantDerivative VectorField
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-!
## A. Stage and time derivatives of a family
-/

section Family

variable {F : ℝ × M → M} {t : ℝ} {x : M}

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- The differential of a stage: `d (F (t, ·))_x u = dF_(t, x) (0, u)`. -/
lemma mfderiv_slice_eq (hF : MDifferentiableAt (𝓘(ℝ).prod I) I F (t, x))
    (u : TangentSpace I x) :
    mfderiv I I (fun x' ↦ F (t, x')) x u =
      mfderiv (𝓘(ℝ).prod I) I F (t, x) (inrT 𝓘(ℝ) I (t, x) u) := by
  have hι : MDifferentiableAt I (𝓘(ℝ).prod I) (fun x' : M ↦ ((t, x').1, x')) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h := mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ).prod I) (I'' := I)
    (f := fun x' : M ↦ (t, x')) (g := F) x hF hι u
  rw [show (F ∘ fun x' : M ↦ (t, x')) = fun x' ↦ F (t, x') from rfl] at h
  rw [h, mfderiv_prodMk_right_eq_inrT (IB := 𝓘(ℝ)) (IF := I) (t, x)]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- The time derivative of a family: if the orbit `t ↦ F (t, x)` has velocity `v` at `t`, then
`dF_(t, x) (∂_t) = v`. -/
lemma mfderiv_inlT_eq_of_hasMFDerivAt (hF : MDifferentiableAt (𝓘(ℝ).prod I) I F (t, x))
    {v : TangentSpace I (F (t, x))}
    (h : HasMFDerivAt 𝓘(ℝ) I (fun t' ↦ F (t', x)) t ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    mfderiv (𝓘(ℝ).prod I) I F (t, x)
      (inlT 𝓘(ℝ) I (t, x) ((fromTangentSpace (𝕜 := ℝ) t).symm 1)) = v := by
  have hι : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) (fun t' : ℝ ↦ (t', (t, x).2)) t :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod I) (I'' := I)
    (f := fun t' : ℝ ↦ (t', x)) (g := F) t hF hι
  rw [show (F ∘ fun t' : ℝ ↦ (t', x)) = fun t' ↦ F (t', x) from rfl, h.mfderiv,
    mfderiv_prodMk_left_eq_inlT (IB := 𝓘(ℝ)) (IF := I) (t, x)] at hc
  have := congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (F (t, x)) ↦
    L ((fromTangentSpace (𝕜 := ℝ) t).symm 1)) hc
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [← this]
  change (1 : ℝ) • v = v
  exact one_smul ℝ v

end Family

/-!
## B. The first variation of the stage metric
-/

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The unit field `∂_t` of the parameter line is differentiable. -/
lemma mdifferentiableAt_fromTangentSpace_symm_one (s : ℝ) :
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (fun s : ℝ ↦ (⟨s, (fromTangentSpace (𝕜 := ℝ) s).symm 1⟩ : TangentBundle 𝓘(ℝ) ℝ)) s := by
  have h : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ).tangent 1
      (fun s : ℝ ↦ (⟨s, (fromTangentSpace (𝕜 := ℝ) s).symm 1⟩ : TangentBundle 𝓘(ℝ) ℝ)) s := by
    rw [contMDiffAt_section_iff]
    simp only [trivializationAt_model_space_apply]
    change ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1 (fun _ : ℝ ↦ (1 : ℝ)) s
    exact contMDiffAt_const
  exact h.mdifferentiableAt one_ne_zero

/-- `∂ₜ F`, the time derivative `y ↦ dF_y (∂_t)` of a family `F : ℝ × M → M`, a section along
`F`. -/
local notation "∂ₜ" F => fun y ↦ mfderivAlong (ModelWithCorners.prod 𝓘(ℝ, ℝ) I) I F y
  (liftB 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ ContinuousLinearEquiv.symm (fromTangentSpace (𝕜 := ℝ) s) 1) y)

/-- The first variation of the stage metric of a family `F : ℝ × M → M`, for every torsion-free
metric connection: `d/dt ⟪dF_t u, dF_t v⟫ = ⟪D_u (∂_t F), dF_t v⟫ + ⟪dF_t u, D_v (∂_t F)⟫`, with
`D = F^* ∇` the pullback connection and `D_u = D_(0, u)`. The torsion identity of `D` exchanges
`D_{∂_t} (dF_t u)` with `D_u (∂_t F)`, the coordinate fields of `ℝ × M` commuting. Only `F` of class
`C²` at `(t, x)` is needed. -/
lemma hasDerivAt_inner_mfderiv_slice (hcov : cov.IsPseudoMetricCompatible) (hT : cov.torsion = 0)
    {F : C^1⟮𝓘(ℝ).prod I, ℝ × M; I, M⟯} {t : ℝ} {x : M}
    (hF : ContMDiffAt (𝓘(ℝ).prod I) I 2 F (t, x)) (u v : TangentSpace I x) :
    HasDerivAt (fun τ ↦ pseudoInner ℝ (mfderiv I I (fun x' ↦ F (τ, x')) x u)
        (mfderiv I I (fun x' ↦ F (τ, x')) x v))
      (pseudoInner ℝ (cov.pullback F (∂ₜ F) (t, x) (inrT 𝓘(ℝ) I (t, x) u))
          (mfderiv I I (fun x' ↦ F (t, x')) x v) +
        pseudoInner ℝ (mfderiv I I (fun x' ↦ F (t, x')) x u)
          (cov.pullback F (∂ₜ F) (t, x) (inrT 𝓘(ℝ) I (t, x) v))) t := by
  have hunit := mdifferentiableAt_fromTangentSpace_symm_one t
  have hTd : MDiffAt (T% (liftB 𝓘(ℝ) I (F := M)
      (fun s : ℝ ↦ (fromTangentSpace (𝕜 := ℝ) s).symm 1))) (t, x) :=
    mdifferentiableAt_liftB hunit
  have hFt : MDifferentiableAt (𝓘(ℝ).prod I) I F (t, x) := hF.mdifferentiableAt two_ne_zero
  have hU := mdifferentiableAt_liftF (IB := 𝓘(ℝ)) (B := ℝ) (x := (t, x))
    (mdifferentiableAt_extend I E u)
  have hW := mdifferentiableAt_liftF (IB := 𝓘(ℝ)) (B := ℝ) (x := (t, x))
    (mdifferentiableAt_extend I E v)
  have hσU := hF.mdifferentiableAt_mfderiv_section hU
  have hσW := hF.mdifferentiableAt_mfderiv_section hW
  have hG := hσU.pseudoInner_bundle hσW
  -- near `t`, the stage pairing is the pairing of the pushed-forward lifts along `τ ↦ (τ, x)`
  have hFev : ∀ᶠ τ in 𝓝 t, MDifferentiableAt (𝓘(ℝ).prod I) I F (τ, x) := by
    have h := ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hF).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
    exact (continuous_id.prodMk continuous_const).continuousAt.eventually h
  have hev : (fun τ ↦ pseudoInner ℝ (mfderiv I I (fun x' ↦ F (τ, x')) x u)
      (mfderiv I I (fun x' ↦ F (τ, x')) x v)) =ᶠ[𝓝 t] fun τ ↦
        pseudoInner ℝ (mfderivAlong (𝓘(ℝ).prod I) I F (τ, x) (liftF 𝓘(ℝ) I (extend E u) (τ, x)))
          (mfderivAlong (𝓘(ℝ).prod I) I F (τ, x) (liftF 𝓘(ℝ) I (extend E v) (τ, x))) := by
    filter_upwards [hFev] with τ hτ
    simp only [liftF_apply, extend_apply_self]
    rw [mfderiv_slice_eq hτ, mfderiv_slice_eq hτ]
    rfl
  have hι : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) (fun τ : ℝ ↦ (τ, (t, x).2)) t :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hGι := hG.comp t hι
  have hd := mvfderiv_comp_apply t hG hι ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
  rw [mvfderiv_eq_fderiv, mfderiv_prodMk_left_eq_inlT (IB := 𝓘(ℝ)) (IF := I) (t, x)] at hd
  have hder := (mdifferentiableAt_iff_differentiableAt.mp hGι).hasDerivAt
  rw [← fderiv_apply_one_eq_deriv] at hder
  -- metric compatibility and the torsion identity of the pullback connection
  have hmc := (hcov.pullback F).mvfderiv_inner_eq
    (liftB 𝓘(ℝ) I (fun s : ℝ ↦ (fromTangentSpace (𝕜 := ℝ) s).symm 1)) hσU hσW
  have hsym (Z : Π y : M, TangentSpace I y) (hZ : MDiffAt (T% Z) x) :
      cov.pullback F (fun y ↦ mfderivAlong (𝓘(ℝ).prod I) I F y (liftF 𝓘(ℝ) I Z y)) (t, x)
          (liftB 𝓘(ℝ) I (fun s : ℝ ↦ (fromTangentSpace (𝕜 := ℝ) s).symm 1) (t, x)) =
        cov.pullback F (∂ₜ F) (t, x) (liftF 𝓘(ℝ) I Z (t, x)) := by
    have h := cov.pullback_mfderivAlong_sub hT F hF hTd (mdifferentiableAt_liftF hZ)
    rw [mlieBracket_liftB_liftF hunit hZ, map_zero, sub_eq_zero] at h
    exact h
  have h1 := hsym (extend E u) (mdifferentiableAt_extend I E u)
  have h2 := hsym (extend E v) (mdifferentiableAt_extend I E v)
  refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
  refine hd.trans (hmc.trans ?_)
  beta_reduce
  rw [h1, h2]
  simp only [liftF_apply, extend_apply_self]
  rw [mfderiv_slice_eq hFt u, mfderiv_slice_eq hFt v]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- The metrics at equal points agree, read in the common model of the tangent spaces. -/
lemma inner_tangentSpace_congr {p q : M} (hpq : p = q) (a b : TangentSpace I p) :
    pseudoInner ℝ a b = pseudoInner ℝ (E := TangentSpace I q) a b := by
  subst hpq
  rfl

/-!
## C. Killing fields and isometric flows
-/

/-- The stages of every local flow of a Killing field are isometries (O'Neill,
Proposition 9.23, "only if"): if `F : ℝ × M → M` is `C²` on an open set `D`, its orbits
`t ↦ F (t, x)` are integral curves of the Killing field `X` in `D`, and `F (0, ·) = id`, then each
stage `F (t, ·)` preserves the metric at `x` for every `t` joined to `0` inside the slice of `D`
through `x`. Along the flow `D_u (∂_t F) = ∇_{dF u} X`, so the first variation of the stage metric
is the Killing form. No flow is assumed to exist. -/
lemma IsKilling.isIsometricAt_slice {X : Π x : M, TangentSpace I x} (hX : IsKilling I X)
    {F : C^1⟮𝓘(ℝ).prod I, ℝ × M; I, M⟯} {D : Set (ℝ × M)} (hD : IsOpen D)
    (hF : ∀ y ∈ D, ContMDiffAt (𝓘(ℝ).prod I) I 2 F y)
    (hflow : ∀ y ∈ D, IsMIntegralCurveAt (fun t ↦ F (t, y.2)) X y.1) (h0 : ∀ x, F (0, x) = x)
    {x : M} {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s) (hs0 : (0 : ℝ) ∈ s)
    (hsD : ∀ t ∈ s, (t, x) ∈ D) {t : ℝ} (ht : t ∈ s) :
    IsIsometricAt I I (fun x' ↦ F (t, x')) x := by
  intro u v
  have hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  have hskew := ((isKilling_iff_cov hcov.isPseudoMetricCompatible hcov.torsion).mp hX).2
  -- along the flow, the time derivative of `F` is `X ∘ F`
  have hpush {y : ℝ × M} (hy : y ∈ D) (w : TangentSpace I y.2) :
      (pseudoLeviCivitaConnection I M).pullback F (∂ₜ F) y (inrT 𝓘(ℝ) I y w) =
        pseudoLeviCivitaConnection I M X (F y) (mfderiv (𝓘(ℝ).prod I) I F y (inrT 𝓘(ℝ) I y w)) := by
    have hFy := hF y hy
    have hσT := hFy.mdifferentiableAt_mfderiv_section
      (mdifferentiableAt_liftB (F := M) (mdifferentiableAt_fromTangentSpace_symm_one y.1))
    have hXF := (hX.mdifferentiable (F y)).pullback_section (hFy.mdifferentiableAt two_ne_zero)
    have hev : ∀ᶠ z in 𝓝 y, (∂ₜ F) z = X (F z) := by
      filter_upwards [hD.mem_nhds hy] with z hz
      exact mfderiv_inlT_eq_of_hasMFDerivAt ((hF z hz).mdifferentiableAt two_ne_zero)
        (hflow z hz).self_of_nhds
    rw [((pseudoLeviCivitaConnection I M).pullback F).isCovariantDerivativeOnUniv
      |>.congr_of_eventuallyEq hσT hXF univ_mem hev,
      (pseudoLeviCivitaConnection I M).pullback_apply_section F (hX.mdifferentiable (F y))]
    rfl
  -- the stage metric is constant along the slice
  have key (w : TangentSpace I x) :
      pseudoInner ℝ (mfderiv I I (fun x' ↦ F (t, x')) x w) (mfderiv I I (fun x' ↦ F (t, x')) x w) =
        pseudoInner ℝ w w := by
    have hderiv (τ : ℝ) (hτ : τ ∈ s) :=
      hasDerivAt_inner_mfderiv_slice hcov.isPseudoMetricCompatible hcov.torsion
        (hF _ (hsD τ hτ)) w w
    have hconst := hs.is_const_of_deriv_eq_zero (f := fun τ ↦ pseudoInner ℝ
      (mfderiv I I (fun x' ↦ F (τ, x')) x w) (mfderiv I I (fun x' ↦ F (τ, x')) x w)) hsc
      (fun τ hτ ↦ (hderiv τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ ↦ by
        rw [(hderiv τ hτ).deriv, hpush (hsD τ hτ) w,
          mfderiv_slice_eq ((hF _ (hsD τ hτ)).mdifferentiableAt two_ne_zero) w]
        exact hskew _ _ _) ht hs0
    refine hconst.trans ?_
    have hid : (fun x' ↦ F (0, x')) = id := funext h0
    rw [hid, mfderiv_id]
    exact inner_tangentSpace_congr (h0 x) w w
  -- polarization
  have huv := key (u + v)
  simp only [map_add, pseudoInner_add_left,
    pseudoInner_add_right, key u, key v] at huv
  rw [real_pseudoInner_comm _ (mfderiv I I (fun x' ↦ F (t, x')) x v)] at huv
  have hc := real_pseudoInner_comm u v
  linarith

omit [FiniteDimensional ℝ E] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- The velocity field of a `C²` family through the identity is differentiable: near `x`,
`(y, X y) = (F (0, y), ∂_t F (0, y))` is the composite of the `C¹` lift `q ↦ (F q, ∂_t F q)` with
`y ↦ (0, y)`. -/
lemma mdifferentiableAt_of_hasMFDerivAt_slice {F : C^1⟮𝓘(ℝ).prod I, ℝ × M; I, M⟯} {x : M}
    (hF : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓘(ℝ).prod I) I 2 F (0, y)) (h0 : ∀ y, F (0, y) = y)
    {X : Π x : M, TangentSpace I x}
    (hX : ∀ᶠ y in 𝓝 x,
      HasMFDerivAt 𝓘(ℝ) I (fun t ↦ F (t, y)) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (X y))) :
    MDiffAt (T% X) x := by
  have hunit := mdifferentiableAt_liftB (IF := I) (F := M) (x := ((0 : ℝ), x))
    (mdifferentiableAt_fromTangentSpace_symm_one 0)
  have hσT := hF.self_of_nhds.mdifferentiableAt_mfderiv_section hunit
  have hT : MDifferentiableAt (𝓘(ℝ).prod I) I.tangent (fun y ↦ (⟨F y, (∂ₜ F) y⟩ :
      TangentBundle I M)) (0, x) :=
    (mdifferentiableAt_section_pullback_iff (hF.self_of_nhds.mdifferentiableAt two_ne_zero)).mp
      hσT
  have hι : MDifferentiableAt I (𝓘(ℝ).prod I) (fun x' : M ↦ ((0 : ℝ), x')) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  refine (hT.comp x hι).congr_of_eventuallyEq ((hF.and hX).mono fun y ⟨hy, hXy⟩ ↦ ?_)
  exact Bundle.TotalSpace.ext (h0 y).symm
    (heq_of_eq (mfderiv_inlT_eq_of_hasMFDerivAt (hy.mdifferentiableAt two_ne_zero) hXy).symm)

/-- The velocity field of a family of isometries through the identity satisfies the Killing
equation at `x` (O'Neill, Propositions 9.21 and 9.23, "if", pointwise): if `F` is `C²` near
`{0} × {x}`, `F (0, ·) = id`, the stages preserve the metric at `x` for `t` near `0`, and `X y` is
the velocity at `0` of `t ↦ F (t, y)` for `y` near `x`, then the metric Lie derivative of `X`
vanishes at `x`. At `t = 0`, `D_u (∂_t F) = ∇_u X` by the chain rule through `y ↦ (0, y)`, so the
vanishing first variation of the stage metric is the Killing equation. -/
lemma lieDerivativeMetric_eq_zero_of_isIsometricAt_slice {F : C^1⟮𝓘(ℝ).prod I, ℝ × M; I, M⟯}
    {x : M} (hF : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓘(ℝ).prod I) I 2 F (0, y)) (h0 : ∀ y, F (0, y) = y)
    (hiso : ∀ᶠ t in 𝓝 0, IsIsometricAt I I (fun x' ↦ F (t, x')) x)
    {X : Π x : M, TangentSpace I x}
    (hX : ∀ᶠ y in 𝓝 x,
      HasMFDerivAt 𝓘(ℝ) I (fun t ↦ F (t, y)) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (X y))) :
    lieDerivativeMetric I X x = 0 := by
  have hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  have hXd := mdifferentiableAt_of_hasMFDerivAt_slice hF h0 hX
  have hunit := mdifferentiableAt_liftB (IF := I) (F := M) (x := ((0 : ℝ), x))
    (mdifferentiableAt_fromTangentSpace_symm_one 0)
  -- near `x`, the generator is the time derivative of `F` at `t = 0`
  have hgen : ∀ᶠ y in 𝓝 x, (∂ₜ F) (0, y) = X y := (hF.and hX).mono fun y ⟨hy, hXy⟩ ↦
    mfderiv_inlT_eq_of_hasMFDerivAt (hy.mdifferentiableAt two_ne_zero) hXy
  let ι₀ : C^1⟮I, M; 𝓘(ℝ).prod I, ℝ × M⟯ := ⟨fun x' ↦ (0, x'), contMDiff_const.prodMk contMDiff_id⟩
  have hFι : F.comp ι₀ = ContMDiffMap.id := ContMDiffMap.ext h0
  -- at `t = 0`, the derivative of `F` along `y ↦ (0, y)` is the covariant derivative of `X`
  have hpush (w : TangentSpace I x) :
      (pseudoLeviCivitaConnection I M).pullback F (∂ₜ F) (0, x) (inrT 𝓘(ℝ) I (0, x) w) =
        pseudoLeviCivitaConnection I M X x w := by
    have hσT := hF.self_of_nhds.mdifferentiableAt_mfderiv_section hunit
    have h := (pseudoLeviCivitaConnection I M).pullback_comp_apply_section F ι₀ (x := x) hσT
    have hι : mfderiv I (𝓘(ℝ).prod I) ι₀ x w = inrT 𝓘(ℝ) I (0, x) w := by
      change mfderiv I (𝓘(ℝ).prod I) (fun x' : M ↦ (((0 : ℝ), x).1, x')) x w = _
      rw [mfderiv_prodMk_right_eq_inrT (IB := 𝓘(ℝ)) (IF := I) ((0 : ℝ), x)]
    have h' : (pseudoLeviCivitaConnection I M).pullback (F.comp ι₀) (fun y ↦ (∂ₜ F) (ι₀ y)) x w =
        (pseudoLeviCivitaConnection I M).pullback F (∂ₜ F) (0, x) (inrT 𝓘(ℝ) I (0, x) w) := by
      rw [DFunLike.congr_fun h w, ← hι]
      rfl
    rw [← h']
    -- the two sections of `(F ∘ ι₀)^* TM` agree near `x`
    have hFι' : MDifferentiableAt I I (F.comp ι₀) x :=
      (F.comp ι₀).contMDiff.mdifferentiable (by simp) x
    have hσ₁ := (mdifferentiableAt_section_pullback_iff (f := F.comp ι₀) (V := TangentSpace I)
      (σ := fun y ↦ (∂ₜ F) (ι₀ y)) hFι').mpr (by
      have hT : MDifferentiableAt (𝓘(ℝ).prod I) I.tangent (fun y ↦ (⟨F y, (∂ₜ F) y⟩ :
          TangentBundle I M)) (0, x) :=
        (mdifferentiableAt_section_pullback_iff
          (hF.self_of_nhds.mdifferentiableAt two_ne_zero)).mp hσT
      exact hT.comp x (ι₀.contMDiff.mdifferentiable (by simp) x))
    have hσ₂' : MDifferentiableAt I I.tangent
        (fun y ↦ (⟨(F.comp ι₀) y, X y⟩ : TangentBundle I M)) x :=
      hXd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
        Bundle.TotalSpace.ext (h0 y) HEq.rfl)
    have hσ₂ := (mdifferentiableAt_section_pullback_iff (f := F.comp ι₀) (V := TangentSpace I)
      (σ := fun y ↦ X y) hFι').mpr hσ₂'
    have hloc := ((pseudoLeviCivitaConnection I M).pullback (F.comp ι₀)).isCovariantDerivativeOnUniv
    rw [hloc.congr_of_eventuallyEq hσ₁ hσ₂ Filter.univ_mem hgen, hFι,
      (pseudoLeviCivitaConnection I M).pullback_id_apply hXd]
    rfl
  -- the stage metric is constant near `t = 0`
  ext u v
  rw [lieDerivativeMetric_eq_cov hcov.isPseudoMetricCompatible hcov.torsion hXd]
  have hderiv := hasDerivAt_inner_mfderiv_slice hcov.isPseudoMetricCompatible hcov.torsion
    hF.self_of_nhds u v
  have hconst : HasDerivAt (fun τ ↦ pseudoInner ℝ (mfderiv I I (fun x' ↦ F (τ, x')) x u)
      (mfderiv I I (fun x' ↦ F (τ, x')) x v)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (pseudoInner ℝ u v)).congr_of_eventuallyEq
      (hiso.mono fun τ hτ ↦ hτ u v)
  have h0' := hderiv.unique hconst
  have hid : (fun x' ↦ F (0, x')) = id := funext h0
  have e1 := inner_tangentSpace_congr (I := I) (h0 x) (pseudoLeviCivitaConnection I M X x u) v
  have e2 := inner_tangentSpace_congr (I := I) (h0 x) u (pseudoLeviCivitaConnection I M X x v)
  rw [hpush, hpush, hid, mfderiv_id] at h0'
  rw [← e1, ← e2]
  exact h0'

/-- The generator of a family of isometries through the identity is Killing (O'Neill,
Propositions 9.21 and 9.23, "if"): if `F : ℝ × M → M` is `C²` near `{0} × M`, `F (0, ·) = id`, the
stages `F (t, ·)` preserve the metric for `t` near `0`, and `X x` is the velocity at `0` of the
orbit `t ↦ F (t, x)`, then `X` is Killing: `lieDerivativeMetric_eq_zero_of_isIsometricAt_slice` at
every point. No flow property is needed. -/
lemma isKilling_of_isIsometricAt_slice {F : C^1⟮𝓘(ℝ).prod I, ℝ × M; I, M⟯}
    (hF : ∀ x, ContMDiffAt (𝓘(ℝ).prod I) I 2 F (0, x)) (h0 : ∀ x, F (0, x) = x)
    (hiso : ∀ x, ∀ᶠ t in 𝓝 0, IsIsometricAt I I (fun x' ↦ F (t, x')) x)
    {X : Π x : M, TangentSpace I x}
    (hX : ∀ x, HasMFDerivAt 𝓘(ℝ) I (fun t ↦ F (t, x)) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (X x))) :
    IsKilling I X :=
  ⟨fun _ ↦ mdifferentiableAt_of_hasMFDerivAt_slice (Filter.Eventually.of_forall hF) h0
      (Filter.Eventually.of_forall hX),
    funext fun x ↦ lieDerivativeMetric_eq_zero_of_isIsometricAt_slice
      (Filter.Eventually.of_forall hF) h0 (hiso x) (Filter.Eventually.of_forall hX)⟩

/-!
## D. Killing fields are the generators of isometric flows
-/

section Equivalence

variable [T2Space M] [BoundarylessManifold I M] {X : Π x : M, TangentSpace I x}

/-- A `C²` field is Killing iff, near every point, some `C²` local flow of it is isometric
(O'Neill, Proposition 9.23): a family `F` through the identity, `C²` on an open `D ∋ (0, x)` on
which its orbits are integral curves of `X`, whose stages preserve the metric at `x` for `t` near
`0`. Such a flow exists near every point (`exists_contMDiff_isMIntegralCurveOn`, the local flow
globalized by a bump function) and is isometric for a Killing field
(`IsKilling.isIsometricAt_slice`); conversely its velocity field `X` satisfies the Killing equation
at `x` (`lieDerivativeMetric_eq_zero_of_isIsometricAt_slice`). -/
lemma isKilling_iff_forall_exists_isIsometricAt_slice (hX : CMDiff 2 (T% X)) :
    IsKilling I X ↔ ∀ x, ∃ (F : C^1⟮𝓘(ℝ).prod I, ℝ × M; I, M⟯) (D : Set (ℝ × M)), IsOpen D ∧
      ((0 : ℝ), x) ∈ D ∧ (∀ y ∈ D, ContMDiffAt (𝓘(ℝ).prod I) I 2 F y) ∧
      (∀ y ∈ D, IsMIntegralCurveAt (fun t ↦ F (t, y.2)) X y.1) ∧ (∀ y, F (0, y) = y) ∧
      ∀ᶠ t in 𝓝 0, IsIsometricAt I I (fun x' ↦ F (t, x')) x := by
  have : IsManifold I ((2 : ℕ∞) : WithTop ℕ∞) M := .of_le (n := 2) (by exact_mod_cast le_rfl)
  constructor
  · intro hK x
    obtain ⟨ε, hε, U, hUo, hxU, F, hF, hF0, hFc⟩ := exists_contMDiff_isMIntegralCurveOn
      (n := 2) (by norm_num) (Filter.Eventually.of_forall fun y ↦ by exact_mod_cast hX y)
    have hF2 : ContMDiff (𝓘(ℝ).prod I) I 2 F := by exact_mod_cast hF
    have hflow : ∀ y ∈ Ioo (-ε) ε ×ˢ U, IsMIntegralCurveAt (fun t ↦ F (t, y.2)) X y.1 :=
      fun y hy ↦ (hFc y.2 hy.2).isMIntegralCurveAt (isOpen_Ioo.mem_nhds hy.1)
    have h0ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    refine ⟨⟨F, hF2.of_le one_le_two⟩, Ioo (-ε) ε ×ˢ U, isOpen_Ioo.prod hUo, ⟨h0ε, hxU⟩,
      fun y _ ↦ hF2 y, hflow, hF0, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0ε] with t ht
    exact hK.isIsometricAt_slice (F := ⟨F, hF2.of_le one_le_two⟩) (isOpen_Ioo.prod hUo)
      (fun y _ ↦ hF2 y) hflow hF0 isOpen_Ioo isPreconnected_Ioo h0ε (fun t ht ↦ ⟨ht, hxU⟩) ht
  · intro h
    refine ⟨hX.mdifferentiable two_ne_zero, funext fun x ↦ ?_⟩
    obtain ⟨F, D, hDo, h0D, hF, hflow, h0, hiso⟩ := h x
    have hD : ∀ᶠ y in 𝓝 x, ((0 : ℝ), y) ∈ D :=
      ((continuous_const.prodMk continuous_id).tendsto x).eventually_mem (hDo.mem_nhds h0D)
    refine lieDerivativeMetric_eq_zero_of_isIsometricAt_slice (hD.mono fun y hy ↦ hF _ hy) h0
      hiso (hD.mono fun y hy ↦ ?_)
    have hy' := (hflow _ hy).hasMFDerivAt
    rw [h0 y] at hy'
    exact hy'

/-- A `C²` field is Killing iff the stages of every `C²` local flow of it are isometries
(O'Neill, Proposition 9.23): for every family `F` through the identity, `C²` on an open `D` on
which its orbits are integral curves of `X`, each stage `F (t, ·)` with `t` joined to `0` in the
slice of `D` through `x` preserves the metric at `x`. "Only if" is
`IsKilling.isIsometricAt_slice`; "if" applies the hypothesis to the local flow of
`exists_contMDiff_isMIntegralCurveOn` and concludes by
`isKilling_iff_forall_exists_isIsometricAt_slice`. -/
lemma isKilling_iff_forall_isIsometricAt_slice (hX : CMDiff 2 (T% X)) :
    IsKilling I X ↔ ∀ (F : C^1⟮𝓘(ℝ).prod I, ℝ × M; I, M⟯) (D : Set (ℝ × M)), IsOpen D →
      (∀ y ∈ D, ContMDiffAt (𝓘(ℝ).prod I) I 2 F y) →
      (∀ y ∈ D, IsMIntegralCurveAt (fun t ↦ F (t, y.2)) X y.1) → (∀ y, F (0, y) = y) →
      ∀ (x : M) (s : Set ℝ), IsOpen s → IsPreconnected s → (0 : ℝ) ∈ s →
      (∀ t ∈ s, (t, x) ∈ D) → ∀ t ∈ s, IsIsometricAt I I (fun x' ↦ F (t, x')) x := by
  have : IsManifold I ((2 : ℕ∞) : WithTop ℕ∞) M := .of_le (n := 2) (by exact_mod_cast le_rfl)
  refine ⟨fun hK F D hD hF hflow h0 x s hs hsc hs0 hsD t ht ↦
    hK.isIsometricAt_slice hD hF hflow h0 hs hsc hs0 hsD ht, fun h ↦ ?_⟩
  refine (isKilling_iff_forall_exists_isIsometricAt_slice hX).2 fun x ↦ ?_
  obtain ⟨ε, hε, U, hUo, hxU, F, hF, hF0, hFc⟩ := exists_contMDiff_isMIntegralCurveOn
    (n := 2) (by norm_num) (Filter.Eventually.of_forall fun y ↦ by exact_mod_cast hX y)
  have hF2 : ContMDiff (𝓘(ℝ).prod I) I 2 F := by exact_mod_cast hF
  have hflow : ∀ y ∈ Ioo (-ε) ε ×ˢ U, IsMIntegralCurveAt (fun t ↦ F (t, y.2)) X y.1 :=
    fun y hy ↦ (hFc y.2 hy.2).isMIntegralCurveAt (isOpen_Ioo.mem_nhds hy.1)
  have h0ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  refine ⟨⟨F, hF2.of_le one_le_two⟩, Ioo (-ε) ε ×ˢ U, isOpen_Ioo.prod hUo, ⟨h0ε, hxU⟩,
    fun y _ ↦ hF2 y, hflow, hF0, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds h0ε] with t ht
  exact h _ _ (isOpen_Ioo.prod hUo) (fun y _ ↦ hF2 y) hflow hF0 x _ isOpen_Ioo isPreconnected_Ioo
    h0ε (fun t ht ↦ ⟨ht, hxU⟩) t ht

/-- The maximal flow of a complete `C²` Killing field preserves the metric: every time-`t` map
`φ_t` satisfies `⟪dφ_t u, dφ_t v⟫ = ⟪u, v⟫`. The flow is a jointly `C²` family through the
identity whose orbits are integral curves for all times
(`IsMComplete.contMDiff_maximalIntegralCurve`), so `IsKilling.isIsometricAt_slice` applies with
`D = ℝ × M`. -/
lemma IsKilling.isIsometricAt_flow (hK : IsKilling I X) (hX : CMDiff 2 (T% X))
    (hc : IsMComplete X) (t : ℝ) (x : M) :
    IsIsometricAt I I (fun y ↦ maximalIntegralCurve X y t) x := by
  have : IsManifold I ((2 : ℕ∞) : WithTop ℕ∞) M := .of_le (n := 2) (by exact_mod_cast le_rfl)
  have hF : ContMDiff (𝓘(ℝ).prod I) I 2 fun q : ℝ × M ↦ maximalIntegralCurve X q.2 q.1 := by
    exact_mod_cast hc.contMDiff_maximalIntegralCurve (n := 2) (by norm_num)
      (by exact_mod_cast hX)
  exact hK.isIsometricAt_slice (F := ⟨fun q ↦ maximalIntegralCurve X q.2 q.1, hF.of_le one_le_two⟩)
    isOpen_univ (fun y _ ↦ hF y)
    (fun y _ ↦
      (hc.isMIntegralCurve_maximalIntegralCurve (hX.of_le one_le_two) y.2).isMIntegralCurveAt y.1)
    (maximalIntegralCurve_zero X) isOpen_univ isPreconnected_univ (mem_univ 0)
    (fun _ _ ↦ mem_univ _) (mem_univ t)

/-- The time-`t` maps of the flow of a complete smooth Killing field are isometries: every
`IsMComplete.flowDiffeomorph t` preserves the metric (O'Neill, Proposition 9.23). -/
lemma IsKilling.isIsometry_flowDiffeomorph [IsManifold I ∞ M] (hK : IsKilling I X)
    (hX : CMDiff ∞ (T% X)) (hc : IsMComplete X) (t : ℝ) :
    (hc.flowDiffeomorph le_top hX t).IsIsometry :=
  hK.isIsometricAt_flow (hX.of_le (by norm_num)) hc t

/-- The time-`t` maps of the flow of a complete smooth Killing field lie in the isometry
group. -/
lemma IsKilling.flowDiffeomorph_mem_isometryGroup [IsManifold I ∞ M] (hK : IsKilling I X)
    (hX : CMDiff ∞ (T% X)) (hc : IsMComplete X) (t : ℝ) :
    hc.flowDiffeomorph le_top hX t ∈ isometryGroup I M ∞ :=
  (mem_isometryGroup_iff (by simp)).2 (hK.isIsometry_flowDiffeomorph hX hc t)

end Equivalence

end PseudoRiemannian
