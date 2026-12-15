/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.KillingField
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoFinrankOne
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoAdjoint
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing.LieAlgebra
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Killing
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.VectorSpace
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Tensor
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LieHom
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.GeodesicPeano
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Trace

/-!
# Infinitesimal conformal, affine and projective transformations

## i. Overview

`PseudoRiemannian.lieDerivativeTensor_metric` and `lieHom_pseudoInnerSL` identify
  the tensor and Hom actions on the metric with its intrinsic Lie derivative.

## ii. Key results

* `PseudoRiemannian.isConformalKillingWith_zero` identifies the zero factor equation
  with the existing Killing predicate.
* `PseudoRiemannian.isKilling_iff_exists_affine` classifies flat Killing fields
  without an extra regularity assumption.
* `CovariantDerivative.lieDerivativeConnection_apply` realizes the bracket formula
  as a tensor, for a connection with arbitrary torsion.
* `CovariantDerivative.isProjectiveWith_iff_geodesics_and_symm` separates
  the infinitesimal geodesic condition from preservation of torsion.

## iii. Table of contents

- A. Infinitesimal conformal, affine and projective transformations

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
* `Mathlib.LinearAlgebra.Dual.Lemmas`
* `Mathlib.LinearAlgebra.Trace`
-/

/-!
## A. Infinitesimal conformal, affine and projective transformations
-/

public noncomputable section

open Bundle Filter VectorField
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X Y Z : Π x : M, TangentSpace I x} {x : M}

namespace PseudoRiemannian

variable [IsManifold I 2 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

open CovariantDerivative FiberBundle PseudoInnerProductSpace in
/-- The Lie derivative of the metric as a two-slot tensor is the intrinsic metric
Lie derivative. The field acting on the metric can be arbitrary. -/
lemma lieDerivativeTensor_metric :
    lieDerivativeTensor I X (fun y ↦ MultilinearMap.ofBilinear
      (metricForm (V := TangentSpace I y))) x =
      MultilinearMap.ofBilinear (lieDerivativeMetric I X x).toLinearMap₁₂ := by
  ext v
  let e := trivializationAt E (TangentSpace I) x
  let a := fun i ↦ e.continuousLinearMapAt ℝ x (v i)
  let W := fun i y ↦ e.symmL ℝ y (a i)
  have hw (i) : MDiffAt (T% (W i)) x :=
    Trivialization.mdifferentiableAt_symmL_trivializationAt x (a i)
  have hx (i) : W i x = v i :=
    e.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt E (TangentSpace I) x) _
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ a
  have hd := mvfderiv_comp_apply x L.mdifferentiableAt
    (mdifferentiableAt_tensorCoordinates_two_iff.mpr
      (mdifferentiableAt_pseudoInnerSL (I := I) x)) (X x)
  rw [mvfderiv_eq_fderiv, L.fderiv] at hd
  have hg := lieDerivativeMetric_apply (X := X) (hw 0) (hw 1)
  rw [hx, hx] at hg
  rw [MultilinearMap.ofBilinear_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, hg]
  simp only [lieDerivativeTensor, sub_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.sumInserts_apply, Fin.sum_univ_two, MultilinearMap.ofBilinear_apply,
    Function.update_self, Function.update_of_ne zero_ne_one,
    Function.update_of_ne one_ne_zero, metricForm_apply, sub_add_eq_sub_sub]
  exact congrArg (fun r ↦ r - pseudoInner ℝ (mlieBracket I X (W 0) x) (v 1) -
    pseudoInner ℝ (v 0) (mlieBracket I X (W 1) x)) hd.symm

open CovariantDerivative PseudoInnerProductSpace in
/-- The action on the iterated Hom bundle of the metric is the intrinsic
metric Lie derivative, for any auxiliary connection, including one with torsion. -/
lemma lieHom_pseudoInnerSL (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hX : MDiffAt (T% X) x) :
    cov.lieHom (cov.homBundle (trivial I M ℝ))
        (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x (X x)
        (cov.lieEnd X x) ((cov.lieEnd X x).homEnd 0) = lieDerivativeMetric I X x := by
  have h := (cov.lieDerivativeTensor_two_eq_lieHom hX
    (mdifferentiableAt_pseudoInnerSL (I := I) x)).symm.trans lieDerivativeTensor_metric
  ext u v
  exact DFunLike.congr_fun (DFunLike.congr_fun (MultilinearMap.ofBilinear.injective h) u) v

/-- A differentiable vector field with infinitesimal conformal factor `σ`.
This equation uses the intrinsic metric Lie derivative. -/
@[expose] def IsConformalKillingWith (I : ModelWithCorners ℝ E H)
    [IsManifold I 2 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (X : Π x : M, TangentSpace I x) (σ : M → ℝ) : Prop :=
  MDifferentiable I I.tangent (T% X) ∧
    ∀ x u v, lieDerivativeMetric I X x u v = 2 * σ x * pseudoInner ℝ u v

/-- Zero conformal factor recovers exactly the Killing fields. -/
@[simp] lemma isConformalKillingWith_zero :
    IsConformalKillingWith I X 0 ↔ IsKilling I X := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h x u v ↦ ?_⟩
  · ext x u v
    simpa using h x u v
  · simp [h]

/-- A nonzero quadratic form determines the conformal factor. -/
lemma IsConformalKillingWith.unique [Nontrivial E] {σ τ : M → ℝ}
    (hσ : IsConformalKillingWith I X σ) (hτ : IsConformalKillingWith I X τ) : σ = τ := by
  funext x
  have : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  obtain ⟨v, hv⟩ := PseudoInnerProductSpace.exists_inner_self_ne_zero (E := TangentSpace I x)
  exact mul_left_cancel₀ two_ne_zero
    (mul_right_cancel₀ hv ((hσ.2 x v v).symm.trans (hτ.2 x v v)))

/-- The diagonal version of the conformal Killing equation, by polarization. -/
lemma isConformalKillingWith_iff_diagonal {σ : M → ℝ} :
    IsConformalKillingWith I X σ ↔ MDifferentiable I I.tangent (T% X) ∧
      ∀ x v, lieDerivativeMetric I X x v v = 2 * σ x * pseudoInner ℝ v v := by
  refine and_congr_right fun _ ↦ ⟨fun h x v ↦ h x v v, fun h x u v ↦ ?_⟩
  have he := h x (u + v)
  simp only [map_add, add_apply, pseudoInner_add_left, pseudoInner_add_right, h,
    lieDerivativeMetric_symm (X := X) v u, real_pseudoInner_comm u v] at he
  linarith

/-- The factor of the sum is the sum of the factors. -/
lemma IsConformalKillingWith.add {σ τ : M → ℝ} (hX : IsConformalKillingWith I X σ)
    (hY : IsConformalKillingWith I Y τ) : IsConformalKillingWith I (X + Y) (σ + τ) := by
  refine ⟨fun x ↦ mdifferentiableAt_add_section (hX.1 x) (hY.1 x), fun x u v ↦ ?_⟩
  rw [lieDerivativeMetric_add (hX.1 x) (hY.1 x), add_apply, add_apply, hX.2, hY.2,
    Pi.add_apply, mul_add, add_mul]

/-- Constant scalar multiples rescale the factor. -/
lemma IsConformalKillingWith.const_smul {σ : M → ℝ} (hX : IsConformalKillingWith I X σ)
    (c : ℝ) : IsConformalKillingWith I (c • X) (c • σ) := by
  refine ⟨fun x ↦ mdifferentiableAt_const.smul_section (hX.1 x), fun x u v ↦ ?_⟩
  rw [lieDerivativeMetric_const_smul c (hX.1 x), smul_apply, smul_apply, hX.2,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

open PseudoInnerProductSpace in
/-- The divergence of a conformal field is its factor times the dimension.
The trace identity itself also holds in dimension zero. -/
lemma IsConformalKillingWith.divergence {σ : M → ℝ}
    (hX : IsConformalKillingWith I X σ)
    {D : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hc : D.IsPseudoLeviCivitaConnection) (x : M) :
    D.divergence X x = σ x * Module.finrank ℝ E := by
  let A := (D X x).toLinearMap - σ x • LinearMap.id
  have ha : (pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x)).toBilinForm.IsSkewAdjoint A := by
    refine isSkewAdjoint_toBilinForm_iff.mpr fun u v ↦ ?_
    have h := hX.2 x u v
    rw [lieDerivativeMetric_eq_cov hc.isPseudoMetricCompatible hc.torsion (hX.1 x)] at h
    simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, pseudoInner_sub_left, pseudoInner_sub_right,
      real_pseudoInner_smul_left, pseudoInner_smul_right]
    linarith
  have he := ha.trace_eq_zero toBilinForm_nondegenerate (by norm_num)
  rw [CovariantDerivative.divergence_apply]
  unfold A at he
  rw [map_sub, map_smul, LinearMap.trace_id, smul_eq_mul, sub_eq_zero] at he
  exact he

/-- In positive dimension the divergence recovers the conformal factor. -/
lemma IsConformalKillingWith.eq_divergence_div_finrank [Nontrivial E] {σ : M → ℝ}
    (hX : IsConformalKillingWith I X σ)
    {D : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hc : D.IsPseudoLeviCivitaConnection) (x : M) :
    σ x = D.divergence X x / Module.finrank ℝ E := by
  rw [hX.divergence hc, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr
    (Module.finrank_pos (R := ℝ) (M := E)).ne')]

end PseudoRiemannian

namespace CovariantDerivative

variable [T2Space M] [IsManifold I 3 M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The Lie derivative of a connection as a bilinear tensor. With the convention
`R(X,Y) = [∇_X, ∇_Y] - ∇_[X,Y]` its value on `Y` is `R(X,Y) + ∇_Y (∇_X - 𝓛_X)`. -/
@[expose] def lieDerivativeConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1] (X : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  cov.curvatureTensor x (X x) + (cov.homBundle cov) (cov.lieEnd X) x

/-- For a C² field the endomorphism `∇_X - 𝓛_X` is differentiable. -/
lemma mdifferentiableAt_lieEnd (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1] (hX : CMDiffAt 2 (T% X) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y (cov.lieEnd X y)) x := by
  have : IsManifold I ((2 : ℕ∞ω) + 1) M := .of_le (n := 3) (by norm_num)
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have : IsManifold I (((2 : ℕ∞) : ℕ∞ω) + 1) M := .of_le (n := 3) (by norm_num)
  have : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨s, hs, hd⟩ := (contMDiffAt_iff_contMDiffOn_nhds
    (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hX
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.1 hs
  refine ((contMDiffOn_hom_section_of_apply (m := 2) (n := 1) (ϕ := cov.lieEnd X) ht
    ?_).contMDiffAt (ht.mem_nhds hxt)).mdifferentiableAt one_ne_zero
  intro r hrt hs W hW y hy
  have h (z) (hz : z ∈ r) := hd.contMDiffAt (mem_of_superset (hs.mem_nhds hz) (hrt.trans hts))
  have hw := hW.contMDiffAt (hs.mem_nhds hy)
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num
    infer_instance
  have hd := cov.contMDiffAt (n := 1) hw
    (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
  have h₁ : CMDiffAt 1 (T% (fun z ↦ cov W z (X z))) y :=
    hd.clm_bundle_apply ((h y hy).of_le (by norm_num))
  have h₂ := (h y hy).mlieBracket_vectorField (m := 1) hw (by norm_num)
  refine ((h₁.sub_section h₂).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hs.mem_nhds hy] with z hz
  exact congrArg (TotalSpace.mk z) (cov.lieEnd_apply ((h z hz).mdifferentiableAt two_ne_zero)
    ((hW.contMDiffAt (hs.mem_nhds hz)).mdifferentiableAt two_ne_zero))

/-- The bracket definition evaluated on test fields. No symmetry of the
connection is needed. -/
lemma lieDerivativeConnection_apply (hX : CMDiffAt 2 (T% X) x)
    (hY : MDiffAt (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    cov.lieDerivativeConnection X x (Y x) (Z x) =
      mlieBracket I X (fun y ↦ cov Z y (Y y)) x -
        cov Z x (mlieBracket I X Y x) - cov (mlieBracket I X Z) x (Y x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have : IsManifold I (((2 : ℕ∞) : ℕ∞ω) + 1) M := .of_le (n := 3) (by norm_num)
  have hx := hX.mdifferentiableAt two_ne_zero
  have hz := hZ.mdifferentiableAt two_ne_zero
  have ha := cov.mdifferentiableAt_lieEnd hX
  have hb := (hX.mlieBracket_vectorField (m := 1) hZ (by norm_num)).mdifferentiableAt
    one_ne_zero
  have hc := ha.clm_bundle_apply hz
  have he : cov (fun y ↦ cov Z y (X y)) x =
      cov (mlieBracket I X Z) x + cov (fun y ↦ cov.lieEnd X y (Z y)) x := by
    rw [← cov.isCovariantDerivativeOnUniv.add hb hc]
    apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hZ hx) (mdifferentiableAt_add_section hb hc) univ_mem
    have hn := (by norm_num : (2 : ℕ∞ω) ≠ ∞)
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds hn).mp hZ,
      (contMDiffAt_iff_contMDiffAt_nhds hn).mp hX] with y hy hxy
    rw [Pi.add_apply, cov.lieEnd_apply (hxy.mdifferentiableAt two_ne_zero)
      (hy.mdifferentiableAt two_ne_zero), add_sub_cancel]
  rw [lieDerivativeConnection, add_apply, add_apply, cov.curvatureTensor_apply hx hY hZ,
    curvature_apply, cov.homBundle_apply cov ha hz, he, add_apply,
    cov.lieEnd_apply hx (cov.mdifferentiableAt_apply hZ hY)]
  abel

/-- Infinitesimal preservation of an affine connection. -/
@[expose] def IsAffineField (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1] (X : Π x : M, TangentSpace I x) : Prop :=
  CMDiff 2 (T% X) ∧ cov.lieDerivativeConnection X = 0

/-- Infinitesimal projective equation with a specified one-form. No potential
is part of this condition. -/
@[expose] def IsProjectiveWith (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1] (X : Π x : M, TangentSpace I x)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  CMDiff 2 (T% X) ∧ ∀ x u v,
    cov.lieDerivativeConnection X x u v = α x u • v + α x v • u

/-- Infinitesimal affine symmetries have zero projective one-form, and conversely. -/
@[simp] lemma isProjectiveWith_zero :
    cov.IsProjectiveWith X 0 ↔ cov.IsAffineField X := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h x u v ↦ ?_⟩
  · ext x u v
    simpa using h x u v
  · simp [h]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The acceleration varies linearly with the connection. In particular
the alternating part of the perturbation is invisible on every curve. -/
lemma accelerationWithin_addOneForm {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Π x, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hγ : ContinuousWithinAt γ s t) :
    (cov.addOneForm A).accelerationWithin γ s t = cov.accelerationWithin γ s t +
      A (γ t) (velocityWithin I γ s t).2 (velocityWithin I γ s t).2 := by
  rw [accelerationWithin_eq_symmL_add _ hγ, accelerationWithin_eq_symmL_add _ hγ]
  simp only [addOneForm, TangentBundle.symmL_trivializationAt_self, add_assoc]
  rfl

/-- Infinitesimal projective collineations, expressed along the original
affine geodesics. The change in acceleration under the Lie derivative of
the connection is radial with the indicated coefficient. This condition
does not constrain the alternating part of the Lie derivative. -/
@[expose] def IsProjectiveOnGeodesicsWith
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1] (X : Π x : M, TangentSpace I x)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  CMDiff 2 (T% X) ∧ ∀ (γ : ℝ → M) (s : Set ℝ), cov.IsGeodesicOn γ s → ∀ t ∈ s,
    (cov.addOneForm (cov.lieDerivativeConnection X)).accelerationWithin γ s t =
      (2 * α (γ t) (velocityWithin I γ s t).2) • (velocityWithin I γ s t).2

variable {α β : Π x : M, TangentSpace I x →L[ℝ] ℝ}

/-- The geodesic condition is exactly the diagonal equation. At corners
the open family of inward initial data determines this quadratic identity. -/
lemma isProjectiveOnGeodesicsWith_iff_diagonal :
    cov.IsProjectiveOnGeodesicsWith X α ↔ CMDiff 2 (T% X) ∧ ∀ x v,
      cov.lieDerivativeConnection X x v v = (2 * α x v) • v := by
  refine and_congr_right fun _ ↦ ⟨fun h x v ↦ ?_, fun h γ s hg t ht ↦ ?_⟩
  · obtain ⟨u, hu⟩ := cov.exists_eventually_isGeodesicOn_Icc
      (cov.continuousOn_connectionCoeff_target x)
    let L := cov.lieDerivativeConnection X
    let D : E →ₗ[ℝ] E →ₗ[ℝ] E := (L x).toLinearMap₁₂
    let B : E →ₗ[ℝ] E →ₗ[ℝ] E :=
      (LinearMap.lsmul ℝ E).comp ((2 : ℝ) • (α x).toLinearMap)
    have hq : ∀ᶠ w : E in 𝓝 u, L x w w = B w w := by
      filter_upwards [hu] with w hw
      obtain ⟨T, hT, γ, hv, hg⟩ := hw
      have h₀ := Set.left_mem_Icc.mpr hT.le
      have he := h γ _ hg 0 h₀
      rw [accelerationWithin_addOneForm _ _ (hg.continuousOn _ h₀),
        (isGeodesicOn_iff_accelerationWithin_eq_zero.mp hg).2 _ h₀, zero_add] at he
      let P := fun q : TangentBundle I M ↦ L q.1 q.2 q.2 = (2 * α q.1 q.2) • q.2
      have hp : P (velocityWithin I γ (Set.Icc 0 T) 0) := he
      rw [hv] at hp
      exact hp
    apply Module.eval_apply_injective (V := E) ℝ
    ext f
    exact MultilinearMap.diag_eq_of_mem_nhds (V := E) (w := u)
      (T := f.compMultilinearMap (MultilinearMap.ofBilinear D))
      (U := f.compMultilinearMap (MultilinearMap.ofBilinear B))
      (hq.mono fun _ hw ↦ congrArg f hw) v
  · rw [accelerationWithin_addOneForm _ _ (hg.continuousOn _ ht),
      (isGeodesicOn_iff_accelerationWithin_eq_zero.mp hg).2 _ ht, zero_add]
    exact h _ _

/-- Zero radial coefficient means that even the affine parameters are
preserved to first order. The connection itself may vary by an alternating tensor. -/
@[simp] lemma isProjectiveOnGeodesicsWith_zero :
    cov.IsProjectiveOnGeodesicsWith X 0 ↔
      CMDiff 2 (T% X) ∧ ∀ x v, cov.lieDerivativeConnection X x v v = 0 := by
  simp [isProjectiveOnGeodesicsWith_iff_diagonal]

/-- The full pure-trace equation is the infinitesimal geodesic condition
together with symmetry of the Lie derivative. Polarization accounts for
the extra condition when torsion is allowed. -/
lemma isProjectiveWith_iff_geodesics_and_symm :
    cov.IsProjectiveWith X α ↔ cov.IsProjectiveOnGeodesicsWith X α ∧
      ∀ x u v, cov.lieDerivativeConnection X x u v = cov.lieDerivativeConnection X x v u := by
  rw [isProjectiveOnGeodesicsWith_iff_diagonal]
  constructor
  · rintro ⟨hX, h⟩
    exact ⟨⟨hX, fun x v ↦ by rw [h, two_mul, add_smul]⟩,
      fun x u v ↦ by rw [h, h, add_comm]⟩
  rintro ⟨⟨hX, h⟩, hs⟩
  refine ⟨hX, fun x u v ↦ ?_⟩
  have he := h x (u + v)
  simp only [map_add, add_apply, h, hs x v u, mul_add, add_smul, smul_add] at he
  apply smul_right_injective (TangentSpace I x) (two_ne_zero : (2 : ℝ) ≠ 0)
  dsimp only
  rw [smul_add, ← mul_smul, ← mul_smul, two_smul ℝ]
  exact add_left_cancel (a := (2 * α x u) • u + (2 * α x v) • v) (by
    calc
      _ = ((2 * α x u) • u + cov.lieDerivativeConnection X x u v) +
          (cov.lieDerivativeConnection X x u v + (2 * α x v) • v) := by abel
      _ = _ := he
      _ = _ := by abel)

/-- The geodesic equation alone determines the projective one-form. -/
lemma IsProjectiveOnGeodesicsWith.unique (hα : cov.IsProjectiveOnGeodesicsWith X α)
    (hβ : cov.IsProjectiveOnGeodesicsWith X β) : α = β := by
  ext x u
  by_cases hu : u = 0
  · simp [hu]
  have h := ((isProjectiveOnGeodesicsWith_iff_diagonal.mp hα).2 x u).symm.trans
    ((isProjectiveOnGeodesicsWith_iff_diagonal.mp hβ).2 x u)
  exact mul_left_cancel₀ two_ne_zero (smul_left_injective ℝ hu h)

/-- The projective one-form is unique, even in dimension zero. -/
lemma IsProjectiveWith.unique (hα : cov.IsProjectiveWith X α)
    (hβ : cov.IsProjectiveWith X β) : α = β :=
  (isProjectiveWith_iff_geodesics_and_symm.mp hα).1.unique
    (isProjectiveWith_iff_geodesics_and_symm.mp hβ).1

/-- Recover the projective coefficient by contraction of the full equation. -/
lemma IsProjectiveWith.trace (h : cov.IsProjectiveWith X α) (x : M) (u : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (cov.lieDerivativeConnection X x u).toLinearMap =
      (Module.finrank ℝ E + 1 : ℝ) * α x u := by
  have he : (cov.lieDerivativeConnection X x u).toLinearMap =
      α x u • LinearMap.id + (α x).toLinearMap.smulRight u := by
    ext v
    exact h.2 x u v
  rw [he, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, smul_eq_mul,
    add_mul, one_mul, mul_comm]
  rfl

end CovariantDerivative

namespace PseudoRiemannian

open CovariantDerivative NormedSpace PseudoInnerProductSpace
open scoped Manifold

attribute [local instance] tangentPseudoInnerProductSpace

/-- On a vector space with any constant nondegenerate symmetric metric the
intrinsic Killing fields are exactly the translations plus skew linear maps.
The regularity in `IsKilling` suffices. -/
lemma isKilling_iff_exists_affine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [PseudoInnerProductSpace ℝ V]
    {Y : Π x : V, TangentSpace 𝓘(ℝ, V) x} :
    IsKilling 𝓘(ℝ, V) Y ↔ ∃ (A : V →L[ℝ] V) (b : V),
      (∀ v w, pseudoInner ℝ (A v) w + pseudoInner ℝ v (A w) = 0) ∧
        ∀ x, fromTangentSpace (𝕜 := ℝ) x (Y x) = A x + b := by
  let f := fun y : V ↦ fromTangentSpace (𝕜 := ℝ) y (Y y)
  rw [isKilling_iff_cov isPseudoMetricCompatible_trivialTangent torsion_trivialTangent_eq_zero]
  constructor
  · rintro ⟨hd, hk⟩
    have hf : Differentiable ℝ f := fun x ↦
      TangentBundle.mdifferentiableAt_section_model_space_iff.mp (hd x)
    have hs (x : V) (_ : x ∈ Set.univ) (v w : V) :
        pseudoInner ℝ (fderiv ℝ f x v) w + pseudoInner ℝ (fderiv ℝ f x w) v = 0 := by
      have h := hk x ((fromTangentSpace (𝕜 := ℝ) x).symm v)
        ((fromTangentSpace (𝕜 := ℝ) x).symm w)
      rw [trivialTangent_apply, trivialTangent_apply] at h
      rw [real_pseudoInner_comm v]
      exact h
    obtain ⟨A, b, hA, he⟩ := isOpen_univ.exists_affine_of_fderiv_skew isPreconnected_univ
      (B := pseudoInnerSL (𝕜 := ℝ) (E := V)) injective_pseudoInnerSL hf.differentiableOn hs
    refine ⟨A, b, fun v w ↦ ?_, fun x ↦ (he x (Set.mem_univ _)).2⟩
    rw [real_pseudoInner_comm (A w) v]
    exact hA v w
  · rintro ⟨A, b, hA, he⟩
    have hf (x : V) : HasFDerivAt f A x := by
      have h : f = fun y ↦ A y + b := funext he
      rw [h]
      exact A.hasFDerivAt.add_const b
    refine ⟨fun x ↦ TangentBundle.mdifferentiableAt_section_model_space_iff.mpr
      (hf x).differentiableAt, fun x u v ↦ ?_⟩
    rw [trivialTangent_apply, trivialTangent_apply, (hf x).fderiv]
    exact hA (fromTangentSpace (𝕜 := ℝ) x u) (fromTangentSpace (𝕜 := ℝ) x v)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [PseudoInnerProductSpace ℝ V]

/-- Every flat Killing field has the same linear part at every base point.
Its value and derivative at zero recover the field. -/
lemma IsKilling.flat_jet {Y : Π x : V, TangentSpace 𝓘(ℝ, V) x}
    (h : IsKilling 𝓘(ℝ, V) Y) :
    let f := fun x ↦ fromTangentSpace (𝕜 := ℝ) x (Y x)
    LinearMap.IsSkewAdjoint (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm (fderiv ℝ f 0) ∧
    ∀ x, HasFDerivAt f (fderiv ℝ f 0) x ∧ f x = fderiv ℝ f 0 x + f 0 := by
  intro f
  obtain ⟨A, b, hA, he⟩ := isKilling_iff_exists_affine.mp h
  have hd (x) : HasFDerivAt f A x := by
    have he' : f = fun y ↦ A y + b := funext he
    rw [he']
    exact A.hasFDerivAt.add_const b
  rw [(hd 0).fderiv]
  refine ⟨isSkewAdjoint_toBilinForm_iff.mpr fun v w ↦ eq_neg_of_add_eq_zero_left (hA v w),
    fun x ↦ ⟨hd x, ?_⟩⟩
  have h₀ : f 0 = b := by simpa using he 0
  rw [h₀]
  exact he x

variable (V) in
/-- The canonical flat classification by linear and translation parts.
Both parts are recovered by evaluation of the first jet at the origin. -/
@[expose] def flatKillingEquiv :
    {Y : Π x : V, TangentSpace 𝓘(ℝ, V) x // IsKilling 𝓘(ℝ, V) Y} ≃
      {A : V →L[ℝ] V // LinearMap.IsSkewAdjoint
        (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm A} × V where
  toFun Y := (⟨_, Y.2.flat_jet.1⟩, fromTangentSpace (𝕜 := ℝ) 0 (Y.1 0))
  invFun q := ⟨fun x ↦ (fromTangentSpace (𝕜 := ℝ) x).symm (q.1.1 x + q.2),
    isKilling_iff_exists_affine.mpr ⟨q.1.1, q.2, fun v w ↦
      by rw [isSkewAdjoint_toBilinForm_iff.mp q.1.2 v w, neg_add_cancel],
      fun x ↦ (fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply _⟩⟩
  left_inv Y := Subtype.ext (funext fun x ↦ (fromTangentSpace (𝕜 := ℝ) x).injective
    (((fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply _).trans (Y.2.flat_jet.2 x).2.symm))
  right_inv q := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact (q.1.1.hasFDerivAt.add_const q.2).fderiv
    · exact (congrArg (· + q.2) (map_zero q.1.1)).trans (zero_add _)

variable (Y Z : {Y : Π x : V, TangentSpace 𝓘(ℝ, V) x // IsKilling 𝓘(ℝ, V) Y})

/-- The linear component is the derivative at zero. -/
@[simp] lemma flatKillingEquiv_fst :
    (flatKillingEquiv V Y).1.1 =
      fderiv ℝ (fun x ↦ fromTangentSpace (𝕜 := ℝ) x (Y.1 x)) 0 := rfl

/-- The translation component is the value at zero. -/
@[simp] lemma flatKillingEquiv_snd :
    (flatKillingEquiv V Y).2 = fromTangentSpace (𝕜 := ℝ) 0 (Y.1 0) := rfl

/-- Recover the value of the field at any point from its two components. -/
@[simp] lemma flatKillingEquiv_symm_apply
    (A : {A : V →L[ℝ] V // LinearMap.IsSkewAdjoint
      (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm A}) (b x : V) :
    fromTangentSpace (𝕜 := ℝ) x (((flatKillingEquiv V).symm (A, b)).1 x) =
      A.1 x + b := rfl

/-- Flat Killing fields are analytic. -/
lemma IsKilling.contMDiff_flat {Y : Π x : V, TangentSpace 𝓘(ℝ, V) x}
    (h : IsKilling 𝓘(ℝ, V) Y) (n : ℕ∞ω) : CMDiff n (T% Y) := by
  obtain ⟨A, b, -, he⟩ := isKilling_iff_exists_affine.mp h
  refine contMDiff_vectorSpace_iff_contDiff.mpr ?_
  have h' : (fun x ↦ fromTangentSpace (𝕜 := ℝ) x (Y x)) = fun x ↦ A x + b := funext he
  suffices ContDiff ℝ n (fun x ↦ fromTangentSpace (𝕜 := ℝ) x (Y x)) from this
  rw [h']
  exact A.contDiff.add contDiff_const

/-- In affine coordinates the bracket is the semidirect product bracket with
the vector-field sign convention `[Y,Z] = DZ Y - DY Z`. -/
lemma flatKillingEquiv_bracket (x : V) :
    let A := (flatKillingEquiv V Y).1.1
    let B := (flatKillingEquiv V Z).1.1
    fromTangentSpace (𝕜 := ℝ) x (mlieBracket 𝓘(ℝ, V) Y.1 Z.1 x) =
      (B.comp A - A.comp B) x +
        (B (flatKillingEquiv V Y).2 - A (flatKillingEquiv V Z).2) := by
  intro A B
  let f := fun x ↦ fromTangentSpace (𝕜 := ℝ) x (Y.1 x)
  let g := fun x ↦ fromTangentSpace (𝕜 := ℝ) x (Z.1 x)
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  suffices lieBracketWithin ℝ f g Set.univ x = (B.comp A - A.comp B) x +
      (B (f 0) - A (g 0)) from this
  rw [lieBracketWithin_univ]
  suffices fderiv ℝ g x (f x) - fderiv ℝ f x (g x) =
      (B.comp A - A.comp B) x + (B (f 0) - A (g 0)) from this
  have hf : HasFDerivAt f A x := (Y.2.flat_jet.2 x).1
  have hg : HasFDerivAt g B x := (Z.2.flat_jet.2 x).1
  have hfx : f x = A x + f 0 := (Y.2.flat_jet.2 x).2
  have hgx : g x = B x + g 0 := (Z.2.flat_jet.2 x).2
  rw [hf.fderiv, hg.fderiv, hfx, hgx, map_add, map_add, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  abel

variable (V) in
/-- On the existing Lie algebra of Killing fields the classification is linear.
The bracket in these coordinates is computed by `flatKillingEquiv_bracket`. -/
@[expose] def flatKillingLinearEquiv (n : ℕ∞ω) [Fact (minSmoothness ℝ ∞ ≤ n)] :
    killingFields (I := 𝓘(ℝ, V)) (M := V) (n := n) ≃ₗ[ℝ]
      (pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.skewAdjointSubmodule × V where
  toFun X :=
    let q := flatKillingEquiv V ⟨X.1, X.2⟩
    (⟨q.1.1.toLinearMap, (LinearMap.mem_skewAdjointSubmodule _).mpr q.1.2⟩, q.2)
  invFun q :=
    let X := (flatKillingEquiv V).symm (⟨LinearMap.toContinuousLinearMap q.1.1,
        (LinearMap.mem_skewAdjointSubmodule _).mp q.1.2⟩, q.2)
    ⟨⟨X.1, X.2.contMDiff_flat n⟩, X.2⟩
  left_inv X := by
    refine Subtype.ext (ContMDiffSection.ext fun x ↦ ?_)
    exact congrFun (congrArg Subtype.val
      ((flatKillingEquiv V).symm_apply_apply ⟨X.1, X.2⟩)) x
  right_inv q := by
    have h := (flatKillingEquiv V).apply_symm_apply
      (⟨LinearMap.toContinuousLinearMap q.1.1,
        (LinearMap.mem_skewAdjointSubmodule _).mp q.1.2⟩, q.2)
    have h₁ := congrArg (fun z ↦ z.1.1.toLinearMap) h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h₁) h₂
  map_add' X Z := by
    have hX := ((mem_killingFields X.1).mp X.2).flat_jet.2 0 |>.1
    have hZ := ((mem_killingFields Z.1).mp Z.2).flat_jet.2 0 |>.1
    exact Prod.ext (Subtype.ext (congrArg ContinuousLinearMap.toLinearMap
      (hX.add hZ).fderiv)) rfl
  map_smul' c X := by
    have hX := ((mem_killingFields X.1).mp X.2).flat_jet.2 0 |>.1
    exact Prod.ext (Subtype.ext (congrArg ContinuousLinearMap.toLinearMap
      (hX.const_smul c).fderiv)) rfl

/-- The linear classification reads the derivative and value at the origin. -/
@[simp] lemma flatKillingLinearEquiv_apply {n : ℕ∞ω} [Fact (minSmoothness ℝ ∞ ≤ n)]
    (X : killingFields (I := 𝓘(ℝ, V)) (M := V) (n := n)) :
    ((flatKillingLinearEquiv V n X).1.1, (flatKillingLinearEquiv V n X).2) =
      ((flatKillingEquiv V ⟨X.1, X.2⟩).1.1.toLinearMap, (flatKillingEquiv V ⟨X.1, X.2⟩).2) :=
  rfl

/-- The Lie bracket of Killing fields has the opposite commutator as linear part
and the corresponding action on translations. -/
lemma flatKillingLinearEquiv_lie {n : ℕ∞ω} [Fact (minSmoothness ℝ ∞ ≤ n)]
    (X Z : killingFields (I := 𝓘(ℝ, V)) (M := V) (n := n)) :
    let A := (flatKillingLinearEquiv V n X).1.1
    let B := (flatKillingLinearEquiv V n Z).1.1
    (flatKillingLinearEquiv V n ⁅X, Z⁆).1.1 = B * A - A * B ∧
    (flatKillingLinearEquiv V n ⁅X, Z⁆).2 =
      B (flatKillingLinearEquiv V n X).2 - A (flatKillingLinearEquiv V n Z).2 := by
  let Y := (⟨X.1, X.2⟩ : {Y // IsKilling 𝓘(ℝ, V) (M := V) Y})
  let W := (⟨Z.1, Z.2⟩ : {Y // IsKilling 𝓘(ℝ, V) (M := V) Y})
  let A := (flatKillingEquiv V Y).1.1
  let B := (flatKillingEquiv V W).1.1
  let c := B (flatKillingEquiv V Y).2 - A (flatKillingEquiv V W).2
  let f := fun x ↦ fromTangentSpace (𝕜 := ℝ) x (mlieBracket 𝓘(ℝ, V) Y.1 W.1 x)
  have he : f = fun x ↦ (B.comp A - A.comp B) x + c := funext (flatKillingEquiv_bracket Y W)
  have hd : HasFDerivAt f (B.comp A - A.comp B) 0 := by
    rw [he]
    exact (B.comp A - A.comp B).hasFDerivAt.add_const c
  have h₀ : f 0 = c := by rw [he]; simp
  exact ⟨congrArg ContinuousLinearMap.toLinearMap hd.fderiv, h₀⟩

end PseudoRiemannian
