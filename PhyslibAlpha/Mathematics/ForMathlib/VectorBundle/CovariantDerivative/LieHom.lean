/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.TensorLie

/-!
# Lie differentiation on mixed tensor bundles

Use iterated Hom bundles, with `CovariantDerivative.homBundle` for the connection.

## i. Overview

The order zero term `A = ∇_X - 𝓛_X` is zero on scalars and
`CovariantDerivative.lieEnd` on vectors. On Hom bundles it acts by postcomposition
minus precomposition. Both operations iterate on the same bundles, in particular on
duals and all mixed tensor powers.

## ii. Key results

* `CovariantDerivative.lieHom_apply` gives the derivation rule for evaluation.
* `CovariantDerivative.lieHom_flip` interchanges inputs from different bundles.
* `CovariantDerivative.trace_lieHom` gives naturality under contraction.
* `lieDerivativeTensor_one_eq_lieHom` and `lieDerivativeTensor_two_eq_lieHom`
  identify the two lowest positive covariant ranks with the Hom action.
* `CovariantDerivative.lieHom_tangent_apply` recovers the intrinsic bracket formula.

## iii. Table of contents

- A. Lie differentiation on mixed tensor bundles

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.TensorLie`
-/

/-!
## A. Lie differentiation on mixed tensor bundles
-/

public noncomputable section

open Bundle VectorField
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The infinitesimal action of the source and target endomorphisms on Hom. -/
@[expose] def ContinuousLinearMap.homEnd
    {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul 𝕜 W]
    (A : V →L[𝕜] V) (B : W →L[𝕜] W) :
    (V →L[𝕜] W) →L[𝕜] (V →L[𝕜] W) :=
  B.postcomp V - A.precomp W

/-- The order zero action on a linear map, evaluated on a vector. -/
@[simp] lemma ContinuousLinearMap.homEnd_apply
    {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul 𝕜 W]
    (A : V →L[𝕜] V) (B : W →L[𝕜] W) (φ : V →L[𝕜] W) (v : V) :
    A.homEnd B φ v = B (φ v) - φ (A v) := rfl

/-- The simultaneous action on source and target fixes the identity to first order. -/
@[simp] lemma ContinuousLinearMap.homEnd_id
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] (A : V →L[𝕜] V) :
    A.homEnd A (ContinuousLinearMap.id 𝕜 V) = 0 := by
  ext v
  simp

/-- The infinitesimal Hom action is a derivation for composition. -/
lemma ContinuousLinearMap.homEnd_comp
    {V W U : Type*} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul 𝕜 W]
    [AddCommGroup U] [Module 𝕜 U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [ContinuousSMul 𝕜 U]
    (A : V →L[𝕜] V) (B : W →L[𝕜] W) (C : U →L[𝕜] U)
    (f : V →L[𝕜] W) (g : W →L[𝕜] U) :
    A.homEnd C (g.comp f) = (B.homEnd C g).comp f + g.comp (A.homEnd B f) := by
  ext v
  simp only [homEnd_apply, ContinuousLinearMap.comp_apply, add_apply, map_sub]
  abel

namespace CovariantDerivative

section General

variable [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [FiberBundle G W] [VectorBundle 𝕜 G W]
  (D : CovariantDerivative I F V) (D' : CovariantDerivative I G W) {x : M}

/-- The induced directional derivative for actions `D_u - A` and `D'_u - B`.
For Lie derivatives these are the two order zero corrections. -/
@[expose] def lieHom (φ : Π y, V y →L[𝕜] W y) (x : M) (u : TangentSpace I x)
    (A : V x →L[𝕜] V x) (B : W x →L[𝕜] W x) : V x →L[𝕜] W x :=
  (D.homBundle D') φ x u - A.homEnd B (φ x)

/-- Evaluation contracts a covariant and a contravariant index. This identity
determines the action on Hom from the actions on its source and target. -/
lemma lieHom_apply {φ : Π y, V y →L[𝕜] W y} {v : Π y, V y}
    (hφ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] G)
      (E := fun y ↦ V y →L[𝕜] W y) y (φ y)) x)
    (hv : MDiffAt (T% v) x) (u : TangentSpace I x)
    (A : V x →L[𝕜] V x) (B : W x →L[𝕜] W x) :
    D.lieHom D' φ x u A B (v x) =
      D' (fun y ↦ φ y (v y)) x u - B (φ x (v x)) - φ x (D v x u - A (v x)) := by
  rw [lieHom, sub_apply, D.homBundle_apply D' hφ hv]
  simp only [ContinuousLinearMap.homEnd, sub_apply, ContinuousLinearMap.postcomp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

/-- The infinitesimal commutator is traceless. Hence contraction commutes with
Lie differentiation, for every choice of frame action. -/
lemma trace_lieHom {φ : Π y, V y →L[𝕜] V y}
    (hφ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F)
      (E := fun y ↦ V y →L[𝕜] V y) y (φ y)) x)
    (u : TangentSpace I x) (A : V x →L[𝕜] V x) :
    LinearMap.trace 𝕜 (V x) (D.lieHom D φ x u A A).toLinearMap =
      mvfderiv I (fun y ↦ LinearMap.trace 𝕜 (V y) (φ y).toLinearMap) x u := by
  have : FiniteDimensional 𝕜 (V x) := VectorBundle.finiteDimensional 𝕜 F V x
  rw [D.mvfderiv_trace hφ, lieHom, ContinuousLinearMap.homEnd, sub_apply]
  simp only [ContinuousLinearMap.postcomp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.toLinearMap_sub, map_sub]
  rw [sub_eq_self, sub_eq_zero]
  exact LinearMap.trace_comp_comm' (φ x).toLinearMap A.toLinearMap

section Flip

open FiberBundle ContinuousLinearMap
open scoped Topology

variable [FiniteDimensional 𝕜 G] [ContMDiffVectorBundle 1 G W I]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K]
  {Z : M → Type*} [TopologicalSpace (TotalSpace K Z)]
  [∀ x, AddCommGroup (Z x)] [∀ x, Module 𝕜 (Z x)] [∀ x, TopologicalSpace (Z x)]
  [∀ x, IsTopologicalAddGroup (Z x)] [∀ x, ContinuousSMul 𝕜 (Z x)]
  [FiberBundle K Z] [VectorBundle 𝕜 K Z] (D'' : CovariantDerivative I K Z)
  [∀ y, IsNormableSpace 𝕜 (V y)] [∀ y, IsNormableSpace 𝕜 (W y)]
  [∀ y, IsNormableSpace 𝕜 (Z y)]
  {φ : Π y, V y →L[𝕜] W y →L[𝕜] Z y}

omit [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 G] [CompleteSpace 𝕜]
  [ContMDiffVectorBundle 1 F V I] [ContMDiffVectorBundle 1 G W I]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)] in
/-- Transposition of two inputs of a bundle map preserves differentiability. -/
lemma _root_.MDifferentiableAt.clm_flip_bundle
    (hφ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] G →L[𝕜] K)
      (E := fun y ↦ V y →L[𝕜] W y →L[𝕜] Z y) y (φ y)) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' (G →L[𝕜] F →L[𝕜] K)
      (E := fun y ↦ W y →L[𝕜] V y →L[𝕜] Z y) y (φ y).flip) x := by
  rw [mdifferentiableAt_hom_bundle] at hφ ⊢
  let L := (ContinuousLinearMap.flipₗᵢ 𝕜 F G K).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨hφ.1, (L.mdifferentiableAt.comp x hφ.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x), (trivializationAt G W x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt G W x), (trivializationAt K Z x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt K Z x)] with y hV hW hZ
  ext w v
  dsimp only [Function.comp_apply, L, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_flipₗᵢ, ContinuousLinearMap.flip_apply]
  rw [inCoordinates_apply_eq₂ hW hV hZ, inCoordinates_apply_eq₂ hV hW hZ]
  rfl

/-- Adjacent inputs of an iterated Hom may be interchanged even for distinct bundles. -/
lemma homBundle_flip
    (u : TangentSpace I x) :
    D'.homBundle (D.homBundle D'') (fun y ↦ (φ y).flip) x u =
      (D.homBundle (D'.homBundle D'') φ x u).flip := by
  by_cases hφ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] G →L[𝕜] K)
      (E := fun y ↦ V y →L[𝕜] W y →L[𝕜] Z y) y (φ y)) x
  case neg =>
    have hn : ¬ MDiffAt (fun y ↦ TotalSpace.mk' (G →L[𝕜] F →L[𝕜] K)
        (E := fun y ↦ W y →L[𝕜] V y →L[𝕜] Z y) y (φ y).flip) x :=
      fun h ↦ hφ h.clm_flip_bundle
    ext w v
    simp [homBundle, IsCovariantDerivativeOn.homBundleAt, hn, hφ]
  ext w v
  have hw := mdifferentiableAt_extend I G w
  have hv := mdifferentiableAt_extend I F v
  have h := D'.homBundle_homBundle_apply D D'' hφ.clm_flip_bundle hw hv u
  have h' := D.homBundle_homBundle_apply D' D'' hφ hv hw u
  simp only [extend_apply_self, ContinuousLinearMap.flip_apply] at h h'
  rw [ContinuousLinearMap.flip_apply, h, h', sub_right_comm]

/-- Lie differentiation commutes with transposition of arbitrary adjacent slots.
The last bundle can itself be any iterated Hom. -/
lemma lieHom_flip
    (u : TangentSpace I x)
    (A : V x →L[𝕜] V x) (B : W x →L[𝕜] W x) (C : Z x →L[𝕜] Z x) :
    D'.lieHom (D.homBundle D'') (fun y ↦ (φ y).flip) x u B (A.homEnd C) =
      (D.lieHom (D'.homBundle D'') φ x u A (B.homEnd C)).flip := by
  rw [lieHom, lieHom, D.homBundle_flip D' D'']
  ext w v
  simp only [homEnd, sub_apply, postcomp_apply, precomp_apply, comp_apply, flip_apply]
  abel

end Flip

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  {X Y : Π x : M, TangentSpace I x} {x : M}

/-- For a covector, Lie differentiation agrees with the action on the dual Hom bundle. -/
lemma lieDerivativeTensor_one_eq_lieHom {α : Π y : M, TangentSpace I y →L[ℝ] ℝ}
    (hX : MDiffAt (T% X) x)
    (hα : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (α y)) x) :
    lieDerivativeTensor I X (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id ℝ)
        _ _ (0 : Fin 1) (α y).toLinearMap) x =
      MultilinearMap.ofSubsingleton (RingHom.id ℝ) _ _ 0
        (cov.lieHom (trivial I M ℝ) α x (X x) (cov.lieEnd X x) 0).toLinearMap := by
  rw [cov.lieDerivativeTensor_eq hX (mdifferentiableAt_tensorCoordinates_one_iff.mpr hα),
    cov.tensor_one_eq_homBundle]
  ext v
  rw [add_apply, MultilinearMap.sumInserts_apply, Fin.sum_univ_one]
  suffices cov.homBundle (trivial I M ℝ) α x (X x) (v 0) +
      α x (Function.update v 0 (cov.lieEnd X x (v 0)) 0) =
      cov.lieHom (trivial I M ℝ) α x (X x) (cov.lieEnd X x) 0 (v 0) from this
  simp only [Function.update_self,
    lieHom, ContinuousLinearMap.homEnd, sub_apply, ContinuousLinearMap.postcomp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, zero_apply]
  abel

/-- On every bilinear form, the bracket definition agrees with the iterated Hom action,
including both infinitesimal corrections. No symmetry or torsion condition is needed. -/
lemma lieDerivativeTensor_two_eq_lieHom
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hX : MDiffAt (T% X) x)
    (hB : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (B y)) x) :
    lieDerivativeTensor I X (fun y ↦ MultilinearMap.ofBilinear (B y).toLinearMap₁₂) x =
      MultilinearMap.ofBilinear (cov.lieHom (cov.homBundle (trivial I M ℝ)) B x (X x)
        (cov.lieEnd X x) ((cov.lieEnd X x).homEnd 0)).toLinearMap₁₂ := by
  rw [cov.lieDerivativeTensor_eq hX (mdifferentiableAt_tensorCoordinates_two_iff.mpr hB),
    cov.tensor_two_eq_homBundle]
  ext v
  simp only [add_apply, MultilinearMap.sumInserts_apply, Fin.sum_univ_two,
    MultilinearMap.ofBilinear_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    Function.update_self, Function.update_of_ne zero_ne_one, Function.update_of_ne one_ne_zero,
    ContinuousLinearMap.coe_coe, lieHom, ContinuousLinearMap.homEnd, sub_apply,
    ContinuousLinearMap.postcomp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, zero_apply]
  abel

/-- For tangent endomorphisms the Hom action is the bracket commutator. Both
corrections include torsion, so the result is independent of the connection. -/
lemma lieHom_tangent_apply {φ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    (hφ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y (φ y)) x)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.lieHom cov φ x (X x) (cov.lieEnd X x) (cov.lieEnd X x) (Y x) =
      mlieBracket I X (fun y ↦ φ y (Y y)) x - φ x (mlieBracket I X Y x) := by
  rw [cov.lieHom_apply cov hφ hY, cov.lieEnd_apply hX (hφ.clm_bundle_apply hY),
    cov.lieEnd_apply hX hY, sub_sub_cancel, sub_sub_cancel]

end CovariantDerivative
