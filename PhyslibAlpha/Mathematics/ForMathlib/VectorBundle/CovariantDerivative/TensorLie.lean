/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Tensor
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.HomTrace
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Lie differentiation of tensor fields

`VectorField.lieDerivativeTensor` uses only the bracket and a local frame.

## i. Overview

`CovariantDerivative.lieDerivativeTensor_eq` compares it with any connection,
  retaining torsion in every slot. The evaluation formula on differentiable test fields
  implies independence of the frame.

## ii. Key results

* `CovariantDerivative.tensor_domDomCongr` and `lieDerivativeTensor_domDomCongr`
  give naturality under permutations.

## iii. Table of contents

- A. Lie differentiation of tensor fields

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion`
-/

/-!
## A. Lie differentiation of tensor fields
-/

public noncomputable section

open Bundle FiberBundle Function Filter VectorField
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {n : ℕ} {X Y : Π x : M, TangentSpace I x} {x : M}
  {T : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ}

namespace VectorField

/-- Bracket with a field constant in the preferred frame at the base point,
as an endomorphism of its tangent space. -/
@[expose] def frameBracket (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    (X : Π x : M, TangentSpace I x) (x : M) : Module.End ℝ (TangentSpace I x) :=
  let e := trivializationAt E (TangentSpace I) x
  let W := fun (v : TangentSpace I x) (y : M) ↦
    e.symmL ℝ y (e.continuousLinearMapAt ℝ x v)
  have h (v) : MDiffAt (T% (W v)) x :=
    Trivialization.mdifferentiableAt_symmL_trivializationAt x _
  { toFun := fun v ↦ mlieBracket I X (W v) x
    map_add' := fun v w ↦ by
      have he : W (v + w) = W v + W w := by ext1; simp [W]
      rw [he, mlieBracket_add_right (h v) (h w)]
    map_smul' := fun c v ↦ by
      have he : W (c • v) = c • W v := by ext1; simp [W]
      rw [he, mlieBracket_const_smul_right (h v), RingHom.id_apply] }

/-- Lie differentiation on covariant tensor powers. The derivative of the components
is corrected by the brackets with the frame vectors. -/
@[expose] def lieDerivativeTensor (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    (X : Π x : M, TangentSpace I x)
    (T : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ) (x : M) :
    (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ :=
  let e := trivializationAt E (TangentSpace I) x
  (mvfderiv I (e.tensorCoordinates T) x (X x)).toMultilinearMap.compLinearMap
    (fun _ ↦ (e.continuousLinearMapAt ℝ x).toLinearMap) -
    (T x).sumInserts (frameBracket I X x)

end VectorField

namespace CovariantDerivative

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The order zero operator `∇_X - 𝓛_X` on vector fields. -/
@[expose] def lieEnd (X : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  cov X x + cov.torsion x (X x)

/-- The correction includes torsion for a general connection. -/
lemma lieEnd_apply (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.lieEnd X x (Y x) = cov Y x (X x) - mlieBracket I X Y x := by
  rw [lieEnd, add_apply, cov.torsion_apply hX hY]
  abel

/-- Comparison with the local connection matrix on the preferred frame. -/
lemma frameBracket_eq (hX : MDiffAt (T% X) x) (v : TangentSpace I x) :
    frameBracket I X x v =
      localConnectionForm I (trivializationAt E (TangentSpace I) x)
        cov.isCovariantDerivativeOn x v (X x) - cov.lieEnd X x v := by
  let e := trivializationAt E (TangentSpace I) x
  let w := e.continuousLinearMapAt ℝ x v
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hw : e.symmL ℝ x w = v := e.symmL_continuousLinearMapAt hx v
  have h := cov.lieEnd_apply hX
    (Trivialization.mdifferentiableAt_symmL_trivializationAt (I := I)
      (V := TangentSpace I) x w)
  rw [← localConnectionForm_symmL I e cov.isCovariantDerivativeOn hx, hw] at h
  rw [h, sub_sub_cancel]
  rfl

/-- The raw component formula needs no regularity of the tensor. It
splits the frame bracket into the connection matrix and the infinitesimal
action. For a nondifferentiable tensor the first two terms together may
differ from the intrinsic covariant derivative. -/
lemma lieDerivativeTensor_apply_in_frame (hX : MDiffAt (T% X) x)
    (v : Fin n → TangentSpace I x) :
    lieDerivativeTensor I X T x v =
      let e := trivializationAt E (TangentSpace I) x
      mvfderiv I (e.tensorCoordinates T) x (X x) (fun i ↦ e.continuousLinearMapAt ℝ x (v i)) -
        (∑ i, T x (Function.update v i
          (localConnectionForm I e cov.isCovariantDerivativeOn x (v i) (X x)))) +
        (T x).sumInserts (cov.lieEnd X x).toLinearMap v := by
  simp only [lieDerivativeTensor, sub_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.sumInserts_apply, cov.frameBracket_eq hX, MultilinearMap.map_update_sub,
    Finset.sum_sub_distrib, ContinuousLinearMap.coe_coe]
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  rfl

/-- **Difference of Lie and covariant differentiation.** The infinitesimal action
of `∇X + Tor(X, ·)` has one positive term for each covariant index. -/
lemma lieDerivativeTensor_eq (hX : MDiffAt (T% X) x)
    (hT : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates T) x) :
    lieDerivativeTensor I X T x =
      cov.tensor T x (X x) + (T x).sumInserts (cov.lieEnd X x).toLinearMap := by
  ext v
  rw [cov.lieDerivativeTensor_apply_in_frame hX, add_apply, cov.tensor_apply hT]

/-- The corrected expression is independent of the auxiliary connection
on every admissible germ, including in the presence of torsion. -/
lemma lieDerivativeTensor_eq_of_connection
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hX : MDiffAt (T% X) x)
    (hT : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates T) x) :
    cov.tensor T x (X x) + (T x).sumInserts (cov.lieEnd X x).toLinearMap =
      D.tensor T x (X x) + (T x).sumInserts (D.lieEnd X x).toLinearMap :=
  (cov.lieDerivativeTensor_eq hX hT).symm.trans (D.lieDerivativeTensor_eq hX hT)

/-- Bracket formula on differentiable arguments. All dependence on their derivatives
cancels, leaving a multilinear function of their values. -/
lemma lieDerivativeTensor_apply_section (hX : MDiffAt (T% X) x)
    (hT : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates T) x)
    {w : Fin n → Π y, TangentSpace I y} (hw : ∀ i, MDiffAt (T% (w i)) x) :
    lieDerivativeTensor I X T x (w · x) =
      mvfderiv I (fun y ↦ T y (w · y)) x (X x) -
        ∑ i, T x (update (w · x) i (mlieBracket I X (w i) x)) := by
  obtain ⟨cov⟩ := CovariantDerivative.nonempty I E (TangentSpace I : M → Type _)
  rw [cov.lieDerivativeTensor_eq hX hT, add_apply, cov.tensor_apply_section hT hw,
    MultilinearMap.sumInserts_apply]
  simp only [ContinuousLinearMap.coe_coe, fun i ↦ cov.lieEnd_apply hX (hw i),
    MultilinearMap.map_update_sub, Finset.sum_sub_distrib]
  abel

/-- Lie differentiation commutes with every permutation of the arguments. -/
lemma lieDerivativeTensor_domDomCongr
    (σ : Equiv.Perm (Fin n)) :
    lieDerivativeTensor I X (fun y ↦ (T y).domDomCongr σ) x =
      (lieDerivativeTensor I X T x).domDomCongr σ := by
  let e := trivializationAt E (TangentSpace I) x
  let L := (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ σ).toContinuousLinearEquiv
  have he : e.tensorCoordinates (fun y ↦ (T y).domDomCongr σ) = L ∘ e.tensorCoordinates T :=
    rfl
  have hd : mvfderiv I (L ∘ e.tensorCoordinates T) x (X x) =
      L (mvfderiv I (e.tensorCoordinates T) x (X x)) := by
    by_cases h : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ) (e.tensorCoordinates T) x
    · have h' := mvfderiv_comp_apply x L.toContinuousLinearMap.mdifferentiableAt h (X x)
      rw [mvfderiv_eq_fderiv, L.toContinuousLinearMap.fderiv] at h'
      exact h'
    · have hn := mt (L.comp_mdifferentiableAt_iff (I := I) (x := x)
        (f := e.tensorCoordinates T)).mp h
      simp only [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt h,
        mfderiv_zero_of_not_mdifferentiableAt hn, ContinuousLinearMap.comp_apply, zero_apply,
        map_zero]
  dsimp only [lieDerivativeTensor]
  unfold e at he hd
  rw [MultilinearMap.sumInserts_domDomCongr, he, hd]
  rfl

end CovariantDerivative
