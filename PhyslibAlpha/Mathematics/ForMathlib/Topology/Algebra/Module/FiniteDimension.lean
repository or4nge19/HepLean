/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Evaluation and inversion of continuous linear maps in finite dimension

On a finite-dimensional Hausdorff topological vector space over a complete nontrivially normed
field, the topology is the unique one (`LinearMap.continuous_of_finiteDimensional`).

## i. Overview

Two facts
that Mathlib states for normed spaces therefore hold for every such space, with its own topology
and no norm installed:

* evaluation `(f, v) ↦ f v` is jointly continuous when the source is finite-dimensional;
* the invertible maps form a neighbourhood of an invertible map, and
  `ContinuousLinearMap.inverse` is continuous there.

The first expands `v` in a basis; the second transports Mathlib's Banach-space results
(`ContinuousLinearMap.IsInvertible.eventually_nhds`,
`ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`) along the coordinate equivalences of
a basis. These are the statements needed on the fibres of a vector bundle, such as tangent spaces,
which are finite-dimensional but carry no norm; the inverse of a perturbed metric `g + s h` is the
motivating example.

## ii. Key results

* `ContinuousLinearEquiv.arrowCongr_eq_comp`, `ContinuousLinearMap.isInvertible_arrowCongr_iff`,
  `ContinuousLinearMap.inverse_eq_arrowCongr_symm_inverse`: inversion commutes with reading a map
  through continuous linear equivalences (any topological vector spaces).
* `ContinuousAt.clm_apply_of_finiteDimensional`: joint continuity of evaluation.
* `ContinuousLinearMap.IsInvertible.eventually_nhds_of_finiteDimensional`: invertibility is an
  open condition.
* `ContinuousLinearMap.IsInvertible.continuousAt_inverse_of_finiteDimensional`,
  `ContinuousAt.inverse_of_finiteDimensional`: continuity of inversion.
* `continuousAt_clm_apply_iff_of_finiteDimensional`: a family of maps is continuous at a point
  exactly when its values on each vector are.
* `ContinuousLinearMap.isInvertible_of_injective`: an injective continuous endomorphism of a
  finite-dimensional space is invertible.
* `LinearIndependent.exists_continuousLinearMap_apply_eq`: finitely many linearly independent
  continuous linear forms on a normed space have a continuous right inverse.

## iii. Table of contents

- A. Evaluation and inversion of continuous linear maps in finite dimension

## iv. References

* `Mathlib.Analysis.Calculus.ContDiff.Operations`
* `Mathlib.Analysis.Normed.Operator.BoundedLinearMaps`
* `Mathlib.Analysis.Normed.Module.FiniteDimension`
-/

/-!
## A. Evaluation and inversion of continuous linear maps in finite dimension
-/

public section

open Filter Topology Module

section Coordinates

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F E' F' : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]
  [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E']
  [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F'] [IsTopologicalAddGroup F']
  [ContinuousSMul 𝕜 F']

/-- Reading a map through continuous linear equivalences is composing with them. -/
lemma ContinuousLinearEquiv.arrowCongr_eq_comp (eE : E ≃L[𝕜] E') (eF : F ≃L[𝕜] F')
    (A : E →L[𝕜] F) :
    eE.arrowCongr eF A = (eF : F →L[𝕜] F').comp (A.comp (eE.symm : E' →L[𝕜] E)) := by
  ext v
  simp

/-- A map is invertible exactly when its reading through continuous linear equivalences is. -/
lemma ContinuousLinearMap.isInvertible_arrowCongr_iff (eE : E ≃L[𝕜] E') (eF : F ≃L[𝕜] F')
    (A : E →L[𝕜] F) : (eE.arrowCongr eF A).IsInvertible ↔ A.IsInvertible := by
  rw [ContinuousLinearEquiv.arrowCongr_eq_comp, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv]

/-- Inversion intertwined with continuous linear equivalences: `A⁻¹` is read from the
inverse of `e_F ∘ A ∘ e_E⁻¹`. -/
lemma ContinuousLinearMap.inverse_eq_arrowCongr_symm_inverse [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [IsTopologicalAddGroup E'] [ContinuousSMul 𝕜 E'] (eE : E ≃L[𝕜] E')
    (eF : F ≃L[𝕜] F') (A : E →L[𝕜] F) :
    A.inverse = (eF.arrowCongr eE).symm (eE.arrowCongr eF A).inverse := by
  rw [ContinuousLinearEquiv.arrowCongr_eq_comp, ContinuousLinearMap.inverse_equiv_comp,
    ContinuousLinearMap.inverse_comp_equiv]
  ext v
  simp

end Coordinates

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]
  {X : Type*} [TopologicalSpace X]

/-- Evaluation is jointly continuous on a finite-dimensional source: if `f` and `g` are
continuous at `x`, so is `y ↦ f y (g y)`. Expanding `g y` in a basis reduces it to the
continuity of evaluation at a fixed vector. -/
lemma ContinuousAt.clm_apply_of_finiteDimensional {f : X → E →L[𝕜] F} {g : X → E} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) : ContinuousAt (fun y ↦ f y (g y)) x := by
  let b := Module.finBasis 𝕜 E
  have hexp (y : X) : f y (g y) = ∑ i, b.equivFunL (g y) i • f y (b i) := by
    calc f y (g y) = f y (∑ i, b.equivFun (g y) i • b i) := by rw [b.sum_equivFun]
      _ = _ := by
        simp only [map_sum, map_smul, Module.Basis.equivFunL_apply, Module.Basis.equivFun_apply]
  simp_rw [hexp]
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  refine ContinuousAt.smul ?_ ((continuous_eval_const (b i)).continuousAt.comp hf)
  exact (continuous_apply i).continuousAt.comp (b.equivFunL.continuous.continuousAt.comp hg)

variable [T2Space F] [FiniteDimensional 𝕜 F]

/-- Continuity of a family of maps is pointwise between finite-dimensional spaces, for their
native topologies: `f` is continuous at `x` exactly when every `y ↦ f y v` is. -/
lemma continuousAt_clm_apply_iff_of_finiteDimensional {f : X → E →L[𝕜] F} {x : X} :
    ContinuousAt f x ↔ ∀ v, ContinuousAt (fun y ↦ f y v) x := by
  refine ⟨fun hf v ↦ (continuous_eval_const v).continuousAt.comp hf, fun hf ↦ ?_⟩
  let eE := (Module.finBasis 𝕜 E).equivFunL
  let eF := (Module.finBasis 𝕜 F).equivFunL
  let Φ := eE.arrowCongr eF
  have h : ContinuousAt (fun y ↦ Φ (f y)) x := by
    rw [continuousAt_clm_apply]
    intro u
    simp only [Φ, ContinuousLinearEquiv.arrowCongr_apply]
    exact eF.continuous.continuousAt.comp (hf (eE.symm u))
  have hf' : f = Φ.symm ∘ fun y ↦ Φ (f y) := by
    funext y
    simp
  rw [hf']
  exact Φ.symm.continuous.continuousAt.comp h

/-- Invertibility is an open condition in finite dimension, for the native topology of the
spaces. -/
lemma ContinuousLinearMap.IsInvertible.eventually_nhds_of_finiteDimensional {A : E →L[𝕜] F}
    (hA : A.IsInvertible) : ∀ᶠ B in 𝓝 A, B.IsInvertible := by
  let eE := (Module.finBasis 𝕜 E).equivFunL
  let eF := (Module.finBasis 𝕜 F).equivFunL
  have h := ((ContinuousLinearMap.isInvertible_arrowCongr_iff eE eF A).mpr hA).eventually_nhds
  have hc : ContinuousAt (eE.arrowCongr eF) A := (eE.arrowCongr eF).continuous.continuousAt
  filter_upwards [hc.eventually h] with B hB
  exact (ContinuousLinearMap.isInvertible_arrowCongr_iff eE eF B).mp hB

/-- Inversion is continuous at an invertible map in finite dimension, for the native topology
of the spaces. -/
lemma ContinuousLinearMap.IsInvertible.continuousAt_inverse_of_finiteDimensional
    {A : E →L[𝕜] F} (hA : A.IsInvertible) :
    ContinuousAt (ContinuousLinearMap.inverse : (E →L[𝕜] F) → F →L[𝕜] E) A := by
  let eE := (Module.finBasis 𝕜 E).equivFunL
  let eF := (Module.finBasis 𝕜 F).equivFunL
  have hA' := (ContinuousLinearMap.isInvertible_arrowCongr_iff eE eF A).mpr hA
  have hinv : ContinuousAt ContinuousLinearMap.inverse (eE.arrowCongr eF A) :=
    (hA'.contDiffAt_map_inverse (n := 0)).continuousAt
  have h : (ContinuousLinearMap.inverse : (E →L[𝕜] F) → F →L[𝕜] E) =
      (eF.arrowCongr eE).symm ∘ ContinuousLinearMap.inverse ∘ eE.arrowCongr eF :=
    funext fun B ↦ ContinuousLinearMap.inverse_eq_arrowCongr_symm_inverse eE eF B
  rw [h]
  exact (eF.arrowCongr eE).symm.continuous.continuousAt.comp
    (hinv.comp (eE.arrowCongr eF).continuous.continuousAt)

/-- A family of maps continuous at `x` and invertible there has inverses continuous at `x`. -/
lemma ContinuousAt.inverse_of_finiteDimensional {f : X → E →L[𝕜] F} {x : X}
    (hf : ContinuousAt f x) (hx : (f x).IsInvertible) :
    ContinuousAt (fun y ↦ (f y).inverse) x :=
  hx.continuousAt_inverse_of_finiteDimensional.comp hf

/-- An injective continuous endomorphism of a finite-dimensional space over a complete field is
invertible. -/
lemma ContinuousLinearMap.isInvertible_of_injective {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
    {T : E →L[𝕜] E} (h : Function.Injective T) : T.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (T : E →ₗ[𝕜] E) h).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩


/-- Finitely many linearly independent continuous linear forms on a normed space over a complete
field have a continuous right inverse: `ℓ k (R w) = w k`. -/
lemma LinearIndependent.exists_continuousLinearMap_apply_eq {𝕜 E ι : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Finite ι] {ℓ : ι → E →L[𝕜] 𝕜} (hℓ : LinearIndependent 𝕜 ℓ) :
    ∃ R : (ι → 𝕜) →L[𝕜] E, ∀ w k, ℓ k (R w) = w k := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hℓ' : LinearIndependent 𝕜 (fun k ↦ (ℓ k : E →ₗ[𝕜] 𝕜)) :=
    hℓ.map' (ContinuousLinearMap.coeLM 𝕜)
      (LinearMap.ker_eq_bot.2 ContinuousLinearMap.coe_injective)
  let φ : E →L[𝕜] ι → 𝕜 := ContinuousLinearMap.pi ℓ
  have hrange : φ.range = ⊤ := by
    by_contra hne
    have hlt : LinearMap.range (φ : E →ₗ[𝕜] ι → 𝕜) < ⊤ := lt_top_iff_ne_top.2 hne
    obtain ⟨f, hf0, hker⟩ :=
      (LinearMap.range (φ : E →ₗ[𝕜] ι → 𝕜)).exists_le_ker_of_lt_top hlt
    let c : ι → 𝕜 := fun k ↦ f (Pi.single k 1)
    have hdep : ∑ k, c k • (ℓ k : E →ₗ[𝕜] 𝕜) = 0 := by
      ext x
      have hfx : f (φ x) = 0 := hker ⟨x, rfl⟩
      have hsum : f (φ x) = ∑ k, (φ x k) * c k := by
        conv_lhs => rw [← Finset.univ_sum_single (φ x)]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show Pi.single k (φ x k) = (φ x k) • Pi.single k (1 : 𝕜) by
          calc Pi.single k (φ x k)
              = Pi.single k ((φ x k) • (1 : 𝕜)) := by simp [smul_eq_mul]
            _ = (φ x k) • Pi.single k (1 : 𝕜) := Pi.single_smul' k (φ x k) (1 : 𝕜)]
        simp [map_smul, c]
      simp only [LinearMap.zero_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_pi', φ] at hfx hsum ⊢
      rw [hsum] at hfx
      simpa [c, mul_comm] using hfx
    have hc := (Fintype.linearIndependent_iff.mp hℓ') c hdep
    refine hf0 ?_
    apply LinearMap.ext
    intro w
    rw [← Finset.univ_sum_single w]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show Pi.single k (w k) = w k • Pi.single k (1 : 𝕜) by
      calc Pi.single k (w k)
          = Pi.single k (w k • (1 : 𝕜)) := by simp [smul_eq_mul]
        _ = w k • Pi.single k (1 : 𝕜) := Pi.single_smul' k (w k) (1 : 𝕜)]
    simp [map_smul, hc, c]
  obtain ⟨R, hR⟩ := φ.exists_rightInverse_of_surjective hrange
  refine ⟨R, fun w k ↦ ?_⟩
  have hwk : φ (R w) = w := by
    simpa [ContinuousLinearMap.comp_apply] using congrFun (congrArg DFunLike.coe hR) w
  simpa [φ, ContinuousLinearMap.pi_apply] using congrFun hwk k
