/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Conformal.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LeviCivitaVariation
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Gradient
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.VectorValued
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weyl connections and the Levi-Civita connection of a conformal metric

The tensor `weylTerm` takes the section first, as in `CovariantDerivative.addOneForm`.

## i. Overview

Its addition preserves torsion and changes the metric derivative by `-2α ⊗ g`.
These two properties determine the connection on differentiable germs.

The Koszul formula gives the same tensor for any nonzero scale `f` with
`df = 2 f α`. In particular `α = dφ` for `exp (2φ)` and `α = d log |Ω|` for `Ω²`.
No differentiability of the one-form is needed for these identities.

## ii. Key results

* `weylTerm`
* `IsPseudoMetricCompatible.derivPseudoMetricTensor_addOneForm_weylTerm`
* `difference_eq_zero_of_torsion_of_derivPseudoMetricTensor`
* `IsPseudoLeviCivitaConnection.difference_eq_weylTerm`

## iii. Table of contents

- A. Weyl connections and the Levi-Civita connection of a conformal metric

## iv. References

* `Mathlib.Analysis.SpecialFunctions.Log.Deriv`
-/

/-!
## A. Weyl connections and the Levi-Civita connection of a conformal metric
-/

public section

open Bundle FiberBundle PseudoInnerProductSpace PseudoRiemannian
open scoped Manifold ContDiff

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

/-- Weyl's symmetric correction tensor, with the direction in the second slot. -/
@[expose] noncomputable def weylTerm (α : V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ α.smulRight v + α v • ContinuousLinearMap.id ℝ V -
        (pseudoInnerSL (𝕜 := ℝ) v).smulRight (sharpL V α)
      map_add' := fun a b ↦ by ext u; simp; module
      map_smul' := fun c a ↦ by ext u; simp; module }

/-- Evaluation of the Weyl correction tensor. -/
lemma weylTerm_apply (α : V →L[ℝ] ℝ) (v u : V) :
    weylTerm α v u = α u • v + α v • u - pseudoInner ℝ v u • sharpL V α :=
  rfl

/-- Symmetry of the correction, independently of the exterior derivative of `α`. -/
lemma weylTerm_comm (α : V →L[ℝ] ℝ) (v u : V) : weylTerm α v u = weylTerm α u v := by
  rw [weylTerm_apply, weylTerm_apply, add_comm, real_pseudoInner_comm u v]

/-- The metric pairing of the correction. -/
lemma pseudoInner_weylTerm (α : V →L[ℝ] ℝ) (v u w : V) :
    pseudoInner ℝ (weylTerm α v u) w =
      α u * pseudoInner ℝ v w + α v * pseudoInner ℝ u w - pseudoInner ℝ v u * α w := by
  rw [weylTerm_apply, pseudoInner_sub_left, pseudoInner_add_left, real_pseudoInner_smul_left,
    real_pseudoInner_smul_left, real_pseudoInner_smul_left, pseudoInner_sharpL_left]

end PseudoInnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
section

variable [IsManifold I 1 M]
  {cov D : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} {x : M}

/-- A Weyl perturbation has the same regularity as the metric, connection and one-form. -/
lemma contMDiffCovariantDerivative_addOneForm_weylTerm {n : ℕ∞ω}
    [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)]
    [ContMDiffCovariantDerivative cov n]
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n (fun y ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y))) :
    ContMDiffCovariantDerivative (cov.addOneForm fun y ↦ weylTerm (α y)) n := by
  apply ContMDiffCovariantDerivative.addOneForm
  rw [← contMDiffOn_univ]
  refine contMDiffOn_hom_hom_section_of_apply (m := n) isOpen_univ fun s _ _ a ha b hb ↦ ?_
  have he (v : Π y : M, TangentSpace I y) (hv : CMDiff[s] n (T% v)) :
      CMDiff[s] n (fun y ↦ α y (v y)) := fun y hy ↦
    contMDiffWithinAt_section_iff.mp ((hα.contMDiffOn.clm_bundle_apply hv) y hy)
  simp only [weylTerm_apply]
  exact (((he b hb).smul_section ha).add_section ((he a ha).smul_section hb)).sub_section
    ((ha.pseudoInner_bundle hb).smul_section hα.contMDiffOn.sharpL_bundle)

end

variable [IsManifold I 2 M]
  {cov D : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} {x : M}

/-- Weyl perturbation preserves the torsion of any reference connection. -/
lemma torsion_addOneForm_weylTerm (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : Π y : M, TangentSpace I y →L[ℝ] ℝ) :
    (cov.addOneForm fun y ↦ weylTerm (α y)).torsion = cov.torsion :=
  funext fun _ ↦ cov.torsion_addOneForm_of_comm fun u v ↦ weylTerm_comm _ v u

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- A change of connection acts on each lower slot of the metric with a minus sign. -/
lemma derivPseudoMetricTensor_eq_sub_difference
    (cov D : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M)
    (u v w : TangentSpace I x) :
    D.derivPseudoMetricTensor x v w u = cov.derivPseudoMetricTensor x v w u -
      pseudoInner ℝ (D.difference cov x v u) w - pseudoInner ℝ v (D.difference cov x w u) := by
  rw [derivPseudoMetricTensor_apply_eq_extend, derivPseudoMetricTensor_apply_eq_extend,
    difference_apply_eq_extend, difference_apply_eq_extend, sub_apply, sub_apply,
    pseudoInner_sub_left, pseudoInner_sub_right]
  ring

/-- A Weyl connection satisfies `D g = -2α ⊗ g` in the native metric derivative. -/
lemma IsPseudoMetricCompatible.derivPseudoMetricTensor_addOneForm_weylTerm
    (hc : cov.IsPseudoMetricCompatible) (α : Π y : M, TangentSpace I y →L[ℝ] ℝ)
    (x : M) (u v w : TangentSpace I x) :
    (cov.addOneForm fun y ↦ weylTerm (α y)).derivPseudoMetricTensor x v w u =
      -2 * α x u * pseudoInner ℝ v w := by
  rw [cov.derivPseudoMetricTensor_eq_sub_difference, difference_addOneForm,
    (isPseudoMetricCompatible_iff_derivPseudoMetricTensor_eq_zero cov).mp hc,
    zero_apply, zero_apply, zero_apply, real_pseudoInner_comm (weylTerm _ w u) v,
    pseudoInner_weylTerm, pseudoInner_weylTerm, real_pseudoInner_comm v w,
    real_pseudoInner_comm u v, real_pseudoInner_comm u w]
  ring

/-- Uniqueness at a point with prescribed torsion and metric derivative. In particular
torsion-free Weyl connections with the same one-form agree on differentiable germs. -/
lemma difference_eq_zero_of_torsion_of_derivPseudoMetricTensor
    (ht : D.torsion x = cov.torsion x)
    (hg : D.derivPseudoMetricTensor x = cov.derivPseudoMetricTensor x) :
    D.difference cov x = 0 := by
  have he (a b c : TangentSpace I x) :
      pseudoInner ℝ (D.difference cov x b a) c + pseudoInner ℝ (D.difference cov x c a) b = 0 := by
    have h := cov.derivPseudoMetricTensor_eq_sub_difference D x a b c
    rw [hg, real_pseudoInner_comm (D.difference cov x c a) b] at h
    linarith
  have hs := difference_comm_of_torsion_eq ht
  ext v u
  apply eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ)
  intro w
  have h₁ := he u v w
  have h₂ := he v u w
  have h₃ := he w u v
  rw [hs v u] at h₂
  rw [hs w u, hs w v] at h₃
  linarith

/-- A torsion-free connection with Weyl derivative differs from Levi-Civita by `weylTerm α`. -/
lemma IsPseudoLeviCivitaConnection.difference_eq_weylTerm
    (hc : cov.IsPseudoLeviCivitaConnection) (ht : D.torsion x = 0)
    (hg : ∀ u v w, D.derivPseudoMetricTensor x v w u = -2 * α x u * pseudoInner ℝ v w) :
    D.difference cov x = weylTerm (α x) := by
  let A := fun y ↦ weylTerm (α y)
  have he : D.difference (cov.addOneForm A) x = 0 := by
    apply difference_eq_zero_of_torsion_of_derivPseudoMetricTensor
    · rw [ht, torsion_addOneForm_weylTerm, hc.torsion]; rfl
    · ext v w u
      rw [hg, hc.isPseudoMetricCompatible.derivPseudoMetricTensor_addOneForm_weylTerm]
  rw [← D.difference_add_difference (cov.addOneForm A) cov, he, zero_add, difference_addOneForm]

end CovariantDerivative
