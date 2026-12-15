/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Ricci
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Difference
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hom

/-!
# The curvature of a perturbed connection

Two `C¹` connections `∇` and `∇' = ∇ + D` on a vector bundle `V` have curvatures related by
the exact formula

## i. Overview

`R'(u, v)w = R(u, v)w + (∇_u D)(v, w) - (∇_v D)(u, w) + D(u, D(v, w)) - D(v, D(u, w))
  + D(T(u, v), w)`,

where `D(X, σ) = ∇'_X σ - ∇_X σ` is the difference tensor (`CovariantDerivative.difference`),
`∇D` is its covariant derivative for the connection induced on `Hom(V, Hom(TM, V))` by `∇` on `V`
and an arbitrary connection `∇^{TM}` on `TM`, and `T` is the torsion of `∇^{TM}`. In the language of
connection forms this is `R' = R + d^∇ D + D ∧ D`. The formula is exact, not a first-order
expansion; it needs no metric and holds on every finite-rank vector bundle.

For two torsion-free connections on `TM` the torsion term drops and the Ricci contraction
`Ric(v, w) = tr (u ↦ R(u, v)w)` gives
`Ric'(v, w) = Ric(v, w) + tr (u ↦ (∇_u D)(v, w)) - tr (u ↦ (∇_v D)(u, w))
  + tr (u ↦ D(u, D(v, w))) - tr (u ↦ D(v, D(u, w)))`. The first-order part is the Palatini
identity once `D` is the first variation of a Levi-Civita connection
(`CovariantDerivative.IsPseudoLeviCivitaConnection.hasDerivAt_ricci`).

**Conventions**

With `R = -R^{O'Neill}` (see `CovariantDerivative.curvature`), in O'Neill's convention every term
after `R` changes sign. In the slot order of `CovariantDerivative.difference` (section first,
direction second), `D(u, w)` is `cov'.difference cov x w u` and `(∇_u D)(v, w)` is
`cov.homBundle (covTM.homBundle cov) (cov'.difference cov) x u w v`.

## ii. Key results

* `CovariantDerivative.curvature_eq_add_difference`: the formula for the commutators on regular
  germs.
* `CovariantDerivative.curvatureTensor_eq_add_difference`: the curvature of `∇ + D`;
  `CovariantDerivative.curvatureTensor_addOneForm`: the same for `cov.addOneForm A`, `A` any `C¹`
  tensor field.
* `CovariantDerivative.curvatureTensor_eq_add_difference_of_torsion_eq_zero`,
  `CovariantDerivative.ricci_eq_add_difference`: the tangent bundle with a torsion-free reference
  connection, and the Ricci contraction.

## iii. Table of contents

- A. The curvature of a perturbed connection

## iv. References

* Arthur L. Besse, *Einstein Manifolds*, Springer (1987).
-/

/-!
## A. The curvature of a perturbed connection
-/

public section

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]

section Bundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  (cov cov' : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]
  [ContMDiffCovariantDerivative cov' 1]
  (covTM : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The curvature commutator of `∇ + D` on differentiable directions and a `C²` section. -/
lemma curvature_eq_add_difference {X Y : Π x : M, TangentSpace I x} {σ : Π x : M, V x}
    {x : M} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hσ : CMDiffAt 2 (T% σ) x) :
    cov'.curvature X Y σ x = cov.curvature X Y σ x +
      (cov.homBundle (covTM.homBundle cov) (cov'.difference cov) x (X x) (σ x) (Y x) -
        cov.homBundle (covTM.homBundle cov) (cov'.difference cov) x (Y x) (σ x) (X x)) +
      (cov'.difference cov x (cov'.difference cov x (σ x) (Y x)) (X x) -
        cov'.difference cov x (cov'.difference cov x (σ x) (X x)) (Y x)) +
      cov'.difference cov x (σ x) (covTM.torsion x (X x) (Y x)) := by
  set D := cov'.difference cov
  have hσx : MDiffAt (T% σ) x := hσ.mdifferentiableAt two_ne_zero
  have hσnear : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y := by
    obtain ⟨u, hu, hσu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hσ
    filter_upwards [interior_mem_nhds.mpr hu] with y hy
    exact (((hσu.mono interior_subset) y hy).contMDiffAt
      (isOpen_interior.mem_nhds hy)).mdifferentiableAt two_ne_zero
  have hD : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] E →L[ℝ] F)
      (E := fun y ↦ V y →L[ℝ] TangentSpace I y →L[ℝ] V y) y (D y)) x :=
    cov'.mdifferentiableAt_difference cov x
  have hDσ := hD.clm_bundle_apply hσx
  -- The derivative along `z` of `∇'_Z σ`, expanded through `∇' = ∇ + D` twice.
  have key (Z : Π y : M, TangentSpace I y) (hZ : MDiffAt (T% Z) x) (z : TangentSpace I x) :
      cov' (fun y ↦ cov' σ y (Z y)) x z = cov (fun y ↦ cov σ y (Z y)) x z +
        cov.homBundle (covTM.homBundle cov) D x z (σ x) (Z x) + D x (cov σ x z) (Z x) +
        D x (σ x) (covTM Z x z) + D x (cov σ x (Z x)) z + D x (D x (σ x) (Z x)) z := by
    have h₁ : MDiffAt (T% (fun y ↦ cov σ y (Z y))) x := cov.mdifferentiableAt_apply hσ hZ
    have h₂ : MDiffAt (T% (fun y ↦ D y (σ y) (Z y))) x :=
      MDifferentiableAt.clm_bundle_apply₂ hD hσx hZ
    have h₁₂ := mdifferentiableAt_add_section h₁ h₂
    have heq : cov' (fun y ↦ cov' σ y (Z y)) x =
        cov' ((fun y ↦ cov σ y (Z y)) + fun y ↦ D y (σ y) (Z y)) x := by
      apply cov'.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (cov'.mdifferentiableAt_apply hσ hZ) h₁₂ univ_mem
      filter_upwards [hσnear] with y hy
      rw [cov'.apply_eq_add_difference cov hy]
      rfl
    have hhom₁ := cov.homBundle_apply (covTM.homBundle cov) hD hσx z
    have hhom₂ := covTM.homBundle_apply cov hDσ hZ z
    rw [heq, cov'.apply_eq_add_difference cov h₁₂, cov.isCovariantDerivativeOnUniv.add h₁ h₂]
    simp only [Pi.add_apply, add_apply, map_add]
    rw [show cov.homBundle (covTM.homBundle cov) D x z (σ x) =
        covTM.homBundle cov (fun y ↦ D y (σ y)) x z - D x (cov σ x z) from hhom₁,
      sub_apply, hhom₂]
    abel
  rw [curvature_apply, curvature_apply, key Y hY, key X hX,
    cov'.apply_eq_add_difference cov hσx, covTM.torsion_apply hX hY, map_sub, map_sub]
  simp only [add_apply]
  abel

/-- The curvature of `∇ + D`: `R'(u, v)w = R(u, v)w + (∇_u D)(v, w) - (∇_v D)(u, w)
+ D(u, D(v, w)) - D(v, D(u, w)) + D(T(u, v), w)`, with `D(X, σ) = cov'.difference cov x σ X`, `∇D`
induced by `∇` and an arbitrary connection on `TM`, and `T` the torsion of the latter. -/
lemma curvatureTensor_eq_add_difference (x : M) (u v : TangentSpace I x) (w : V x) :
    cov'.curvatureTensor x u v w = cov.curvatureTensor x u v w +
      (cov.homBundle (covTM.homBundle cov) (cov'.difference cov) x u w v -
        cov.homBundle (covTM.homBundle cov) (cov'.difference cov) x v w u) +
      (cov'.difference cov x (cov'.difference cov x w v) u -
        cov'.difference cov x (cov'.difference cov x w u) v) +
      cov'.difference cov x w (covTM.torsion x u v) := by
  have hX := mdifferentiableAt_extend I E u
  have hY := mdifferentiableAt_extend I E v
  have hσ : CMDiffAt 2 (T% (extend F w)) x := contMDiffAt_extend I F w
  have h := cov.curvature_eq_add_difference cov' covTM hX hY hσ
  simp only [extend_apply_self] at h
  rw [cov'.curvatureTensor_apply_eq_extend, cov.curvatureTensor_apply_eq_extend]
  exact h

/-- The curvature of `∇ + A` for a tensor field `A(σ, X)` (slot order of `addOneForm`):
`R'(u, v)w = R(u, v)w + (∇_u A)(w, v) - (∇_v A)(w, u) + A(A(w, v), u) - A(A(w, u), v)
+ A(w, T(u, v))`, `curvatureTensor_eq_add_difference` with `D = A` (`difference_addOneForm`). -/
lemma curvatureTensor_addOneForm (A : Π x : M, V x →L[ℝ] TangentSpace I x →L[ℝ] V x)
    [ContMDiffCovariantDerivative (cov.addOneForm A) 1] (x : M) (u v : TangentSpace I x)
    (w : V x) :
    (cov.addOneForm A).curvatureTensor x u v w = cov.curvatureTensor x u v w +
      (cov.homBundle (covTM.homBundle cov) A x u w v -
        cov.homBundle (covTM.homBundle cov) A x v w u) +
      (A x (A x w v) u - A x (A x w u) v) + A x w (covTM.torsion x u v) := by
  rw [cov.curvatureTensor_eq_add_difference (cov.addOneForm A) covTM, difference_addOneForm]

end Bundle

section Tangent

variable [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative cov' 1]

/-- The curvature of `∇ + D` on the tangent bundle, for a torsion-free reference connection:
`R'(u, v)w = R(u, v)w + (∇_u D)(v, w) - (∇_v D)(u, w) + D(u, D(v, w)) - D(v, D(u, w))`. -/
lemma curvatureTensor_eq_add_difference_of_torsion_eq_zero (hT : cov.torsion = 0) (x : M)
    (u v w : TangentSpace I x) :
    cov'.curvatureTensor x u v w = cov.curvatureTensor x u v w +
      (cov.homBundle (cov.homBundle cov) (cov'.difference cov) x u w v -
        cov.homBundle (cov.homBundle cov) (cov'.difference cov) x v w u) +
      (cov'.difference cov x (cov'.difference cov x w v) u -
        cov'.difference cov x (cov'.difference cov x w u) v) := by
  rw [cov.curvatureTensor_eq_add_difference cov' cov x u v w, hT]
  simp

/-- The Ricci curvature of `∇ + D`, for a torsion-free reference connection on `TM`:
`Ric'(v, w) = Ric(v, w) + tr (u ↦ (∇_u D)(v, w) - (∇_v D)(u, w))
  + tr (u ↦ D(u, D(v, w)) - D(v, D(u, w)))`. -/
lemma ricci_eq_add_difference (hT : cov.torsion = 0) (x : M) (v w : TangentSpace I x) :
    cov'.ricci x v w = cov.ricci x v w +
      LinearMap.trace ℝ (TangentSpace I x)
        ({ toFun := fun u ↦ cov.homBundle (cov.homBundle cov) (cov'.difference cov) x u w v -
              cov.homBundle (cov.homBundle cov) (cov'.difference cov) x v w u
           map_add' := fun a b ↦ by simp only [map_add, add_apply]; abel
           map_smul' := fun c a ↦ by simp [smul_sub] } : TangentSpace I x →ₗ[ℝ] _) +
      LinearMap.trace ℝ (TangentSpace I x)
        ({ toFun := fun u ↦ cov'.difference cov x (cov'.difference cov x w v) u -
              cov'.difference cov x (cov'.difference cov x w u) v
           map_add' := fun a b ↦ by simp only [map_add, add_apply]; abel
           map_smul' := fun c a ↦ by simp [smul_sub] } : TangentSpace I x →ₗ[ℝ] _) := by
  rw [ricci_apply, ricci_apply, ← map_add, ← map_add]
  congr 1
  ext u
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    cov.curvatureTensor_eq_add_difference_of_torsion_eq_zero cov' hT x u v w]

end Tangent

end CovariantDerivative
