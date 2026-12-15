/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.HomSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Trivial
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.VectorValued

/-!
# Hessians of functions

For a connection on `TM`, the covariant Hessian of a function `f : M → F` with values in a real
normed space is its Hessian as a section of the trivial bundle with the trivial connection
(`CovariantDerivative.trivial`): `∇²f(X, Y) = X (Y f) - (∇_X Y) f`.

## i. Overview

Its antisymmetric part is
`-df(T(X, Y))`, so the Hessian is symmetric for a torsion-free connection. The Hessian is local
and additive, and a `C^{n+2}` function has a `C^n` Hessian for a `C^n` connection.

## ii. Key results

* `CovariantDerivative.hessian_trivial_apply`: the evaluation formula.
* `CovariantDerivative.hessian_trivial_sub_hessian_trivial`: the antisymmetric part.
* `CovariantDerivative.hessian_trivial_symm`: symmetry for a torsion-free connection.
* `CovariantDerivative.contMDiff_hessian_trivial`: regularity.

## iii. Table of contents

- A. Hessians of functions

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.HomSmooth`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Trivial`
-/

/-!
## A. Hessians of functions
-/

public noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : M → F} {x : M} {X Y : Π y : M, TangentSpace I y}

namespace CovariantDerivative

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  (covTM : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The covariant Hessian of a function is `X (Y f) - (∇_X Y) f`. -/
lemma hessian_trivial_apply (hf : CMDiffAt 2 f x)
    (hY : MDiffAt (T% Y) x) (X₀ : TangentSpace I x) :
    covTM.hessian (trivial I M F) f x X₀ (Y x) =
      mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x X₀ -
        mvfderiv I f x (covTM Y x X₀) := by
  have hf' := (contMDiffAt_trivial (n := 1) hf).mdifferentiableAt one_ne_zero
  exact hessian_apply covTM (trivial I M F) f hf' hY X₀

/-- The antisymmetric part of the Hessian of a function `C²` at `x` is `-df(T(X, Y))`. -/
lemma hessian_trivial_sub_hessian_trivial (hf : CMDiffAt 2 f x)
    (X₀ Y₀ : TangentSpace I x) :
    covTM.hessian (trivial I M F) f x X₀ Y₀ -
      covTM.hessian (trivial I M F) f x Y₀ X₀ =
        -mvfderiv I f x (covTM.torsion x X₀ Y₀) := by
  have hf' := (contMDiffAt_trivial (n := 1) hf).mdifferentiableAt one_ne_zero
  have hX := FiberBundle.mdifferentiableAt_extend I E X₀
  have hY := FiberBundle.mdifferentiableAt_extend I E Y₀
  have h := hessian_sub_hessian_eq_curvature_sub_torsion covTM (trivial I M F) f hf' hX hY
  rw [curvature_trivial hf hX hY] at h
  simpa only [FiberBundle.extend_apply_self, zero_sub, trivial_apply] using h

/-- For a torsion-free connection, the Hessian at `x` of a function `C²` at `x` is
symmetric. -/
lemma hessian_trivial_symm (hT : covTM.torsion = 0) (hf : CMDiffAt 2 f x)
    (X₀ Y₀ : TangentSpace I x) :
    covTM.hessian (trivial I M F) f x X₀ Y₀ =
      covTM.hessian (trivial I M F) f x Y₀ X₀ := by
  have h := covTM.hessian_trivial_sub_hessian_trivial hf X₀ Y₀
  simpa only [hT, Pi.zero_apply, zero_apply, map_zero, neg_zero,
    sub_eq_zero] using h

/-- The Hessian is local: functions that agree near `x` and are `C²` at `x` have the same
Hessian at `x`. -/
lemma hessian_trivial_congr_of_eventuallyEq {g : M → F} (hf : CMDiffAt 2 f x)
    (hfg : f =ᶠ[𝓝 x] g) :
    covTM.hessian (trivial I M F) f x = covTM.hessian (trivial I M F) g x := by
  have hg : CMDiffAt 2 g x := hf.congr_of_eventuallyEq hfg.symm
  exact (covTM.homBundle (trivial I M F)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((contMDiffAt_trivial (n := 1) hf).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_trivial (n := 1) hg).mdifferentiableAt one_ne_zero) Filter.univ_mem
    (hfg.eventuallyEq_nhds.mono fun _ hy ↦ hy.mvfderiv_eq)

/-- The Hessian is additive on functions `C²` at `x`. -/
lemma hessian_trivial_add {g : M → F} (hf : CMDiffAt 2 f x) (hg : CMDiffAt 2 g x) :
    covTM.hessian (trivial I M F) (f + g) x =
      covTM.hessian (trivial I M F) f x + covTM.hessian (trivial I M F) g x := by
  ext X₀ Y₀
  have hY := FiberBundle.mdifferentiableAt_extend I E Y₀
  have hev (h : M → F) (hh : CMDiffAt 2 h x) : ∀ᶠ y in 𝓝 x, MDiffAt h y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hh).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  have hd : (fun y ↦ mvfderiv I (f + g) y (FiberBundle.extend E Y₀ y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I f y (FiberBundle.extend E Y₀ y) +
        mvfderiv I g y (FiberBundle.extend E Y₀ y) := by
    filter_upwards [hev f hf, hev g hg] with y hfy hgy
    rw [mvfderiv_add hfy hgy]
    rfl
  rw [← FiberBundle.extend_apply_self E Y₀, add_apply, add_apply,
    covTM.hessian_trivial_apply (hf.add hg) hY,
    covTM.hessian_trivial_apply hf hY, covTM.hessian_trivial_apply hg hY, hd.mvfderiv_eq,
    mvfderiv_fun_add (hf.mdifferentiableAt_mvfderiv hY) (hg.mdifferentiableAt_mvfderiv hY),
    mvfderiv_add (hf.mdifferentiableAt two_ne_zero) (hg.mdifferentiableAt two_ne_zero)]
  simp only [add_apply]
  abel

/-- Homogeneity of the covariant Hessian on vector-valued function germs. -/
lemma hessian_trivial_const_smul (c : ℝ) (hf : CMDiffAt 2 f x) :
    covTM.hessian (trivial I M F) (c • f) x = c • covTM.hessian (trivial I M F) f x := by
  ext u v
  have hv := FiberBundle.mdifferentiableAt_extend I E v
  have hdf {f : M → F} {y : M} (h : MDiffAt f y) :
      mvfderiv I (c • f) y = c • mvfderiv I f y := by
    unfold mvfderiv
    rw [const_smul_mfderiv h c]
    rfl
  have hd : (fun y ↦ mvfderiv I (c • f) y (FiberBundle.extend E v y)) =ᶠ[𝓝 x]
      c • fun y ↦ mvfderiv I f y (FiberBundle.extend E v y) := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf] with y hy
    rw [hdf (hy.mdifferentiableAt two_ne_zero)]
    rfl
  have hcf : CMDiffAt 2 (c • f) x :=
    ((contDiff_const (c := c)).smul contDiff_id).comp_contMDiffAt hf
  rw [← FiberBundle.extend_apply_self E v, smul_apply, smul_apply,
    covTM.hessian_trivial_apply hcf hv,
    covTM.hessian_trivial_apply hf hv, hd.mvfderiv_eq, hdf (hf.mdifferentiableAt two_ne_zero)]
  rw [hdf (hf.mdifferentiableAt_mvfderiv hv), smul_apply, smul_apply, smul_sub]

/-- The Hessian commutes with subtraction of functions `C²` at `x`. -/
lemma hessian_trivial_sub {g : M → F} (hf : CMDiffAt 2 f x) (hg : CMDiffAt 2 g x) :
    covTM.hessian (trivial I M F) (f - g) x =
      covTM.hessian (trivial I M F) f x - covTM.hessian (trivial I M F) g x := by
  have hfg : CMDiffAt 2 (f - g) x := hf.sub hg
  have h := covTM.hessian_trivial_add hfg hg
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The Hessian of a `C^{n+2}` function is `C^n` for a `C^n` connection on `TM`, `n + 1 ≤ ∞`. -/
lemma contMDiff_hessian_trivial [T2Space M] {n : ℕ∞ω}
    [IsManifold I (n + 1 + 1) M] [ContMDiffCovariantDerivative covTM n]
    (hn : n + 1 ≤ ∞) (hf : ContMDiff I 𝓘(ℝ, F) (n + 1 + 1) f) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] F)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] Bundle.Trivial M F y)
        y (covTM.hessian (trivial I M F) f y)) := by
  have : IsManifold I (n + 1) M := .of_le (n := n + 1 + 1) le_self_add
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hdf : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) (n + 1)
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun y ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M F y)
        y (trivial I M F f y)) :=
    fun y ↦ contMDiffAt_trivial (hf y)
  have hh := covTM.contMDiffCovariantDerivative_homBundle (trivial I M F) hn
  exact contMDiffOn_univ.mp (hh.contMDiff.contMDiff hdf.contMDiffOn)

end CovariantDerivative

end Real
