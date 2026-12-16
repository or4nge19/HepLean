/-
Copyright (c) 2026 Myeongjin Kang. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
The PhyslibAlpha port is released under Apache 2.0 as described in LICENSE.
The original MIT notice and permission terms follow.
Authors: Myeongjin Kang, Matteo Cipollina

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Tensor
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Metric

/-!
# Curvature of metric connections

The curvature endomorphisms of a metric connection on a finite-rank vector bundle are skew with
respect to the fibre metric (`CovariantDerivative.IsPseudoMetricCompatible.inner_curvatureTensor`).

## i. Overview

The two differentiated compatibility identities cancel their mixed terms, leaving the scalar Lie
bracket commutator. No torsion condition and no positivity of the metric are needed.

## ii. Key results

* `inner_curvature_add`
* `inner_curvatureTensor`

## iii. Table of contents

- A. Curvature of metric connections

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Proposition 3.36(2)).
-/

/-!
## A. Curvature of metric connections
-/

public section

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative.IsPseudoMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, PseudoInnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  [IsContMDiffPseudoRiemannianBundle I 2 F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov 1]
  (hcov : cov.IsPseudoMetricCompatible)

include hcov

/-- Metric compatibility makes curvature skew on differentiable directions
and `C²` section germs. -/
lemma inner_curvature_add {X Y : Π x : M, TangentSpace I x} {σ τ : Π x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hσ : CMDiffAt 2 (T% σ) x) (hτ : CMDiffAt 2 (T% τ) x) :
    pseudoInner ℝ (cov.curvature X Y σ x) (τ x) +
      pseudoInner ℝ (σ x) (cov.curvature X Y τ x) = 0 := by
  have hσx := hσ.mdifferentiableAt two_ne_zero
  have hτx := hτ.mdifferentiableAt two_ne_zero
  have hσd : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hσ).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  have hτd : ∀ᶠ y in 𝓝 x, MDiffAt (T% τ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hτ).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  have hpair := hσ.pseudoInner_bundle hτ
  have hbr := VectorField.mvfderiv_mlieBracket hpair hX hY
  have hcongr (f g : M → ℝ) (hfg : f =ᶠ[𝓝 x] g) : d% f x = d% g x := by
    unfold mvfderiv
    rw [hfg.mfderiv_eq, hfg.self_of_nhds]
    rfl
  have heq (W : Π y : M, TangentSpace I y) :
      (fun y ↦ d% (fun z ↦ pseudoInner ℝ (σ z) (τ z)) y (W y)) =ᶠ[𝓝 x]
        fun y ↦ pseudoInner ℝ (cov σ y (W y)) (τ y) + pseudoInner ℝ (σ y) (cov τ y (W y)) := by
    filter_upwards [hσd, hτd] with y hσy hτy
    exact hcov.mvfderiv_inner_eq W hσy hτy
  have houter (U W : Π y : M, TangentSpace I y) (hW : MDiffAt (T% W) x) :
      d% (fun y ↦ d% (fun z ↦ pseudoInner ℝ (σ z) (τ z)) y (W y)) x (U x) =
        pseudoInner ℝ (cov (fun y ↦ cov σ y (W y)) x (U x)) (τ x) +
        pseudoInner ℝ (cov σ x (W x)) (cov τ x (U x)) +
        (pseudoInner ℝ (cov σ x (U x)) (cov τ x (W x)) +
          pseudoInner ℝ (σ x) (cov (fun y ↦ cov τ y (W y)) x (U x))) := by
    have hDσ := cov.mdifferentiableAt_apply hσ hW
    have hDτ := cov.mdifferentiableAt_apply hτ hW
    rw [hcongr _ _ (heq W),
      mvfderiv_fun_add (hDσ.pseudoInner_bundle hτx) (hσx.pseudoInner_bundle hDτ),
      add_apply, hcov.mvfderiv_inner_eq U hDσ hτx, hcov.mvfderiv_inner_eq U hσx hDτ]
  have hXY := houter X Y hY
  have hYX := houter Y X hX
  have hbracket := hcov.mvfderiv_inner_eq (VectorField.mlieBracket I X Y) hσx hτx
  rw [curvature_apply, curvature_apply]
  simp only [pseudoInner_sub_left, pseudoInner_sub_right]
  linarith

/-- Each curvature endomorphism is skew with respect to the nondegenerate fibre metric. -/
lemma inner_curvatureTensor (x : M) (u v : TangentSpace I x) (w z : V x) :
    pseudoInner ℝ (cov.curvatureTensor x u v w) z =
      -pseudoInner ℝ w (cov.curvatureTensor x u v z) := by
  have h := hcov.inner_curvature_add
    (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E v)
    (contMDiffAt_extend I F w) (contMDiffAt_extend I F z)
  simpa only [curvatureTensor_apply_eq_extend, FiberBundle.extend_apply_self] using
    eq_neg_of_add_eq_zero_left h

end CovariantDerivative.IsPseudoMetricCompatible
