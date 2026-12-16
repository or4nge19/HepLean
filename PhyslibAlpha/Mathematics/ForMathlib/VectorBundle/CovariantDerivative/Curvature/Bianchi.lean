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
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tangent

/-!
# The first Bianchi identity

A torsion-free connection on the tangent bundle has zero cyclic curvature sum.

## i. Overview

The proof
differentiates the torsion identity on `C²` germs and applies the Jacobi identity for Lie
brackets. No metric is involved, and manifolds with corners are allowed.

## ii. Key results

* `CovariantDerivative.curvature_firstBianchi`: the cyclic identity for the commutator on `C²`
  vector-field germs.
* `CovariantDerivative.curvatureTensor_firstBianchi`: the **first Bianchi identity**
  `R(u, v)w + R(v, w)u + R(w, u)v = 0` (O'Neill, Proposition 3.36(3); the sign of `R` does not
  enter).

## iii. Table of contents

- A. The first Bianchi identity

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Proposition 3.36).
-/

/-!
## A. The first Bianchi identity
-/

public section

open Bundle FiberBundle Filter Set VectorField
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The **first Bianchi identity** for the commutator, on `C²` vector-field germs. -/
lemma curvature_firstBianchi (ht : cov.torsion = 0)
    {X Y Z : ∀ x : M, TangentSpace I x} {x : M}
    (hX : CMDiffAt 2 (T% X) x) (hY : CMDiffAt 2 (T% Y) x)
    (hZ : CMDiffAt 2 (T% Z) x) :
    cov.curvature X Y Z x + cov.curvature Y Z X x + cov.curvature Z X Y x = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have : IsManifold I (minSmoothness ℝ 3) M := by
    simpa using (inferInstance : IsManifold I 3 M)
  have : IsManifold I (((2 : ℕ∞) : ℕ∞ω) + 1) M := by norm_num; infer_instance
  have htf : ∀ {A B : ∀ y : M, TangentSpace I y} {y : M},
      MDiffAt (T% A) y → MDiffAt (T% B) y →
      cov B y (A y) - cov A y (B y) = mlieBracket I A B y :=
    cov.torsion_eq_zero_iff.mp ht
  have hD := cov.isCovariantDerivativeOnUniv
  have hbr {A B : ∀ y : M, TangentSpace I y}
      (hA : CMDiffAt 2 (T% A) x) (hB : CMDiffAt 2 (T% B) x) :
      MDiffAt (T% (mlieBracket I A B)) x :=
    (hA.mlieBracket_vectorField (m := 1) (n := 2) hB (by norm_num)).mdifferentiableAt
      one_ne_zero
  have hev {A : ∀ y : M, TangentSpace I y} (hA : CMDiffAt 2 (T% A) x) :
      ∀ᶠ y in 𝓝 x, MDiffAt (T% A) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (1 : ℕ∞ω) ≠ ∞)).mp
      (hA.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).mono
      fun y hy ↦ hy.mdifferentiableAt one_ne_zero
  have hsub {A B : ∀ y : M, TangentSpace I y}
      (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      cov (A - B) x = cov A x - cov B x := by
    have hnB : MDiffAt (T% ((-1 : ℝ) • B)) x :=
      mdifferentiableAt_const.smul_section hB
    rw [sub_eq_add_neg, ← neg_one_smul ℝ B]
    rw [hD.add hA hnB, hD.smul_const (-1) hB]
    simp [sub_eq_add_neg]
  have hgroup {A B : ∀ y : M, TangentSpace I y}
      (hA : CMDiffAt 2 (T% A) x) (hB : CMDiffAt 2 (T% B) x) (w : TangentSpace I x) :
      cov (fun y ↦ cov B y (A y)) x w - cov (fun y ↦ cov A y (B y)) x w =
        cov (mlieBracket I A B) x w := by
    have hAB := cov.mdifferentiableAt_apply hB (hA.mdifferentiableAt two_ne_zero)
    have hBA := cov.mdifferentiableAt_apply hA (hB.mdifferentiableAt two_ne_zero)
    have heq : (fun y ↦ cov B y (A y)) - (fun y ↦ cov A y (B y)) =ᶠ[𝓝 x]
        mlieBracket I A B := by
      filter_upwards [hev hA, hev hB] with y hyA hyB
      exact htf hyA hyB
    have hcongr := hD.congr_of_eventuallyEq (mdifferentiableAt_sub_section hAB hBA)
      (hbr hA hB) univ_mem heq
    rw [hsub hAB hBA] at hcongr
    exact congrArg (fun T ↦ T w) hcongr
  have e1 := hgroup hY hZ (X x)
  have e2 := hgroup hZ hX (Y x)
  have e3 := hgroup hX hY (Z x)
  have t1 := htf (hX.mdifferentiableAt two_ne_zero) (hbr hY hZ)
  have t2 := htf (hY.mdifferentiableAt two_ne_zero) (hbr hZ hX)
  have t3 := htf (hZ.mdifferentiableAt two_ne_zero) (hbr hX hY)
  have hn : mlieBracket I Y (mlieBracket I X Z) x =
      -mlieBracket I Y (mlieBracket I Z X) x := by
    rw [mlieBracket_swap (V := X) (W := Z), ← neg_one_smul ℝ (mlieBracket I Z X),
      mlieBracket_const_smul_right (hbr hZ hX), neg_one_smul]
  have hj := leibniz_identity_mlieBracket_apply (I := I)
    (by simpa using hX) (by simpa using hY) (by simpa using hZ)
  rw [mlieBracket_swap_apply (V := mlieBracket I X Y) (W := Z), hn] at hj
  simp only [curvature_apply]
  linear_combination (norm := module) e1 + e2 + e3 + t1 + t2 + t3 + hj

/-- The **first Bianchi identity** as a pointwise tensor equation (O'Neill, Proposition
3.36(3)). -/
lemma curvatureTensor_firstBianchi (ht : cov.torsion = 0) (x : M) (u v w : TangentSpace I x) :
    cov.curvatureTensor x u v w + cov.curvatureTensor x v w u +
      cov.curvatureTensor x w u v = 0 := by
  simpa only [curvatureTensor_apply_eq_extend] using
    cov.curvature_firstBianchi ht (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
      (contMDiffAt_extend I E w)

end CovariantDerivative
