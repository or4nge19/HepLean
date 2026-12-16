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

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Bianchi
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Metric
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tangent

/-!
# Pair symmetry of metric curvature

For a torsion-free metric connection the two index pairs of the lowered curvature tensor
may be exchanged, in every signature
(`CovariantDerivative.IsPseudoMetricCompatible.inner_curvatureTensor_pair_swap`).

## i. Overview

The proof combines
the first Bianchi identity with the antisymmetry in each pair.

## ii. Key results

* `inner_curvatureTensor_pair_swap`

## iii. Table of contents

- A. Pair symmetry of metric curvature

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Proposition 3.36(4)).
-/

/-!
## A. Pair symmetry of metric curvature
-/

public section

open Bundle PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace CovariantDerivative.IsPseudoMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoMetricCompatible)

include hcov

/-- Symmetry by pairs of the lowered curvature tensor, in every signature (O'Neill,
Proposition 3.36(4)). -/
lemma inner_curvatureTensor_pair_swap (ht : cov.torsion = 0) (x : M)
    (a b c d : TangentSpace I x) :
    pseudoInner ℝ (cov.curvatureTensor x a b c) d =
      pseudoInner ℝ (cov.curvatureTensor x c d a) b := by
  let Q := fun p q r s : TangentSpace I x ↦ pseudoInner ℝ (cov.curvatureTensor x p q r) s
  have hA1 (p q r s : TangentSpace I x) : Q p q r s = -Q q p r s := by
    simp only [Q, cov.curvatureTensor_swap x p q, neg_apply,
      pseudoInner_neg_left]
  have hA2 (p q r s : TangentSpace I x) : Q p q r s = -Q p q s r := by
    simpa only [Q, real_pseudoInner_comm (cov.curvatureTensor x p q s) r] using
      hcov.inner_curvatureTensor x p q r s
  have hB (p q r s : TangentSpace I x) : Q p q r s + Q q r p s + Q r p q s = 0 := by
    simpa only [Q, pseudoInner_add_left,
      pseudoInner_zero_left] using
      congrArg (fun t ↦ pseudoInner ℝ t s) (cov.curvatureTensor_firstBianchi ht x p q r)
  change Q a b c d = Q c d a b
  linarith [hB a b c d, hB b c d a, hB c d a b, hB d a b c,
    hA1 a b c d, hA1 b c a d, hA1 c a b d,
    hA1 b c d a, hA1 c d b a, hA1 d b c a,
    hA1 c d a b, hA1 d a c b, hA1 a c d b,
    hA1 d a b c, hA1 a b d c, hA1 b d a c,
    hA2 a b c d, hA2 b c a d, hA2 c a b d,
    hA2 b c d a, hA2 c d b a, hA2 d b c a,
    hA2 c d a b, hA2 d a c b, hA2 a c d b,
    hA2 d a b c, hA2 a b d c, hA2 b d a c,
    hA2 b a c d, hA2 a c b d, hA2 c b a d,
    hA1 a c b d, hA1 c b a d, hA1 b a d c,
    hA1 a d c b, hA1 d c a b, hA1 c a d b,
    hA1 b a c d, hA1 a c d b]

end CovariantDerivative.IsPseudoMetricCompatible
