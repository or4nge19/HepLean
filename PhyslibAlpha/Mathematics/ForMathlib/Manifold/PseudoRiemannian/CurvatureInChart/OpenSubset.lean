/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.OpenSubset
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# The curvature of a metric on an open subset is its coordinate Riemann tensor

On an open subset `U` of a finite-dimensional vector space, a metric read by a field of forms
`g : V → (V →L[ℝ] V →L[ℝ] ℝ)` has, for every Levi-Civita connection, the curvature tensor
`riemannInChartLM g`: the library's one coordinate readout of curvature (O'Neill, Lemma 3.38).

## i. Overview

For
the metric `U.metricOfContDiffOn G` constructed from a field `G` that is `C²` on `U`, the
Levi-Civita connection `pseudoLeviCivitaConnection` is `C¹`, so its curvature tensor exists, and it
is `riemannInChartLM G`. Every explicit metric built by `Opens.metricOfContDiffOn` (static,
Kruskal, Kerr–Schild, Robertson–Walker bases) has its curvature computed by the chart formula
of its data.

**Implementation notes**

Until the curvature of a bundled metric is an accessor, the constructed metric is installed by
`letI` in the statement of `curvatureTensor_metricOfContDiffOn`, together with the `C¹` regularity
of its Levi-Civita connection (`contMDiffCovariantDerivative_pseudoLeviCivitaConnection`), as in
`TopologicalSpace.Opens.inner_metricOfContDiffOn`.

## ii. Key results

* `CovariantDerivative.IsPseudoLeviCivitaConnection.curvatureTensor_eq_riemannInChartLM_opens`:
  the curvature of a Levi-Civita connection on `U` is `riemannInChartLM g`.
* `TopologicalSpace.Opens.curvatureTensor_metricOfContDiffOn`: **O'Neill, Lemma 3.38 for
  constructed metrics**: the curvature of `U.metricOfContDiffOn G` is `riemannInChartLM G`, for
  `G` of class `C²` on `U`.

## iii. Table of contents

- A. The curvature of a metric on an open subset is its coordinate Riemann tensor

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 3.38.
-/

/-!
## A. The curvature of a metric on an open subset is its coordinate Riemann tensor
-/

open NormedSpace PseudoInnerProductSpace CovariantDerivative PseudoRiemannian TopologicalSpace
open scoped Manifold ContDiff Topology

section Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

variable {U : Opens V} [∀ x : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]
  {g : V → V →L[ℝ] V →L[ℝ] ℝ}
  (hg : ∀ (x : U) (u v : TangentSpace 𝓘(ℝ, V) x),
    pseudoInner ℝ u v = g x (tangentSpaceCastModel 𝓘(ℝ, V) x u) (tangentSpaceCastModel 𝓘(ℝ, V) x v))
  [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) 1 V (TangentSpace 𝓘(ℝ, V) : U → Type _)]
  {cov : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : U → Type _)}
  [ContMDiffCovariantDerivative cov 1]

include hg

public section

/-- **O'Neill, Lemma 3.38** on an open subset: the curvature tensor of every Levi-Civita
connection of a metric read by `g` is the coordinate Riemann tensor `riemannInChartLM g`,
`R(u, v)w = riemannInChartLM g x v w u`. -/
lemma curvatureTensor_eq_riemannInChartLM_opens (hcov : cov.IsPseudoLeviCivitaConnection)
    (x : U) (u v w : V) :
    tangentSpaceCastModel 𝓘(ℝ, V) x (cov.curvatureTensor x
      ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u) ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm v)
        ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm w)) =
      riemannInChartLM g x v w u :=
  hcov.curvatureTensor_opens hg x u v w

end

end CovariantDerivative.IsPseudoLeviCivitaConnection

namespace TopologicalSpace.Opens

public section

/-- **O'Neill, Lemma 3.38 for constructed metrics**: the metric `U.metricOfContDiffOn G` built from
a field of forms `G` of class `C²` on `U` has a `C¹` Levi-Civita connection, whose curvature tensor
is `riemannInChartLM G`. The regularity `C²` is what makes the second derivatives of `G` in
`riemannInChartLM G` exist. Beyond O'Neill, who computes curvature in a chart of a smooth metric:
`C²` data on an open subset, arbitrary off it, with no Hausdorff or completeness assumption. -/
lemma curvatureTensor_metricOfContDiffOn (U : Opens V) {G : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hs : ∀ (x : U) (v w : V), G x v w = G x w v)
    (hnd : ∀ (x : U) (v : V), (∀ w, G x v w = 0) → v = 0) (hG : ContDiffOn ℝ 2 G U)
    (x : U) (u v w : V) :
    letI := (U.metricOfContDiffOn G hs hnd hG).toPseudoInnerProductSpace
    letI : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) (1 + 1) V
        (TangentSpace 𝓘(ℝ, V) : U → Type _) :=
      (U.metricOfContDiffOn G hs hnd hG).isContMDiffPseudoRiemannianBundle
    letI := contMDiffCovariantDerivative_pseudoLeviCivitaConnection 𝓘(ℝ, V) U (n := 1)
    tangentSpaceCastModel 𝓘(ℝ, V) x ((pseudoLeviCivitaConnection 𝓘(ℝ, V) U).curvatureTensor x
      ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u) ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm v)
        ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm w)) =
      riemannInChartLM G x v w u := by
  let _ := (U.metricOfContDiffOn G hs hnd hG).toPseudoInnerProductSpace
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) (1 + 1) V
      (TangentSpace 𝓘(ℝ, V) : U → Type _) :=
    (U.metricOfContDiffOn G hs hnd hG).isContMDiffPseudoRiemannianBundle
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) 1 V (TangentSpace 𝓘(ℝ, V) : U → Type _) :=
    .of_le (n := 1 + 1) (by norm_num)
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection 𝓘(ℝ, V) U (n := 1)
  exact (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _
    ).curvatureTensor_eq_riemannInChartLM_opens (Opens.inner_metricOfContDiffOn _ _ _ _ _) x u v w

end

end TopologicalSpace.Opens

end Opens
