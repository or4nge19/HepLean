/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Christoffel
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Geodesic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivita
import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Flat

/-!
# The metric and its Levi-Civita connection in a chart

Let `M` be a pseudo-Riemannian manifold, of any signature, and `x₀ : M`.

## i. Overview

In the chart
`φ = extChartAt I x₀` the metric has components `g(z) = metricInChart I x₀ z`, the metric at
`φ⁻¹ z` read in the tangent frame `trivializationAt E (TangentSpace I) x₀`, as
`ContinuousLinearMap.inCoordinates` of `pseudoInnerSL`: `g(z)(v, w) = ⟪∂_v, ∂_w⟫` for the coordinate
vectors `∂_v, ∂_w`. This is a `C^n` map `E → (E →L[ℝ] E →L[ℝ] ℝ)` on the chart target for a `C^n`
metric, symmetric and, in finite dimension, pointwise invertible there. Coordinate regularity
of any bilinear form field follows from the trivialization of the iterated Hom bundle.
On a `C¹` manifold, `C^n` base and tangent bundle atlases suffice even in infinite dimension.

Its Christoffel symbols are `christoffel (metricInChart I x₀)`, given by the Koszul formula
(O'Neill, Proposition 3.13(2)). The theorem of this file is that they are the connection
coefficients of *every* Levi-Civita connection in that chart
(`IsPseudoLeviCivitaConnection.connectionCoeff_eq_christoffel`): the local connection form of the
connection side (`CovariantDerivative.localConnectionForm`) and the Koszul formula of the metric
side are one object. The proof is O'Neill's: the coefficients are symmetric because the
connection is torsion-free (`CovariantDerivative.localConnectionForm_comm`), and metric
compatibility on coordinate fields gives `∂_u g(v, w) = g(Γ(u, v), w) + g(v, Γ(u, w))`; together
they force the Koszul formula. Consequently the curvature of a Levi-Civita connection in any chart
is O'Neill's Lemma 3.38 with these symbols
(`IsPseudoLeviCivitaConnection.continuousLinearMapAt_curvatureTensor`).

Vector spaces and their open subsets are the cases where the chart is the identity or an
inclusion (`VectorSpace.lean`, `OpenSubset.lean`).

* `PseudoRiemannian.formInChart x₀ h`: a field of bilinear forms in the chart at `x₀`.
* `PseudoRiemannian.metricInChart I x₀ z`: the metric components in the chart at `x₀`.

## ii. Key results

* `PseudoRiemannian.metricInChart_apply`, `inner_eq_metricInChart`: the components are the
  pairings of coordinate vectors.
* `PseudoRiemannian.metricInChart_comm`, `isInvertible_metricInChart`,
  `contDiffOn_metricInChart`: symmetry, nondegeneracy and regularity on the chart target.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.connectionCoeff_eq_christoffel_of_mem_interior`,
  `connectionCoeff_eq_christoffel`: the connection coefficients of a Levi-Civita connection are
  the Christoffel symbols of the metric in the chart, at interior points (O'Neill, Definition 3.12
  and Proposition 3.13(2)).
* `CovariantDerivative.IsPseudoLeviCivitaConnection.continuousLinearMapAt_apply`,
  `continuousLinearMapAt_apply_symmL`: `∇_u Y = DY(u) + Γ(u, Y)` in the chart (O'Neill,
  Proposition 3.13(1)).
* `CovariantDerivative.IsPseudoLeviCivitaConnection.acceleration_eq_zero_iff`: the geodesic
  equations `z'' + Γ(z', z') = 0` in the chart (O'Neill, Corollary 3.21).
* `CovariantDerivative.IsPseudoLeviCivitaConnection.continuousLinearMapAt_curvatureTensor`: the
  curvature tensor in the chart (O'Neill, Lemma 3.38, with the sign `R = -R^{O'Neill}`).

## iii. Table of contents

- A. The metric and its Levi-Civita connection in a chart
- B. The Levi-Civita connection in a chart

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 3.
-/

/-!
## A. The metric and its Levi-Civita connection in a chart
-/

open Bundle FiberBundle Set Filter NormedSpace ContinuousLinearMap PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace PseudoRiemannian

variable [IsManifold I 1 M]

@[expose] public section

/-- A field of bilinear forms in the chart at `x₀`: at the chart coordinate `z`, the field at
`φ⁻¹ z` read in the tangent frame at `x₀`, `h(z)(v, w) = h(∂_v, ∂_w)`; the metric is
`metricInChart`. -/
noncomputable def formInChart (x₀ : M)
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
    (fun x ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ((extChartAt I x₀).symm z) x₀ ((extChartAt I x₀).symm z)
    (h ((extChartAt I x₀).symm z))

end

public section

/-- A bilinear form field in the chart is just the readout of a section of the
iterated Hom bundle. Its regularity needs only that of the tangent bundle atlas. -/
lemma contDiffOn_formInChart_of_contMDiffVectorBundle {n : ℕ∞ω} [IsManifold I n M]
    [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I] {x₀ : M}
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (h y))
        (chartAt H x₀).source) :
    ContDiffOn ℝ n (formInChart x₀ h) (extChartAt I x₀).target := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := toNormedSpace
  have : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
    fun _ ↦ inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
  let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀
  have he : (chartAt H x₀).source ⊆ e.baseSet := by simp [e]
  have hr := (e.contMDiffOn_section_iff (s := h) (chartAt H x₀).open_source he).mp hh
  rw [← contMDiffOn_iff_contDiffOn]
  exact hr.comp (contMDiffOn_extChartAt_symm x₀) (fun z hz ↦ by
    simpa using (extChartAt I x₀).map_target hz)

end

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

@[expose] public section

variable (I) in
/-- The metric in the chart at `x₀`: at the chart coordinate `z`, the metric at `φ⁻¹ z` read in
the tangent frame at `x₀`, `g(z)(v, w) = ⟪∂_v, ∂_w⟫`; in a basis these are the components
`g_{ij}`. It is `ContinuousLinearMap.inCoordinates` of the bundle map `pseudoInnerSL`. -/
noncomputable def metricInChart (x₀ : M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] ℝ) x₀
    ((extChartAt I x₀).symm z) x₀ ((extChartAt I x₀).symm z)
    (pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I ((extChartAt I x₀).symm z)))

end

public section

variable {x₀ x : M}

/-- The metric components at a chart point are the pairings of the coordinate vectors. -/
lemma metricInChart_apply (hx : x ∈ (chartAt H x₀).source) (v w : E) :
    metricInChart I x₀ (extChartAt I x₀ x) v w =
      pseudoInner ℝ ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w) := by
  have hx' : (extChartAt I x₀).symm (extChartAt I x₀ x) = x :=
    (extChartAt I x₀).left_inv (by rwa [extChartAt_source])
  have hxT : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  rw [metricInChart, hx', inCoordinates_apply_eq₂ hxT hxT (by simp)]
  simp [Trivialization.symmL_apply _ hxT]
  exact PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) (E := TangentSpace I x) _ _

/-- The metric in coordinates: the pairing of two tangent vectors is the metric components
applied to their chart readouts. -/
lemma inner_eq_metricInChart (hx : x ∈ (chartAt H x₀).source) (u v : TangentSpace I x) :
    pseudoInner ℝ u v = metricInChart I x₀ (extChartAt I x₀ x)
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x u)
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v) := by
  have hxT : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  rw [metricInChart_apply hx, Trivialization.symmL_continuousLinearMapAt _ hxT,
    Trivialization.symmL_continuousLinearMapAt _ hxT]

/-- On the chart target, every point is the chart image of a point of the chart source. -/
lemma metricInChart_apply_of_mem_target {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (v w : E) :
    metricInChart I x₀ z v w =
      pseudoInner ℝ ((trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z) v)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z) w) := by
  have hzs : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  conv_lhs => rw [← (extChartAt I x₀).right_inv hz]
  exact metricInChart_apply hzs v w

/-- The metric components are symmetric on the chart target. -/
lemma metricInChart_comm {z : E} (hz : z ∈ (extChartAt I x₀).target) (v w : E) :
    metricInChart I x₀ z v w = metricInChart I x₀ z w v := by
  rw [metricInChart_apply_of_mem_target hz, metricInChart_apply_of_mem_target hz,
    real_pseudoInner_comm]

/-- Nondegeneracy in coordinates: on the chart target the metric components form an
isomorphism of `E` onto its dual. -/
lemma isInvertible_metricInChart [FiniteDimensional ℝ E] {z : E}
    (hz : z ∈ (extChartAt I x₀).target) : (metricInChart I x₀ z).IsInvertible := by
  have hzT : (extChartAt I x₀).symm z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa using (extChartAt I x₀).map_target hz
  refine isInvertible_of_nondegenerate fun v hv ↦ ?_
  have h0 : (trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z) v = 0 :=
    eq_zero_of_pseudoInner_eq_zero fun u ↦ by
      have h := hv ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ
        ((extChartAt I x₀).symm z) u)
      rwa [metricInChart_apply_of_mem_target hz,
        Trivialization.symmL_continuousLinearMapAt _ hzT] at h
  rw [← Trivialization.continuousLinearMapAt_symmL (R := ℝ) _ hzT v, h0, map_zero]

/-- The metric in a chart is the readout of the metric. -/
lemma metricInChart_eq_formInChart (x₀ : M) :
    metricInChart I x₀ = formInChart x₀ (fun x ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ)
      (E := TangentSpace I x)) := rfl

/-- Coordinate regularity of the metric from base and tangent bundle regularity of
the same order, in arbitrary dimension. -/
lemma contDiffOn_metricInChart_of_contMDiffVectorBundle
    {n : ℕ∞ω} [IsManifold I n M] [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] (x₀ : M) :
    ContDiffOn ℝ n (metricInChart I x₀) (extChartAt I x₀).target :=
  contDiffOn_formInChart_of_contMDiffVectorBundle
    (contMDiff_pseudoInnerSL I n E (TangentSpace I : M → Type _)).contMDiffOn

/-- Regularity in coordinates: a `C^n` metric has `C^n` components on the chart target. -/
lemma contDiffOn_metricInChart {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] (x₀ : M) :
    ContDiffOn ℝ n (metricInChart I x₀) (extChartAt I x₀).target := by
  have : IsManifold I n M := .of_le (n := n + 1) le_self_add
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact contDiffOn_metricInChart_of_contMDiffVectorBundle x₀

end

end PseudoRiemannian

/-!
## B. The Levi-Civita connection in a chart
-/

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian

public section

variable [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {x₀ : M}

omit [I.Boundaryless] in
/-- The connection coefficients of a Levi-Civita connection are the Christoffel symbols of the
metric at every interior point of every chart, corners allowed (O'Neill, Definition 3.12 and
Proposition 3.13(2)): torsion-freeness makes the coefficients symmetric, and metric compatibility
on coordinate fields, `∂_u g(v, w) = g(Γ(u, v), w) + g(v, Γ(u, w))`, then forces the Koszul
formula. -/
lemma connectionCoeff_eq_christoffel_of_mem_interior (hcov : cov.IsPseudoLeviCivitaConnection)
    {z : E} (hzi : z ∈ interior (extChartAt I x₀).target) :
    cov.connectionCoeff x₀ z = christoffel (metricInChart I x₀) z := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hz : z ∈ (extChartAt I x₀).target := interior_subset hzi
  have hx : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  have hzx : extChartAt I x₀ ((extChartAt I x₀).symm z) = z := (extChartAt I x₀).right_inv hz
  set eT := trivializationAt E (TangentSpace I) x₀
  set G := metricInChart I x₀
  set Γ := cov.connectionCoeff x₀
  set x := (extChartAt I x₀).symm z
  have hxT : x ∈ eT.baseSet := by simpa [eT] using hx
  have hG : DifferentiableAt ℝ G z :=
    ((contDiffOn_metricInChart (n := 1) x₀).differentiableOn one_ne_zero).differentiableAt
      (mem_of_superset (isOpen_interior.mem_nhds hzi) interior_subset)
  have hinv : (G z).IsInvertible := isInvertible_metricInChart hz
  have hsymm : ∀ᶠ y in 𝓝 z, ∀ u v, G y u v = G y v u := by
    filter_upwards [isOpen_interior.mem_nhds hzi] with y hy
      using metricInChart_comm (interior_subset hy)
  have hc (a : E) : MDiffAt (T% (fun y ↦ eT.symmL ℝ y a)) x :=
    ((eT.contMDiffOn_symmL_const (n := 1) a).contMDiffAt
      (eT.open_baseSet.mem_nhds hxT)).mdifferentiableAt one_ne_zero
  have hΓ (a b : E) : cov (fun y ↦ eT.symmL ℝ y b) x (eT.symmL ℝ x a) = eT.symmL ℝ x (Γ z a b) := by
    rw [← hzx, connectionCoeff_apply_eq_cov cov hx hxT, eT.symmL_continuousLinearMapAt hxT]
  have hcomm (a b : E) : Γ z a b = Γ z b a := by
    rw [← hzx, connectionCoeff_apply cov hx hxT, connectionCoeff_apply cov hx hxT,
      localConnectionForm_comm cov hcov.torsion hx]
  have hpair (p q : E) : pseudoInner ℝ (eT.symmL ℝ x p) (eT.symmL ℝ x q) = G z p q := by
    rw [← hzx]
    exact (metricInChart_apply hx p q).symm
  have hmet (a b c : E) : fderiv ℝ G z a b c = G z (Γ z a b) c + G z b (Γ z a c) := by
    have h := hcov.isPseudoMetricCompatible.mvfderiv_inner_eq (fun y ↦ eT.symmL ℝ y a) (hc b) (hc c)
    have hev : (fun y ↦ pseudoInner ℝ (eT.symmL ℝ y b) (eT.symmL ℝ y c)) =ᶠ[𝓝 x]
        (fun w ↦ G w b c) ∘ extChartAt I x₀ := by
      filter_upwards [(chartAt H x₀).open_source.mem_nhds hx] with y hy
      exact (metricInChart_apply hy b c).symm
    have hGbc : DifferentiableAt ℝ (fun w ↦ G w b c) (extChartAt I x₀ x) := by
      rw [hzx]
      exact (hG.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)
    dsimp only at h
    rw [hev.mvfderiv_eq, mvfderiv_comp_extChartAt hx hGbc, eT.continuousLinearMapAt_symmL hxT,
      hzx, hΓ, hΓ, hpair, hpair] at h
    rw [fderiv_apply₂ hG, h]
  ext a b
  refine hinv.injective (ext fun c ↦ ?_)
  rw [apply_christoffel hinv a b c, hmet a b c, hmet b a c, hmet c a b, hcomm b a, hcomm c a,
    hcomm c b, metricInChart_comm hz b (Γ z a c)]
  ring

/-- The connection coefficients of a Levi-Civita connection are the Christoffel symbols of the
metric in every chart of a manifold without boundary
(`IsPseudoLeviCivitaConnection.connectionCoeff_eq_christoffel_of_mem_interior`). -/
lemma connectionCoeff_eq_christoffel (hcov : cov.IsPseudoLeviCivitaConnection) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    cov.connectionCoeff x₀ z = christoffel (metricInChart I x₀) z :=
  hcov.connectionCoeff_eq_christoffel_of_mem_interior
    (by rwa [(isOpen_extChartAt_target x₀).interior_eq])

/-- Near a chart point, the connection coefficients of a Levi-Civita connection are the
Christoffel symbols. -/
lemma connectionCoeff_eventuallyEq_christoffel (hcov : cov.IsPseudoLeviCivitaConnection) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    cov.connectionCoeff x₀ =ᶠ[𝓝 z] christoffel (metricInChart I x₀) := by
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with y hy
  exact hcov.connectionCoeff_eq_christoffel hy

/-- The Levi-Civita connection in a chart (O'Neill, Proposition 3.13): the readout of `∇_u Y`
is the derivative of the readout of `Y` along the readout of `u`, plus `Γ(u, Y)` with `Γ` the
Christoffel symbols of the metric in the chart. -/
lemma continuousLinearMapAt_apply (hcov : cov.IsPseudoLeviCivitaConnection) {x : M}
    (hx : x ∈ (chartAt H x₀).source) {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x (cov Y x u) =
      fderiv ℝ (fun z ↦ (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ
          ((extChartAt I x₀).symm z) (Y ((extChartAt I x₀).symm z))) (extChartAt I x₀ x)
          ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x u) +
        christoffel (metricInChart I x₀) (extChartAt I x₀ x)
          ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x u)
          ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x (Y x)) := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  rw [continuousLinearMapAt_apply_eq_connectionCoeff cov hx (by simpa using hx) hY,
    hcov.connectionCoeff_eq_christoffel ((extChartAt I x₀).map_source (by simpa using hx))]

/-- Coordinate fields in a chart: `∇_u ∂_w` reads `Γ(u, w)`, with `Γ` the Christoffel symbols
of the metric in the chart, for every direction `u`. -/
lemma continuousLinearMapAt_apply_symmL (hcov : cov.IsPseudoLeviCivitaConnection) {x : M}
    (hx : x ∈ (chartAt H x₀).source) (w : E) (u : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x
        (cov (fun y ↦ (trivializationAt E (TangentSpace I) x₀).symmL ℝ y w) x u) =
      christoffel (metricInChart I x₀) (extChartAt I x₀ x)
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x u) w := by
  rw [CovariantDerivative.continuousLinearMapAt_apply_symmL cov hx (by simpa using hx),
    hcov.connectionCoeff_eq_christoffel ((extChartAt I x₀).map_source (by simpa using hx))]

/-- The **geodesic equations** (O'Neill, Corollary 3.21): a curve has zero acceleration at `t`
for a Levi-Civita connection exactly when its chart representative solves
`z'' + Γ(z', z') = 0` with `Γ` the Christoffel symbols of the metric in the chart. -/
lemma acceleration_eq_zero_iff (hcov : cov.IsPseudoLeviCivitaConnection) (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    {t : ℝ} (ht : γ t ∈ (chartAt H x₀).source) (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    cov.acceleration γ t = 0 ↔
      deriv (deriv (extChartAt I x₀ ∘ γ)) t +
        christoffel (metricInChart I x₀) (extChartAt I x₀ (γ t))
          (deriv (extChartAt I x₀ ∘ γ) t) (deriv (extChartAt I x₀ ∘ γ) t) = 0 := by
  rw [cov.acceleration_eq_zero_iff γ ht hγ,
    hcov.connectionCoeff_eq_christoffel ((extChartAt I x₀).map_source (by simpa using ht))]

variable [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative cov 1]

/-- The curvature tensor of a Levi-Civita connection in a chart (O'Neill, Lemma 3.38, with the
sign `R = -R^{O'Neill}` of `CovariantDerivative.curvature`):
`R(∂_u, ∂_v)∂_w = ∂_u Γ(v, w) - ∂_v Γ(u, w) + Γ(u, Γ(v, w)) - Γ(v, Γ(u, w))`, with `Γ` the
Christoffel symbols of the metric in the chart. -/
lemma continuousLinearMapAt_curvatureTensor (hcov : cov.IsPseudoLeviCivitaConnection) {x : M}
    (hx : x ∈ (chartAt H x₀).source) (u v w : E) :
    (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x
        (cov.curvatureTensor x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x u)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w)) =
      fderiv ℝ (christoffel (metricInChart I x₀)) (extChartAt I x₀ x) u v w -
          fderiv ℝ (christoffel (metricInChart I x₀)) (extChartAt I x₀ x) v u w +
        christoffel (metricInChart I x₀) (extChartAt I x₀ x) u
          (christoffel (metricInChart I x₀) (extChartAt I x₀ x) v w) -
        christoffel (metricInChart I x₀) (extChartAt I x₀ x) v
          (christoffel (metricInChart I x₀) (extChartAt I x₀ x) u w) := by
  have h := hcov.connectionCoeff_eventuallyEq_christoffel
    ((extChartAt I x₀).map_source (x := x) (by simpa using hx))
  rw [CovariantDerivative.continuousLinearMapAt_curvatureTensor cov hx (by simpa using hx),
    h.fderiv_eq, h.eq_of_nhds]

end

end CovariantDerivative.IsPseudoLeviCivitaConnection
