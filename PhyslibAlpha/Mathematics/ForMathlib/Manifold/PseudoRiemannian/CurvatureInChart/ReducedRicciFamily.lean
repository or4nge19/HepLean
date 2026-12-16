/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.HomogeneousQuadratic
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart.ReducedRicci

/-!
# Regularity of the reduced Ricci operator in families

The inverse-metric contraction, the contracted Christoffel vector, and the Ricci and reduced Ricci
tensors in a fixed chart are jointly `C^m` in a `C^(m+2)` family of metrics, analytic families
included.

## i. Overview

Hence the first-order part `reducedRicciFirstOrder G P` is jointly real analytic in
`(G, P)` at invertible `G`, homogeneous of degree two in `P`, and equal to the `QuadraticMap`
`reducedRicciQuadraticMap G` built from half its Hessian in `P`.

* `PseudoRiemannian.reducedRicciQuadraticMap G`: the quadratic map in the first derivative given
  by half the Hessian of `P ↦ reducedRicciFirstOrder G P` at `0`.

## ii. Key results

* `PseudoRiemannian.contDiffAt_contractInverseMetric`, `contDiffAt_waveGaugeVectorInChart_family`,
  `contDiffAt_ricciInChart_family`, `contDiffAt_reducedRicciInChart_family`: joint regularity in
  families.
* `PseudoRiemannian.analyticAt_reducedRicciFirstOrder`: the first-order part is analytic in the
  metric value and its first derivative where the metric value is invertible.
* `PseudoRiemannian.reducedRicciFirstOrder_smul`: it is homogeneous of degree two in the first
  derivative.
* `PseudoRiemannian.reducedRicciQuadraticMap_apply`: at invertible `G` it is the quadratic map
  `reducedRicciQuadraticMap G`.

## iii. Table of contents

- A. Regularity of the reduced Ricci operator in families

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.HomogeneousQuadratic`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart.ReducedRicci`
-/

/-!
## A. Regularity of the reduced Ricci operator in families
-/

public section

open ContinuousLinearMap Module
open scoped ContDiff Topology

namespace PseudoRiemannian

variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Form" => E →L[ℝ] E →L[ℝ] ℝ

/-- Contraction in an invertible metric preserves joint regularity of tensor families. -/
lemma contDiffAt_contractInverseMetric {G : P → Form} {T : P → E →L[ℝ] E →L[ℝ] F}
    {p : P} {m : ℕ∞ω} (hG : ContDiffAt ℝ m G p) (hT : ContDiffAt ℝ m T p)
    (hi : (G p).IsInvertible) : ContDiffAt ℝ m (fun y ↦ contractInverseMetric (G y) (T y)) p := by
  let b := Module.finBasis ℝ E
  have hI := hi.contDiffAt_map_inverse.comp p hG
  simp_rw [contractInverseMetric_eq_sum b]
  exact ContDiffAt.sum fun i _ ↦ (hT.clm_apply contDiffAt_const).clm_apply
    (hI.clm_apply (contDiffAt_const (c := (b.coord i).toContinuousLinearMap)))

/-- The contracted Christoffel vector of a jointly `C^(m+1)` family is jointly `C^m` wherever its
metric is invertible. -/
lemma contDiffAt_waveGaugeVectorInChart_family {G : P × E → Form} {p : P × E} {m : ℕ∞ω}
    (hG : ContDiffAt ℝ (m + 1) G p) (hi : (G p).IsInvertible) :
    ContDiffAt ℝ m (fun y : P × E ↦ waveGaugeVectorInChart (fun z ↦ G (y.1, z)) y.2) p :=
  contDiffAt_contractInverseMetric (hG.of_le le_self_add) (contDiffAt_christoffel_family hG hi) hi

/-- Joint regularity of the Ricci tensor in a fixed chart. -/
lemma contDiffAt_ricciInChart_family {G : P × E → Form} {p : P × E} {m : ℕ∞ω}
    (hG : ContDiffAt ℝ (m + 2) G p) (hi : (G p).IsInvertible) :
    ContDiffAt ℝ m (fun y : P × E ↦ ricciInChart (fun z ↦ G (y.1, z)) y.2) p := by
  have hG' : ContDiffAt ℝ ((m + 1) + 1) G p := by
    simpa only [add_assoc, one_add_one_eq_two] using hG
  let C := fun y : P × E ↦ christoffel (fun z ↦ G (y.1, z)) y.2
  have hc : ContDiffAt ℝ (m + 1) C p := contDiffAt_christoffel_family hG' hi
  have hd := contDiffAt_fderiv_snd (m := m) hc
  have h0 : ContDiffAt ℝ m C p := hc.of_le le_self_add
  have hDC (u v w : E) := ((hd.clm_apply (contDiffAt_const (c := u))).clm_apply
    (contDiffAt_const (c := v))).clm_apply (contDiffAt_const (c := w))
  have hCC (u v w : E) := (h0.clm_apply (contDiffAt_const (c := u))).clm_apply
    ((h0.clm_apply (contDiffAt_const (c := v))).clm_apply (contDiffAt_const (c := w)))
  let tr : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_clm_apply]
  intro w
  rw [contDiffWithinAt_univ]
  apply tr.contDiff.contDiffAt.comp p (f := fun y : P × E ↦
    (riemannInChartLM (fun z ↦ G (y.1, z)) y.2 v w).toContinuousLinearMap)
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro u
  rw [contDiffWithinAt_univ]
  exact ((((hDC u v w).sub (hDC v u w)).add (hCC u v w)).sub (hCC v u w))

/-- The reduced Ricci tensor of a jointly `C^(m+2)` metric family is jointly `C^m` at
an invertible value; this includes smooth and analytic families. -/
lemma contDiffAt_reducedRicciInChart_family {G : P × E → Form} {p : P × E} {m : ℕ∞ω}
    (hG : ContDiffAt ℝ (m + 2) G p) (hi : (G p).IsInvertible) :
    ContDiffAt ℝ m (fun y : P × E ↦ reducedRicciInChart (fun z ↦ G (y.1, z)) y.2) p := by
  have hG' : ContDiffAt ℝ ((m + 1) + 1) G p := by
    simpa only [add_assoc, one_add_one_eq_two] using hG
  have hH := contDiffAt_waveGaugeVectorInChart_family hG' hi
  have hD := (hG.of_le (show m ≤ m + 2 from le_self_add)).clm_comp (contDiffAt_fderiv_snd hH)
  have hR := contDiffAt_ricciInChart_family hG hi
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_clm_apply]
  intro w
  rw [contDiffWithinAt_univ]
  have hE (v w : E) :=
    (hD.clm_apply (contDiffAt_const (c := v))).clm_apply (contDiffAt_const (c := w))
  exact ((hR.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
    (((hE v w).add (hE w v)).const_smul ((2 : ℝ)⁻¹))

section FirstOrder

/-!
Lean's default `maxSynthPendingDepth` (Mathlib itself builds with `3`) cannot find the
operator norm on the triply nested space `E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ` of first derivatives of a
metric. The two scoped instances below are that canonical norm, stated once.
-/

/-- The operator norm on first derivatives of a metric field: the canonical instance
`ContinuousLinearMap.toNormedAddCommGroup`, stated at this type. -/
noncomputable scoped instance instNormedAddCommGroupMetricDerivative :
    NormedAddCommGroup (E →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E) (F := Form)

/-- The real normed-space structure on first derivatives of a metric field: the canonical
instance `ContinuousLinearMap.toNormedSpace`, stated at this type. -/
noncomputable scoped instance instNormedSpaceMetricDerivative : NormedSpace ℝ (E →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := E) (F := Form)

/-- The first-order part is jointly real analytic in the metric and its first
derivative on the open set where the metric is invertible. -/
lemma analyticAt_reducedRicciFirstOrder {G : Form} (L : E →L[ℝ] Form) (hi : G.IsInvertible) :
    AnalyticAt ℝ (fun p : Form × (E →L[ℝ] Form) ↦ reducedRicciFirstOrder p.1 p.2) (G, L) := by
  let a := fun p : (Form × (E →L[ℝ] Form)) × E ↦ p.1.1 + p.1.2 p.2
  have ha : ContDiff ℝ (ω + 2) a := (contDiff_fst.comp contDiff_fst).add
    ((contDiff_snd.comp contDiff_fst).clm_apply contDiff_snd)
  have h0 : (a ((G, L), 0)).IsInvertible := by
    have he : a ((G, L), 0) = G := by ext u v; simp [a]
    rwa [he]
  have hr := contDiffAt_reducedRicciInChart_family (m := ω) ha.contDiffAt h0
  have hι : ContDiff ℝ ω (fun q : Form × (E →L[ℝ] Form) ↦ (q, (0 : E))) :=
    contDiff_id.prodMk contDiff_const
  exact (hr.comp (G, L) hι.contDiffAt).analyticAt

/-- The first-order part of the reduced Ricci operator is homogeneous of degree two
in the first derivative of the metric, including at a zero or negative dilation. -/
lemma reducedRicciFirstOrder_smul (G : Form)
    (L : E →L[ℝ] Form) (c : ℝ) :
    reducedRicciFirstOrder G (c • L) = c ^ 2 • reducedRicciFirstOrder G L := by
  let a := fun y : E ↦ G + L y
  let b := fun y : E ↦ G + (c • L) y
  have he (y : E) : b y = a (c • y) := by simp [b, a]
  obtain ⟨_, hDa, _⟩ := affineJet_spec G L
  have ha (y : E) : fderiv ℝ a y = L := congrFun hDa y
  have hb (y : E) : fderiv ℝ b y = c • L := congrFun (affineJet_spec G (c • L)).2.1 y
  have hC (y : E) : christoffel b y = c • christoffel a (c • y) := by
    ext u v
    simp only [christoffel_apply, smul_apply, hb, ha, he]
    rw [← ((a (c • y)).inverse).map_smul]
    congr 1
    ext w
    simp only [flip_smul, smul_apply, sub_apply, add_apply, smul_eq_mul, flip_apply]
    ring
  let basis := Module.finBasis ℝ E
  have hH (y : E) : waveGaugeVectorInChart b y = c • waveGaugeVectorInChart a (c • y) := by
    simp only [waveGaugeVectorInChart, he, hC, contractInverseMetric_eq_sum basis, smul_apply,
      Finset.smul_sum]
  have haz : a 0 = G := by ext u v; simp [a]
  have hib : b 0 = G := by simpa only [he, smul_zero] using haz
  have hDC (v : E) : fderiv ℝ (christoffel b) 0 v = c ^ 2 • fderiv ℝ (christoffel a) 0 v := by
    rw [funext hC]
    simpa only [smul_zero, smul_apply] using
      congrArg (fun T ↦ T v) (fderiv_smul_comp_smul (𝕜 := ℝ) (christoffel a) c 0)
  have hDH (v : E) : fderiv ℝ (waveGaugeVectorInChart b) 0 v =
      c ^ 2 • fderiv ℝ (waveGaugeVectorInChart a) 0 v := by
    rw [funext hH]
    simpa only [smul_zero, smul_apply] using
      congrArg (fun T ↦ T v) (fderiv_smul_comp_smul (𝕜 := ℝ) (waveGaugeVectorInChart a) c 0)
  have hR (v w : E) : riemannInChartLM b 0 v w = c ^ 2 • riemannInChartLM a 0 v w := by
    ext u
    simp only [riemannInChartLM, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, hDC,
      hC, smul_apply, smul_zero, map_smul, smul_sub, smul_add, smul_smul, sq]
  ext v w
  change reducedRicciInChart b 0 v w = c ^ 2 * reducedRicciInChart a 0 v w
  rw [reducedRicciInChart_apply, reducedRicciInChart_apply, ricciInChart_apply, ricciInChart_apply,
    hR, map_smul, hDH, hDH, hib, haz]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The quadratic map of the first derivative in the reduced Ricci operator, built from half the
Hessian at `P = 0` of `P ↦ reducedRicciFirstOrder G P`. At invertible `G` it is that map
(`reducedRicciQuadraticMap_apply`). -/
@[expose] noncomputable def reducedRicciQuadraticMap (G : Form) :
    QuadraticMap ℝ (E →L[ℝ] Form) Form :=
  LinearMap.BilinMap.toQuadraticMap
    ((2 : ℝ)⁻¹ • (secondFDeriv ℝ (reducedRicciFirstOrder G) 0).toLinearMap₁₂)

/-- The lower-order part of the operator is a vector-valued quadratic map in the first
derivative. Evaluating its canonical quadratic map recovers the affine-jet coefficient. -/
lemma reducedRicciQuadraticMap_apply {G : Form} (hi : G.IsInvertible) (L : E →L[ℝ] Form) :
    reducedRicciQuadraticMap G L = reducedRicciFirstOrder G L := by
  have hj := (analyticAt_reducedRicciFirstOrder (0 : E →L[ℝ] Form) hi).contDiffAt (n := 2)
  have hι : ContDiffAt ℝ 2 (fun T : E →L[ℝ] Form ↦ (G, T)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hq : ContDiffAt ℝ 2 (reducedRicciFirstOrder G) 0 := hj.comp 0 hι
  have hh := hq.sndFDeriv_apply_of_quadratic_line L
    (a := reducedRicciFirstOrder G L)
    (Filter.Eventually.of_forall fun t ↦ by simpa using reducedRicciFirstOrder_smul G L t)
  ext u v
  change (2 : ℝ)⁻¹ * secondFDeriv ℝ (reducedRicciFirstOrder G) 0 L L u v = _
  change secondFDeriv ℝ (reducedRicciFirstOrder G) 0 L L = _ at hh
  rw [hh]
  simp

end FirstOrder

end PseudoRiemannian
