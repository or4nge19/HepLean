/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart.RicciSymbol
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Symmetric
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Trace.Contraction

/-!
# The reduced Ricci operator in a chart

For a field of forms `g` in a chart, the contracted Christoffel vector
`H = waveGaugeVectorInChart g`, `H^k = g^{ij} Γ^k_{ij}`, is the inverse-metric contraction of the
Christoffel symbols; coordinates in which it vanishes are called harmonic.

## i. Overview

The reduced Ricci
tensor `reducedRicciInChart g` subtracts from the Ricci tensor in the chart the symmetrized
derivative of `H`, its index lowered after differentiation:
`Ric^H(v, w) = Ric(v, w) - (g(∂_v H, w) + g(∂_w H, v)) / 2`.

The reduced operator is quasilinear: its second-order part is `-½ g^{ij} ∂_i ∂_j g`, and the rest,
`reducedRicciFirstOrder (g z) (Dg z)`, depends only on the first jet. In Lorentzian signature the
second-order part is the wave operator on each component of the metric, which is how the Einstein
equations become a system of wave equations in harmonic (wave) gauge.

* `PseudoRiemannian.contractInverseMetric G T`: the contraction of a vector-valued two-tensor `T`
  with the inverse of the form `G`.
* `PseudoRiemannian.waveGaugeVectorInChart g z`: the contracted Christoffel vector.
* `PseudoRiemannian.reducedRicciInChart g z`: the reduced Ricci tensor.
* `PseudoRiemannian.reducedRicciFirstOrder G P`: its first-order part, the reduced Ricci tensor
  at `0` of the affine field `y ↦ G + P y`.

## ii. Key results

* `PseudoRiemannian.reducedRicciInChart_sub_of_firstJet`: two symmetric `C²` germs with a common
  first jet differ in reduced Ricci by `-½` the `g⁻¹`-trace of the difference of their Hessians.
* `PseudoRiemannian.reducedRicciInChart_eq_wave_add_firstOrder`: hence the reduced Ricci tensor
  is `-½ g⁻¹ ∂²g + reducedRicciFirstOrder (g z) (Dg z)`.
* `PseudoRiemannian.reducedRicciInChart_eq_ricci_of_harmonic`,
  `ricci_symmL_eq_reducedRicciInChart`: where the contracted Christoffel vector vanishes near the
  point, the Ricci tensor, in the chart and on coordinate vectors of a manifold, is the reduced
  one.
* `PseudoRiemannian.reducedRicciInChart_metricInChart_eq_wave_add_firstOrder`,
  `ricci_symmL_eq_wave_add_firstOrder`: the same decomposition for the metric of a manifold in a
  chart, for a `C²` metric on a `C³` manifold.

## iii. Table of contents

- A. The reduced Ricci operator in a chart

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart.RicciSymbol`
* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Symmetric`
* `PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Trace.Contraction`
-/

/-!
## A. The reduced Ricci operator in a chart
-/

public section

open ContinuousLinearMap Module Filter
open scoped ContDiff Topology

namespace PseudoRiemannian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Form" => E →L[ℝ] E →L[ℝ] ℝ

/-- Inverse-metric contraction of a vector-valued two-tensor in a chart. For a non-invertible
`G` the junk value `G.inverse = 0` makes the contraction `0`. -/
@[expose] noncomputable def contractInverseMetric (G : Form) (T : E →L[ℝ] E →L[ℝ] F) : F :=
  LinearMap.contractBilinear T.toLinearMap₁₂
    (G.inverse.toLinearMap.comp
      (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap)

/-- The inverse metric raises the dual basis in the second argument of the tensor. -/
lemma contractInverseMetric_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (G : Form) (T : E →L[ℝ] E →L[ℝ] F) :
    contractInverseMetric G T = ∑ i, T (b i) (G.inverse (b.coord i).toContinuousLinearMap) := by
  apply LinearMap.contractBilinear_eq_sum

/-- For scalar forms, contraction with the inverse of a symmetric form is the trace of
the endomorphism obtained by raising the output covector. -/
lemma contractInverseMetric_eq_trace {G : Form} (hs : ∀ u v, G u v = G v u) (T : Form) :
    contractInverseMetric G T = LinearMap.trace ℝ E (G.inverse ∘L T).toLinearMap := by
  classical
  let b := Module.finBasis ℝ E
  rw [contractInverseMetric_eq_sum b, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [Matrix.diag_apply, LinearMap.toMatrix_apply] using
    (apply_inverse_comm hs (b.coord i).toContinuousLinearMap (T (b i))).symm

/-- On a pseudo-inner product space, scalar contraction is the metric trace. -/
lemma contractInverseMetric_flatEquiv [PseudoInnerProductSpace ℝ E] (T : Form) :
    contractInverseMetric ((PseudoInnerProductSpace.sharpEquiv E).symm : Form) T =
      PseudoInnerProductSpace.metricTrace T := by
  classical
  let b := Module.finBasis ℝ E
  rw [contractInverseMetric_eq_sum b, PseudoInnerProductSpace.metricTrace_eq_sum b, inverse_equiv]
  rfl

/-- The contracted Christoffel vector of the chosen coordinate system. -/
@[expose] noncomputable def waveGaugeVectorInChart (g : E → Form) (z : E) : E :=
  contractInverseMetric (g z) (christoffel g z)

/-- Lowering the contracted Christoffel vector gives `waveGaugeInChart`. -/
lemma apply_waveGaugeVectorInChart {g : E → Form} {z : E} (hs : ∀ u v, g z u v = g z v u)
    (w : E) : g z (waveGaugeVectorInChart g z) w = waveGaugeInChart g z w := by
  classical
  let b := Module.finBasis ℝ E
  rw [waveGaugeVectorInChart, contractInverseMetric_eq_sum b, map_sum, sum_apply, waveGaugeInChart,
    LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e := (b.coord i).toContinuousLinearMap
  let covector := (g z).flip w ∘L christoffel g z (b i)
  simpa [e, covector, Matrix.diag_apply, LinearMap.toMatrix_apply] using
    (apply_inverse_comm hs e covector).symm

/-- The reduced Ricci tensor in a fixed chart. In components the correction is
`(g_{kν} ∂_μ Hᵏ + g_{kμ} ∂_ν Hᵏ)/2` for the contracted Christoffel vector `H`. -/
@[expose] noncomputable def reducedRicciInChart (g : E → Form) (z : E) : Form :=
  let D := g z ∘L fderiv ℝ (waveGaugeVectorInChart g) z
  ricciInChart g z - (2 : ℝ)⁻¹ • (D + D.flip)

lemma reducedRicciInChart_apply (g : E → Form) (z v w : E) :
    reducedRicciInChart g z v w = ricciInChart g z v w -
      (g z (fderiv ℝ (waveGaugeVectorInChart g) z v) w +
       g z (fderiv ℝ (waveGaugeVectorInChart g) z w) v) / 2 := by
  simp [reducedRicciInChart, div_eq_mul_inv, mul_comm, mul_add]

/-- Where the contracted Christoffel vector vanishes near `z`, the reduced Ricci tensor at `z` is
the Ricci tensor. -/
lemma reducedRicciInChart_eq_ricci_of_harmonic {g : E → Form} {z : E}
    (h : ∀ᶠ y in 𝓝 z, waveGaugeVectorInChart g y = 0) :
    reducedRicciInChart g z = ricciInChart g z := by
  have he : waveGaugeVectorInChart g =ᶠ[𝓝 z] fun _ ↦ 0 := h
  ext v w
  simp [reducedRicciInChart_apply, he.fderiv_eq]

/-- The derivative of the contracted Christoffel vector. In a fixed basis both the
connection coefficients and the raised dual basis vary with the metric. -/
lemma fderiv_waveGaugeVectorInChart_apply {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    {g : E → Form} {z : E} (hg : ContDiffAt ℝ 2 g z) (hi : (g z).IsInvertible) (v : E) :
    fderiv ℝ (waveGaugeVectorInChart g) z v = ∑ i,
      (fderiv ℝ (christoffel g) z v (b i) ((g z).inverse (b.coord i).toContinuousLinearMap) +
       christoffel g z (b i)
         (fderiv ℝ (fun y ↦ (g y).inverse) z v (b.coord i).toContinuousLinearMap)) := by
  classical
  have hI : DifferentiableAt ℝ (fun y ↦ (g y).inverse) z :=
    ((hi.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero).comp z
    (hg.differentiableAt (by norm_num))
  have hC := (contDiffAt_christoffel hg hi).differentiableAt one_ne_zero
  let D := fun i : ι ↦ fun y : E ↦
    christoffel g y (b i) ((g y).inverse (b.coord i).toContinuousLinearMap)
  have hD (i : ι) : DifferentiableAt ℝ (D i) z :=
    (hC.clm_apply (differentiableAt_const _)).clm_apply (hI.clm_apply (differentiableAt_const _))
  have he : waveGaugeVectorInChart g = fun y ↦ ∑ i, D i y :=
    funext fun y ↦ contractInverseMetric_eq_sum b _ _
  rw [he, (HasFDerivAt.fun_sum (fun i _ ↦ (hD i).hasFDerivAt)).fderiv, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hd := ((hC.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) z)).clm_apply
    (hI.hasFDerivAt.clm_apply (hasFDerivAt_const (b.coord i).toContinuousLinearMap z))).fderiv
  rw [show fderiv ℝ (D i) z = _ from hd]
  simp [add_comm]

omit [FiniteDimensional ℝ E] in
/-- The inner two evaluations of the second Fréchet derivative commute with scalar
evaluation of a metric field. -/
lemma fderiv_fderiv_apply₂ {g : E → Form} {z : E} (hg : ContDiffAt ℝ 2 g z) (u v a b : E) :
    secondFDeriv ℝ g z u v a b =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun p ↦ g p a b) y v) z u := by
  have hD := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : (fun y ↦ fderiv ℝ g y v a b) =ᶠ[𝓝 z] fun y ↦ fderiv ℝ (fun p ↦ g p a b) y v := by
    filter_upwards [hg.eventually (by simp)] with y hy using
      fderiv_apply₂ (hy.differentiableAt (by norm_num)) v a b
  rw [← he.fderiv_eq, (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).clm_apply
    (hasFDerivAt_const a z)).clm_apply (hasFDerivAt_const b z)).fderiv]
  simp

/-- Evaluation of a dual coordinate in an orthogonal basis for an invertible form.
The diagonal entries may have either sign. -/
lemma coord_eq_smul_of_orthogonal {ι : Type*} (b : Basis ι ℝ E)
    {G : Form} (hi : G.IsInvertible) (ho : G.toBilinForm.IsOrthoᵢ b) (i : ι) :
    (b.coord i).toContinuousLinearMap = (G (b i) (b i))⁻¹ • G (b i) := by
  classical
  have hsep : G.toBilinForm.SeparatingLeft := fun x hx ↦ hi.injective (ext fun y ↦ by
    simpa only [toBilinForm_apply, map_zero, zero_apply] using hx y)
  have hne : G (b i) (b i) ≠ 0 := ho.not_isOrtho_basis_self_of_separatingLeft hsep i
  apply LinearMap.toContinuousLinearMap.symm.injective
  apply b.ext
  intro j
  change b.repr (b j) i = (G (b i) (b i))⁻¹ * G (b i) (b j)
  by_cases he : i = j
  · subst j
    simp [hne]
  · have hz : G (b i) (b j) = 0 := ho he
    simp [he, hz]

/-- The derivative of the inverse metric depends only on the first jet of the metric. -/
lemma fderiv_inverse_eq_of_firstJet {g₁ g₂ : E → Form} {z₁ z₂ : E}
    (h₁ : DifferentiableAt ℝ g₁ z₁) (h₂ : DifferentiableAt ℝ g₂ z₂)
    (hi : (g₁ z₁).IsInvertible) (h0 : g₁ z₁ = g₂ z₂) (h1 : fderiv ℝ g₁ z₁ = fderiv ℝ g₂ z₂) :
    fderiv ℝ (fun y ↦ (g₁ y).inverse) z₁ = fderiv ℝ (fun y ↦ (g₂ y).inverse) z₂ := by
  have hi₂ := h0 ▸ hi
  change fderiv ℝ (inverse ∘ g₁) z₁ = fderiv ℝ (inverse ∘ g₂) z₂
  rw [fderiv_comp z₁ ((hi.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero) h₁,
      fderiv_comp z₂ ((hi₂.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero) h₂,
      h0, h1]

omit [FiniteDimensional ℝ E] in
/-- The Christoffel symbol depends only on the first jet of the metric. -/
lemma christoffel_eq_of_firstJet {g₁ g₂ : E → Form} {z₁ z₂ : E}
    (h0 : g₁ z₁ = g₂ z₂) (h1 : fderiv ℝ g₁ z₁ = fderiv ℝ g₂ z₂) :
    christoffel g₁ z₁ = christoffel g₂ z₂ := by
  ext u v
  rw [christoffel_apply, christoffel_apply, h0, h1]

/-- The lowered derivative of the Christoffel symbol: the Koszul combination of the
Hessian of the metric, minus the derivative of the metric on the Christoffel symbol. -/
lemma apply_fderiv_christoffel_eq_secondFDeriv {g : E → Form} {z : E}
    (hg : ContDiffAt ℝ 2 g z) (hi : (g z).IsInvertible) (u v w c : E) :
    g z (fderiv ℝ (christoffel g) z u v w) c =
      (secondFDeriv ℝ g z u v w c + secondFDeriv ℝ g z u w v c -
       secondFDeriv ℝ g z u c v w) / 2 - fderiv ℝ g z u (christoffel g z v w) c := by
  rw [fderiv_christoffel_apply ((contDiffAt_christoffel hg hi).differentiableAt one_ne_zero),
    apply_fderiv_christoffel_apply hg hi, fderiv_fderiv_apply₂ hg, fderiv_fderiv_apply₂ hg,
    fderiv_fderiv_apply₂ hg]

omit [FiniteDimensional ℝ E] in
/-- The Hessian of an eventually symmetric field of forms is symmetric in the form slots. -/
lemma secondFDeriv_comm_of_eventually_symm {g : E → Form} {z : E} (hg : ContDiffAt ℝ 2 g z)
    (hs : ∀ᶠ y in 𝓝 z, ∀ v w, g y v w = g y w v) (u v a b : E) :
    secondFDeriv ℝ g z u v a b = secondFDeriv ℝ g z u v b a := by
  rw [fderiv_fderiv_apply₂ hg, fderiv_fderiv_apply₂ hg]
  have he : (fun y ↦ g y a b) =ᶠ[𝓝 z] fun y ↦ g y b a := hs.mono fun y hy ↦ hy a b
  have hd : (fun y ↦ fderiv ℝ (fun p ↦ g p a b) y v) =ᶠ[𝓝 z]
      fun y ↦ fderiv ℝ (fun p ↦ g p b a) y v :=
    he.fderiv.mono fun _ hy ↦ congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hy
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L u) hd.fderiv_eq

/-- For two metric germs with a common first jet, the lowered difference of the derivatives
of their Christoffel symbols is the Koszul combination of the difference `S` of Hessians. -/
lemma apply_fderiv_christoffel_sub_of_firstJet {g₁ g₂ : E → Form} {z₁ z₂ : E}
    (hc₁ : ContDiffAt ℝ 2 g₁ z₁) (hc₂ : ContDiffAt ℝ 2 g₂ z₂) (hi : (g₁ z₁).IsInvertible)
    (h0 : g₁ z₁ = g₂ z₂) (h1 : fderiv ℝ g₁ z₁ = fderiv ℝ g₂ z₂)
    {S} (hS : S = secondFDeriv ℝ g₁ z₁ - secondFDeriv ℝ g₂ z₂)
    (u v w c : E) :
    g₁ z₁ ((fderiv ℝ (christoffel g₁) z₁ - fderiv ℝ (christoffel g₂) z₂) u v w) c =
      (S u v w c + S u w v c - S u c v w) / 2 := by
  have hi₂ := h0 ▸ hi
  subst hS
  simp only [sub_apply, map_sub]
  rw [apply_fderiv_christoffel_eq_secondFDeriv hc₁ hi, h0,
    apply_fderiv_christoffel_eq_secondFDeriv hc₂ hi₂, christoffel_eq_of_firstJet h0 h1, h1]
  ring

/-- For two metric germs with a common first jet, in a basis `b` orthogonal for their common
value, the derivatives of the contracted Christoffel vectors differ by the trace over `b` of the
difference of the derivatives of the Christoffel symbols. -/
lemma fderiv_waveGaugeVectorInChart_sub_of_firstJet {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    {g₁ g₂ : E → Form} {z₁ z₂ : E}
    (hc₁ : ContDiffAt ℝ 2 g₁ z₁) (hc₂ : ContDiffAt ℝ 2 g₂ z₂) (hi : (g₁ z₁).IsInvertible)
    (ho : (g₁ z₁).toBilinForm.IsOrthoᵢ b)
    (h0 : g₁ z₁ = g₂ z₂) (h1 : fderiv ℝ g₁ z₁ = fderiv ℝ g₂ z₂) (v : E) :
    fderiv ℝ (waveGaugeVectorInChart g₁) z₁ v - fderiv ℝ (waveGaugeVectorInChart g₂) z₂ v =
      ∑ i, (g₁ z₁ (b i) (b i))⁻¹ •
        (fderiv ℝ (christoffel g₁) z₁ - fderiv ℝ (christoffel g₂) z₂) v (b i) (b i) := by
  have hi₂ := h0 ▸ hi
  have hI := fderiv_inverse_eq_of_firstJet (hc₁.differentiableAt (by norm_num))
    (hc₂.differentiableAt (by norm_num)) hi h0 h1
  rw [fderiv_waveGaugeVectorInChart_apply b hc₁ hi, fderiv_waveGaugeVectorInChart_apply b hc₂ hi₂,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [christoffel_eq_of_firstJet h0 h1, hI, ← h0, add_sub_add_right_eq_sub,
    coord_eq_smul_of_orthogonal b hi ho, map_smul, hi.inverse_apply_self, map_smul, map_smul,
    ← smul_sub]
  rfl

/-- For two metric germs with a common first jet, in a basis `b` orthogonal for their common
value, the chart Ricci tensors differ by the contraction over `b` of the difference `C` of the
derivatives of the Christoffel symbols. -/
lemma ricciInChart_sub_of_firstJet {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    {g₁ g₂ : E → Form} {z₁ z₂ : E} (hi : (g₁ z₁).IsInvertible)
    (ho : (g₁ z₁).toBilinForm.IsOrthoᵢ b) (hs : ∀ v w, g₁ z₁ v w = g₁ z₁ w v)
    (h0 : g₁ z₁ = g₂ z₂) (h1 : fderiv ℝ g₁ z₁ = fderiv ℝ g₂ z₂)
    {C} (hC : C = fderiv ℝ (christoffel g₁) z₁ - fderiv ℝ (christoffel g₂) z₂) (v w : E) :
    ricciInChart g₁ z₁ v w - ricciInChart g₂ z₂ v w =
      ∑ i, (g₁ z₁ (b i) (b i))⁻¹ * g₁ z₁ (C (b i) v w - C v (b i) w) (b i) := by
  classical
  have hΓ := christoffel_eq_of_firstJet h0 h1
  subst hC
  rw [ricciInChart_apply, ricciInChart_apply, ← map_sub, LinearMap.trace_eq_matrix_trace ℝ b,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (b.coord i).toContinuousLinearMap
    ((riemannInChartLM g₁ z₁ v w - riemannInChartLM g₂ z₂ v w) (b i)) = _
  have he : (riemannInChartLM g₁ z₁ v w - riemannInChartLM g₂ z₂ v w) (b i) =
      (fderiv ℝ (christoffel g₁) z₁ - fderiv ℝ (christoffel g₂) z₂) (b i) v w -
        (fderiv ℝ (christoffel g₁) z₁ - fderiv ℝ (christoffel g₂) z₂) v (b i) w := by
    simp only [riemannInChartLM, LinearMap.sub_apply, sub_apply, LinearMap.coe_mk,
      AddHom.coe_mk, hΓ]
    abel
  rw [coord_eq_smul_of_orthogonal b hi ho, smul_apply, smul_eq_mul, he]
  exact congrArg ((g₁ z₁ (b i) (b i))⁻¹ * ·) (hs (b i) _)

/-- The change in reduced Ricci on two metric germs with a common first jet is exactly the
inverse-metric trace of the change of the Hessian, multiplied by `-1/2`. The two germs can
be based at different points. The entire second derivative is allowed to vary. -/
lemma reducedRicciInChart_sub_of_firstJet {g₁ g₂ : E → Form} {z₁ z₂ : E}
    (hc₁ : ContDiffAt ℝ 2 g₁ z₁) (hc₂ : ContDiffAt ℝ 2 g₂ z₂)
    (hi : (g₁ z₁).IsInvertible) (hs₁ : ∀ᶠ y in 𝓝 z₁, ∀ v w, g₁ y v w = g₁ y w v)
    (hs₂ : ∀ᶠ y in 𝓝 z₂, ∀ v w, g₂ y v w = g₂ y w v)
    (h0 : g₁ z₁ = g₂ z₂) (h1 : fderiv ℝ g₁ z₁ = fderiv ℝ g₂ z₂) :
    reducedRicciInChart g₁ z₁ - reducedRicciInChart g₂ z₂ =
      (-(2 : ℝ)⁻¹) • contractInverseMetric (g₁ z₁)
        (secondFDeriv ℝ g₁ z₁ - secondFDeriv ℝ g₂ z₂) := by
  classical
  set G := g₁ z₁ with hGdef
  set S := secondFDeriv ℝ g₁ z₁ - secondFDeriv ℝ g₂ z₂ with hSdef
  set C := fderiv ℝ (christoffel g₁) z₁ - fderiv ℝ (christoffel g₂) z₂ with hCdef
  have hG : G.toBilinForm.IsSymm := LinearMap.BilinForm.isSymm_def.mpr hs₁.self_of_nhds
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := G.toBilinForm)
    (LinearMap.BilinForm.isSymm_iff.mp hG)
  set k := fun i ↦ (G (b i) (b i))⁻¹ with hkdef
  have hK := apply_fderiv_christoffel_sub_of_firstJet hc₁ hc₂ hi h0 h1 hSdef
  have hswap (u v a c : E) : S u v a c = S v u a c := by
    simp only [S, sub_apply, hc₁.isSymmSndFDerivAt (by simp) u v,
      hc₂.isSymmSndFDerivAt (by simp) u v]
  have hslot (u v a c : E) : S u v a c = S u v c a := by
    simp only [S, sub_apply, secondFDeriv_comm_of_eventually_symm hc₁ hs₁ u v a c,
      secondFDeriv_comm_of_eventually_symm hc₂ hs₂ u v a c]
  have hHflat (v w : E) : g₁ z₁ (fderiv ℝ (waveGaugeVectorInChart g₁) z₁ v) w -
      g₂ z₂ (fderiv ℝ (waveGaugeVectorInChart g₂) z₂ v) w =
        ∑ i, k i * G (C v (b i) (b i)) w := by
    rw [← h0, ← sub_apply, ← map_sub, fderiv_waveGaugeVectorInChart_sub_of_firstJet b hc₁ hc₂
      hi hb h0 h1, map_sum, sum_apply]
    simp [G, k, C]
  ext v w
  have hR := ricciInChart_sub_of_firstJet b hi hb hs₁.self_of_nhds h0 h1 hCdef v w
  have hW : contractInverseMetric G S v w = ∑ i, k i * S (b i) (b i) v w := by
    rw [contractInverseMetric_eq_sum b, sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coord_eq_smul_of_orthogonal b hi hb, map_smul, hi.inverse_apply_self, map_smul,
      smul_apply, smul_apply, smul_eq_mul]
  have hterm (e : E) :
      2 * G (C e v w - C v e w) e - G (C v e e) w - G (C w e e) v = -S e e v w := by
    rw [map_sub, sub_apply, hK, hK, hK, hK, hswap e v, hswap e w, hswap w v,
      hslot w e v e]
    ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ ↦ congrArg (fun t : ℝ ↦ k i * t) (hterm (b i)))
  simp only [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib,
    mul_left_comm (k _) 2, ← Finset.mul_sum] at hsum
  simp only [sub_apply, reducedRicciInChart_apply, smul_apply, smul_eq_mul]
  rw [hW]
  linarith only [hR, hHflat v w, hHflat w v, hsum]

omit [FiniteDimensional ℝ E] in
/-- An affine field realizes its prescribed first jet and has zero second derivative. -/
lemma affineJet_spec (G : F) (P : E →L[ℝ] F) :
    ContDiff ℝ 2 (fun y ↦ G + P y) ∧ (fderiv ℝ (fun y ↦ G + P y) = fun _ ↦ P) ∧
      secondFDeriv ℝ (fun y ↦ G + P y) 0 = 0 := by
  have hd : fderiv ℝ (fun y ↦ G + P y) = fun _ ↦ P :=
    funext fun y ↦ (P.hasFDerivAt.const_add G (x := y)).fderiv
  exact ⟨contDiff_const.add P.contDiff, hd, by simp [secondFDeriv, hd]⟩

/-- The first-order part of the reduced Ricci operator: the reduced Ricci tensor at `0` of the
affine metric `y ↦ G + P y` with prescribed value and derivative. It is defined for every
`G`; the theorems about it assume `G` invertible. -/
@[expose] noncomputable def reducedRicciFirstOrder (G : Form) (P : E →L[ℝ] Form) : Form :=
  reducedRicciInChart (fun y ↦ G + P y) 0

/-- The quasilinear decomposition of the reduced Ricci operator: `-½ g⁻¹ ∂²g` plus the
first-order part. In Lorentzian signature the second-order term is the wave operator on each
component of the metric. -/
lemma reducedRicciInChart_eq_wave_add_firstOrder {g : E → Form} {z : E}
    (hc : ContDiffAt ℝ 2 g z) (hi : (g z).IsInvertible)
    (hs : ∀ᶠ y in 𝓝 z, ∀ v w, g y v w = g y w v) :
    reducedRicciInChart g z =
      (-(2 : ℝ)⁻¹) • contractInverseMetric (g z) (secondFDeriv ℝ g z) +
        reducedRicciFirstOrder (g z) (fderiv ℝ g z) := by
  let P : E →L[ℝ] Form := fderiv ℝ g z
  let a := fun y ↦ g z + P y
  obtain ⟨ha, hD, hDD⟩ := affineJet_spec (g z) P
  have h0 : g z = a 0 := by ext v w; simp [a]
  have hsym : ∀ y v w, a y v w = a y w v := by
    intro y v w
    simp only [a, P, add_apply, hs.self_of_nhds v w, fderiv_comm_of_eventually_symm hs y v w]
  have h := reducedRicciInChart_sub_of_firstJet hc (ha.contDiffAt (x := 0)) hi hs
    (Eventually.of_forall hsym) h0 (by rw [hD])
  rw [hDD, sub_zero] at h
  ext v w
  exact sub_eq_iff_eq_add.mp (congrArg (fun B : Form ↦ B v w) h)

@[simp] lemma contractInverseMetric_zero (G : Form) :
    contractInverseMetric G (0 : E →L[ℝ] E →L[ℝ] F) = 0 := by
  simp [contractInverseMetric_eq_sum (Module.finBasis ℝ E)]

@[simp] lemma reducedRicciFirstOrder_zero (G : Form) : reducedRicciFirstOrder G 0 = 0 := by
  have hΓ : christoffel (fun _ : E ↦ G) = 0 := christoffel_const _
  have hH : waveGaugeVectorInChart (fun _ : E ↦ G) = 0 := by
    funext y
    simp [waveGaugeVectorInChart, hΓ]
  have hR (v w : E) : riemannInChartLM (fun _ ↦ G) 0 v w = 0 := by
    ext u
    simp [riemannInChartLM, hΓ, Pi.zero_def]
  have he : (fun y : E ↦ G + (0 : E →L[ℝ] Form) y) = fun _ ↦ G := by
    ext y u v
    simp
  unfold reducedRicciFirstOrder
  rw [he]
  ext v w
  simp [reducedRicciInChart_apply, hH, ricciInChart_apply, hR, Pi.zero_def]

/-- At a stationary metric jet the first-order term vanishes. -/
lemma reducedRicciInChart_eq_wave_of_fderiv_eq_zero {g : E → Form} {z : E}
    (hc : ContDiffAt ℝ 2 g z) (hi : (g z).IsInvertible)
    (hs : ∀ᶠ y in 𝓝 z, ∀ v w, g y v w = g y w v) (hd : fderiv ℝ g z = 0) :
    reducedRicciInChart g z = (-(2 : ℝ)⁻¹) • contractInverseMetric (g z) (secondFDeriv ℝ g z) := by
  rw [reducedRicciInChart_eq_wave_add_firstOrder hc hi hs, hd, reducedRicciFirstOrder_zero]
  ext v w
  simp

section Manifold

open Bundle FiberBundle CovariantDerivative
open scoped Manifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [I.Boundaryless]
  [IsManifold I 2 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]

/-- Ricci in harmonic coordinates: where the contracted Christoffel vector vanishes near the
point, the intrinsic Ricci tensor on coordinate vectors is the reduced Ricci tensor of the metric
in the chart. The context is a `C¹` metric on a `C²` manifold, where the regularity instance
`ContMDiffCovariantDerivative cov 1`, under which `CovariantDerivative.ricci` is stated, is a
genuine binder: `hcov` implies it only for a `C²` metric on a `C³` manifold
(`IsPseudoLeviCivitaConnection.contMDiffCovariantDerivative` at `n = 1`). For such a metric
`ricci_symmL_eq_wave_add_firstOrder` composes this with the quasilinear decomposition. -/
lemma ricci_symmL_eq_reducedRicciInChart
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection)
    {x₀ x : M} (hx : x ∈ (chartAt H x₀).source)
    (hh : ∀ᶠ y in 𝓝 (extChartAt I x₀ x), waveGaugeVectorInChart (metricInChart I x₀) y = 0)
    (v w : E) :
    cov.ricci x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w) =
      reducedRicciInChart (metricInChart I x₀) (extChartAt I x₀ x) v w := by
  rw [ricci_symmL_eq_ricciInChart hcov hx, reducedRicciInChart_eq_ricci_of_harmonic hh]

omit [T2Space M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I] in
/-- The quasilinear decomposition of the reduced Ricci tensor of the metric in a chart: for a
`C²` metric on a `C³` manifold, `reducedRicciInChart_eq_wave_add_firstOrder` applies at every
point of the chart target, through `contDiffOn_metricInChart`, `isInvertible_metricInChart` and
`metricInChart_comm`. The first derivative is written `(fderiv … :)` so that it elaborates before
its expected type, against which instance synthesis for `E →L[ℝ] E →L[ℝ] ℝ` times out. -/
lemma reducedRicciInChart_metricInChart_eq_wave_add_firstOrder [IsManifold I 3 M]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    {x₀ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    reducedRicciInChart (metricInChart I x₀) z =
      (-(2 : ℝ)⁻¹) • contractInverseMetric (metricInChart I x₀ z)
        (secondFDeriv ℝ (metricInChart I x₀) z) +
        reducedRicciFirstOrder (metricInChart I x₀ z) (fderiv ℝ (metricInChart I x₀) z :) := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have hn := (isOpen_extChartAt_target (I := I) x₀).mem_nhds hz
  have hc := (contDiffOn_metricInChart (I := I) (n := 2) x₀).contDiffAt hn
  have hs : ∀ᶠ y in 𝓝 z, ∀ v w, metricInChart I x₀ y v w = metricInChart I x₀ y w v := by
    filter_upwards [hn] with y hy v w using metricInChart_comm hy v w
  exact reducedRicciInChart_eq_wave_add_firstOrder hc (isInvertible_metricInChart hz) hs

/-- The quasilinear decomposition of Ricci in harmonic coordinates: for a `C²` metric on a `C³`
manifold, where the contracted Christoffel vector vanishes near the point, the intrinsic Ricci
tensor on coordinate vectors is `−½ g⁻¹∂²g + Q(g, ∂g)` of the chart metric `g`, with
`Q = reducedRicciFirstOrder`: `ricci_symmL_eq_reducedRicciInChart` composed with
`reducedRicciInChart_metricInChart_eq_wave_add_firstOrder`. At this regularity the instance on
`cov` is implied by `hcov` (`IsPseudoLeviCivitaConnection.contMDiffCovariantDerivative`); it is a
binder because `CovariantDerivative.ricci` is stated under it. -/
lemma ricci_symmL_eq_wave_add_firstOrder [IsManifold I 3 M]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection)
    {x₀ x : M} (hx : x ∈ (chartAt H x₀).source)
    (hh : ∀ᶠ y in 𝓝 (extChartAt I x₀ x), waveGaugeVectorInChart (metricInChart I x₀) y = 0)
    (v w : E) :
    cov.ricci x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w) =
      ((-(2 : ℝ)⁻¹) • contractInverseMetric (metricInChart I x₀ (extChartAt I x₀ x))
          (secondFDeriv ℝ (metricInChart I x₀) (extChartAt I x₀ x)) +
        reducedRicciFirstOrder (metricInChart I x₀ (extChartAt I x₀ x))
          (fderiv ℝ (metricInChart I x₀) (extChartAt I x₀ x) :)) v w := by
  rw [ricci_symmL_eq_reducedRicciInChart hcov hx hh,
    reducedRicciInChart_metricInChart_eq_wave_add_firstOrder
      ((extChartAt I x₀).map_source (by simpa using hx))]

end Manifold

end PseudoRiemannian
