/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Scalar
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDivergence

/-!
# Curvature and divergence in a chart

For a field of bilinear forms `g : E → (E →L E →L ℝ)` on a finite-dimensional vector space, the
Christoffel symbols `Γ = christoffel g` give in coordinates the Riemann tensor
`R(u, v)w = ∂_u Γ(v, w) - ∂_v Γ(u, w) + Γ(u, Γ(v, w)) - Γ(v, Γ(u, w))` (`riemannInChartLM`), the
Ricci tensor `Ric(v, w) = tr (u ↦ R(u, v)w)` (`ricciInChart`), the scalar curvature
`tr (g⁻¹ Ric)` (`scalarCurvatureInChart`), and, for a second field `H`, the covariant derivative
`(∇_a H)(v, w) = ∂_a H(v, w) - H(Γ(a, v), w) - H(v, Γ(a, w))` (`covDerivInChart`) and the divergence
`(div H)(v) = tr (a ↦ g⁻¹ (∇_a H)(v, ·))` (`divergenceInChart`). Each depends only on the germs of
the fields.

## i. Overview

On a pseudo-Riemannian manifold these are the readouts of the intrinsic objects in the chart at
`x₀`, with `g = metricInChart I x₀` and `H = formInChart x₀ h` the field read in the tangent frame:
the scalar curvature of every Levi-Civita connection is `scalarCurvatureInChart`
(`scalarCurvature_eq_scalarCurvatureInChart`), and likewise the divergence, the metric trace, the
metric square and the dual square of a covector. This rests on the curvature tensor in
coordinates (O'Neill, Lemma 3.38,
`IsPseudoLeviCivitaConnection.continuousLinearMapAt_curvatureTensor`) and the Christoffel symbols
(`IsPseudoLeviCivitaConnection.connectionCoeff_eq_christoffel`).

The coordinate expressions are continuous in families of metrics. For a family `G(q, z)` of forms
that is `C²` jointly in the parameter and the point, with `G(q₀, z₀)` invertible,
`(q, z) ↦ scalarCurvatureInChart (G(q, ·)) z` is continuous at `(q₀, z₀)`, for a parameter `q` in
any normed space (`continuousAt_scalarCurvatureInChart_family`), and so is the divergence of a `C¹`
family (`contDiffAt_divergenceInChart_family`). Partial derivatives of jointly smooth families are
jointly smooth (`contDiffAt_fderiv_snd`, from Mathlib's `ContDiffAt.fderiv`), and so are the
Christoffel symbols (`contDiffAt_christoffel_family`).

* `PseudoRiemannian.riemannInChartLM`, `ricciInChart`, `scalarCurvatureInChart`,
  `covDerivInChart`, `divergenceInChart`: the coordinate expressions.

**Conventions**

The curvature tensor is `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`
(`CovariantDerivative.curvature`), the negative of O'Neill's `R_{XY}` (O'Neill, Lemma 3.35 and
Remark 3.55); in coordinates it is the `riemannInChartLM` above. The Ricci tensor
`Ric(v, w) = tr (u ↦ R(u, v)w)` and the scalar curvature are O'Neill's (Definitions 3.51 and 3.53),
which Remark 3.55 makes independent of the sign of `R`.

## ii. Key results

* `PseudoRiemannian.scalarCurvatureInChart_congr`, `divergenceInChart_congr`: locality.
* `PseudoRiemannian.contDiffAt_fderiv_snd`, `contDiffAt_christoffel_family`,
  `continuousAt_scalarCurvatureInChart_family`, `contDiffAt_divergenceInChart_family`,
  `contDiffAt_sum_smul_family`, `contDiffAt_sub_trace_smul_family`: regularity in families.
* `PseudoRiemannian.formInChart_apply`, `contDiffOn_formInChart`, `formInChart_add`,
  `formInChart_sub`, `formInChart_smul`, `formInChart_sum`, `formInChart_sum_smul`,
  `formInChart_add_sum_smul`: readout, regularity and linearity.
* `PseudoRiemannian.trace_inverse_comp_eq_trace_inChart`, `apply_inverse_apply_eq_trace_inChart`:
  `tr (B⁻¹ ∘ k)` and `α (B⁻¹ α)` in coordinates, for any field of forms `B`, invertible or not.
* `PseudoRiemannian.continuousLinearMapAt_sharpL`, `metricTrace_eq_trace_inChart`,
  `metricInner_eq_trace_inChart`, `metricNormSq_eq_trace_inChart`, `inner_sharpL_self_eq_inChart`:
  raised indices, traces, scalar products and squares in coordinates.
* `PseudoRiemannian.homBundle_symmL_eq_covDerivInChart`,
  `divergenceBilin_symmL_eq_divergenceInChart`: the covariant derivative and divergence of a
  field of bilinear forms in coordinates (O'Neill, Exercise 3.2, for `(0, 2)` fields).
* `PseudoRiemannian.ricci_symmL_eq_ricciInChart`, `scalarCurvature_eq_scalarCurvatureInChart`:
  Ricci and scalar curvature in coordinates (O'Neill, Lemma 3.38 and Definitions 3.51 and 3.53).

## iii. Table of contents

- A. Curvature and divergence in a chart
- B. Locality

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 3.
-/

/-!
## A. Curvature and divergence in a chart
-/

public section

open ContinuousLinearMap
open scoped ContDiff Topology Manifold

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] public section

/-- The Riemann tensor of a field of forms in coordinates, `u ↦ R(u, v) w`. -/
noncomputable def riemannInChartLM (g : E → E →L[ℝ] E →L[ℝ] ℝ) (z v w : E) : E →ₗ[ℝ] E where
  toFun u := fderiv ℝ (christoffel g) z u v w - fderiv ℝ (christoffel g) z v u w +
    christoffel g z u (christoffel g z v w) - christoffel g z v (christoffel g z u w)
  map_add' a b := by simp only [map_add, add_apply]; abel
  map_smul' c a := by simp only [map_smul, smul_apply, RingHom.id_apply]; module

end

variable [FiniteDimensional ℝ E]

@[expose] public section

/-- The Ricci tensor of a field of forms in coordinates. -/
noncomputable def ricciInChart (g : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ LinearMap.trace ℝ E (riemannInChartLM g z v w)
          map_add' := fun a b ↦ by
            rw [← map_add]; congr 1; ext u; simp [riemannInChartLM]; abel
          map_smul' := fun c a ↦ by
            rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← map_smul]; congr 1; ext u
            simp [riemannInChartLM]; module }
      map_add' := fun a b ↦ by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply]
        rw [← map_add]; congr 1; ext u; simp [riemannInChartLM]; abel
      map_smul' := fun c a ↦ by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [← smul_eq_mul, ← map_smul]; congr 1; ext u; simp [riemannInChartLM]; module }

end

/-- `Ric(v, w) = tr (u ↦ R(u, v)w)`. -/
lemma ricciInChart_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (z v w : E) :
    ricciInChart g z v w = LinearMap.trace ℝ E (riemannInChartLM g z v w) := rfl

@[expose] public section

/-- The scalar curvature of a field of forms in coordinates, `tr (g⁻¹ Ric)`. -/
noncomputable def scalarCurvatureInChart (g : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E) : ℝ :=
  LinearMap.trace ℝ E (((g z).inverse).comp (ricciInChart g z)).toLinearMap

end

@[expose] public section

/-- The covariant derivative `a ↦ (∇_a H)(v, ·)` of a field of forms `H` for the Christoffel
symbols of `G`, in coordinates: `(∇_a H)(v, w) = ∂_a H(v, w) - H(Γ(a, v), w) - H(v, Γ(a, w))`. -/
noncomputable def covDerivInChart (G H : E → E →L[ℝ] E →L[ℝ] ℝ) (z v : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦
        fderiv ℝ H z a v - H z (christoffel G z a v) - (H z v).comp (christoffel G z a)
      map_add' := fun a b ↦ by ext w; simp; ring
      map_smul' := fun c a ↦ by ext w; simp; ring }

end

/-- `(∇_a H)(v, w) = ∂_a H(v, w) - H(Γ(a, v), w) - H(v, Γ(a, w))`. -/
lemma covDerivInChart_apply (G H : E → E →L[ℝ] E →L[ℝ] ℝ) (z v a w : E) :
    covDerivInChart G H z v a w =
      fderiv ℝ H z a v w - H z (christoffel G z a v) w - H z v (christoffel G z a w) := by
  simp [covDerivInChart]

@[expose] public section

/-- The divergence `(div H)(v) = tr_G (a ↦ (∇_a H)(v, ·))` of a field of forms in coordinates. -/
noncomputable def divergenceInChart (G H : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.trace ℝ E (((G z).inverse).comp (covDerivInChart G H z v))
      map_add' := fun v v' ↦ by
        rw [← map_add, ← ContinuousLinearMap.toLinearMap_add, ← comp_add]
        congr 3; ext a w; simp [covDerivInChart_apply]; ring
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← map_smul,
          ← ContinuousLinearMap.toLinearMap_smul, ← comp_smul]
        congr 3; ext a w; simp [covDerivInChart_apply]; ring }

end

/-- `(div H)(v) = tr (G⁻¹ ∘ (∇ H)(v))`. -/
lemma divergenceInChart_apply (G H : E → E →L[ℝ] E →L[ℝ] ℝ) (z v : E) :
    divergenceInChart G H z v =
      LinearMap.trace ℝ E (((G z).inverse).comp (covDerivInChart G H z v)).toLinearMap := rfl

/-!
## B. Locality
-/

omit [FiniteDimensional ℝ E] in
/-- The Riemann tensor in coordinates depends only on the germ of the form. -/
lemma riemannInChartLM_congr {g₁ g₂ : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E} (h : g₁ =ᶠ[𝓝 z] g₂)
    (v w : E) : riemannInChartLM g₁ z v w = riemannInChartLM g₂ z v w := by
  have hΓ : christoffel g₁ =ᶠ[𝓝 z] christoffel g₂ :=
    h.eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.christoffel_eq hy
  ext u
  simp [riemannInChartLM, hΓ.fderiv_eq, hΓ.eq_of_nhds]

/-- The scalar curvature in coordinates is local: it depends only on the germ of the form. -/
lemma scalarCurvatureInChart_congr {g₁ g₂ : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (h : g₁ =ᶠ[𝓝 z] g₂) : scalarCurvatureInChart g₁ z = scalarCurvatureInChart g₂ z := by
  have hR : ricciInChart g₁ z = ricciInChart g₂ z := by
    ext v w
    rw [ricciInChart_apply, ricciInChart_apply, riemannInChartLM_congr h]
  rw [scalarCurvatureInChart, scalarCurvatureInChart, hR, h.eq_of_nhds]

/-- The divergence in coordinates is local: it depends only on the germs of the forms. -/
lemma divergenceInChart_congr {G₁ G₂ H₁ H₂ : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hG : G₁ =ᶠ[𝓝 z] G₂) (hH : H₁ =ᶠ[𝓝 z] H₂) :
    divergenceInChart G₁ H₁ z = divergenceInChart G₂ H₂ z := by
  have hC (v : E) : covDerivInChart G₁ H₁ z v = covDerivInChart G₂ H₂ z v := by
    ext a w
    rw [covDerivInChart_apply, covDerivInChart_apply, hG.christoffel_eq, hH.fderiv_eq,
      hH.eq_of_nhds]
  ext v
  rw [divergenceInChart_apply, divergenceInChart_apply, hC, hG.eq_of_nhds]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [FiniteDimensional ℝ E] in
/-- Partial derivatives of families: for `G` of class `C^(m+1)` at `p₀`, the partial derivative
`p ↦ ∂_z G(p.1, ·)` at `p.2` is `C^m` at `p₀`. -/
lemma contDiffAt_fderiv_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : P × E → F} {p₀ : P × E} {m : ℕ∞ω} (hG : ContDiffAt ℝ (m + 1) G p₀) :
    ContDiffAt ℝ m (fun p : P × E ↦ fderiv ℝ (fun z ↦ G (p.1, z)) p.2) p₀ := by
  have hπ : ContDiff ℝ ω (fun x : (P × E) × E ↦ (x.1.1, x.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  exact ContDiffAt.fderiv (f := fun p z ↦ G (p.1, z)) (g := Prod.snd)
    (hG.comp (p₀, p₀.2) (hπ.contDiffAt.of_le le_top)) contDiffAt_snd le_rfl

omit [FiniteDimensional ℝ E] in
/-- The Christoffel symbols of a family: for `G` of class `C^(m+1)` at `p₀`, invertible there,
`p ↦ Γ(G(p.1, ·))` at `p.2` is `C^m` at `p₀`. The isomorphism to the dual gives
completeness. Compositions and flips preserve regularity in operator norm. -/
lemma contDiffAt_christoffel_family {G : P × E → E →L[ℝ] E →L[ℝ] ℝ} {p₀ : P × E} {m : ℕ∞ω}
    (hG : ContDiffAt ℝ (m + 1) G p₀) (hinv : (G p₀).IsInvertible) :
    ContDiffAt ℝ m (fun p : P × E ↦ christoffel (fun z ↦ G (p.1, z)) p.2) p₀ := by
  have : CompleteSpace E :=
    (completeSpace_congr (e := hinv.choose.toLinearEquiv.toEquiv)
      hinv.choose.isUniformEmbedding).mpr inferInstance
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := toNormedSpace
  have hD := contDiffAt_fderiv_snd hG
  have hI : ContDiffAt ℝ m (fun p ↦ (G p).inverse) p₀ :=
    hinv.contDiffAt_map_inverse.comp p₀ (hG.of_le le_self_add)
  have hS : ContDiffAt ℝ m
      (fun p ↦ compL ℝ E (E →L[ℝ] ℝ) E (G p).inverse) p₀ :=
    ContDiffAt.comp p₀ (g := compL ℝ E (E →L[ℝ] ℝ) E)
      (ContinuousLinearMap.contDiff _).contDiffAt hI
  have hF := (flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    |>.contDiffAt.comp p₀ hD
  have hC := (contDiffAt_const (c :=
    (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap)).clm_comp hF
  exact (((hS.clm_comp hD).add (hS.clm_comp hF)).sub (hS.clm_comp hC)).const_smul _

/-- The Christoffel symbols of a strong form of class `C^(n+1)` are `C^n`.
Apply the family theorem with a constant parameter. -/
lemma _root_.ContDiffAt.christoffel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {z : V} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ (n + 1) g z) (hz : (g z).IsInvertible) :
    ContDiffAt ℝ n (christoffel g) z :=
  (contDiffAt_christoffel_family (P := ℝ) (G := fun p : ℝ × V ↦ g p.2) (p₀ := (0, z))
    (hg.comp ((0 : ℝ), z) contDiffAt_snd) hz).comp z
    ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)

/-- The scalar curvature of a family is continuous: for `G` jointly `C²` at `p₀` and invertible
there, `p ↦ scalarCurvatureInChart (G(p.1, ·)) p.2` is continuous at `p₀`. The derivative of the
symbols is read through the partial derivatives of their entries. -/
lemma continuousAt_scalarCurvatureInChart_family {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    {p₀ : P × E} (hG : ContDiffAt ℝ 2 G p₀) (hinv : (G p₀).IsInvertible) :
    ContinuousAt (fun p : P × E ↦ scalarCurvatureInChart (fun z ↦ G (p.1, z)) p.2) p₀ := by
  set traceCLM' : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)
  have hG' : ContDiffAt ℝ (1 + 1) G p₀ := by norm_num; exact hG
  have hΓ := contDiffAt_christoffel_family hG' hinv
  have hι (q : P) : ContDiff ℝ ω (fun z : E ↦ (q, z)) := contDiff_const.prodMk contDiff_id
  -- the derivative of the symbols, read through partial derivatives of their entries
  have hΓuv (u v : E) : ContDiffAt ℝ (0 + 1)
      (fun p : P × E ↦ christoffel (fun z ↦ G (p.1, z)) p.2 u v) p₀ := by
    rw [zero_add]
    exact (hΓ.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hDΓuv (u v : E) := contDiffAt_fderiv_snd (m := 0)
    (G := fun p : P × E ↦ christoffel (fun z ↦ G (p.1, z)) p.2 u v) (hΓuv u v)
  have hdiff : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ (christoffel (fun z ↦ G (p.1, z))) p.2 := by
    filter_upwards [hΓ.eventually (by simp)] with p hp
    have hc := ContDiffAt.comp (g := fun p : P × E ↦ christoffel (fun z ↦ G (p.1, z)) p.2)
      (f := fun z : E ↦ (p.1, z)) p.2 hp ((hι p.1).contDiffAt.of_le le_top)
    exact hc.differentiableAt one_ne_zero
  have hΓ0 := hΓ.of_le zero_le_one
  have hI : ContDiffAt ℝ 0 (fun p ↦ (G p).inverse) p₀ :=
    hinv.contDiffAt_map_inverse.comp p₀ (hG.of_le (by norm_num))
  have hR (v w : E) : ContDiffAt ℝ 0 (fun p : P × E ↦
      LinearMap.toContinuousLinearMap (riemannInChartLM (fun z ↦ G (p.1, z)) p.2 v w)) p₀ := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro u
    rw [contDiffWithinAt_univ]
    have e2 (a b c : E) : ContDiffAt ℝ 0 (fun p : P × E ↦
        christoffel (fun z ↦ G (p.1, z)) p.2 a (christoffel (fun z ↦ G (p.1, z)) p.2 b c)) p₀ :=
      (hΓ0.clm_apply contDiffAt_const).clm_apply
        ((hΓ0.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
    refine (((((hDΓuv v w).clm_apply (contDiffAt_const (c := u))).sub
      ((hDΓuv u w).clm_apply (contDiffAt_const (c := v)))).add (e2 u v w)).sub
      (e2 v u w)).congr_of_eventuallyEq ?_
    filter_upwards [hdiff] with p hp
    simp only [LinearMap.coe_toContinuousLinearMap', riemannInChartLM, LinearMap.coe_mk,
      AddHom.coe_mk, fderiv_christoffel_apply hp]
  have hRic : ContDiffAt ℝ 0 (fun p : P × E ↦ ricciInChart (fun z ↦ G (p.1, z)) p.2) p₀ := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro v
    rw [contDiffWithinAt_clm_apply]
    intro w
    rw [contDiffWithinAt_univ]
    exact traceCLM'.contDiff.contDiffAt.comp p₀ (hR v w)
  have hS : ContDiffAt ℝ 0 (fun p : P × E ↦
      traceCLM' (((G p).inverse).comp (ricciInChart (fun z ↦ G (p.1, z)) p.2))) p₀ :=
    traceCLM'.contDiff.contDiffAt.comp p₀ (hI.clm_comp hRic)
  exact hS.continuousAt

/-- The divergence of a family is continuous: for `G` and `H` jointly `C¹` at `p₀`, `G`
invertible there, `p ↦ divergenceInChart (G(p.1, ·)) (H(p.1, ·)) p.2` is continuous at `p₀`. -/
lemma contDiffAt_divergenceInChart_family {G H : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    {p₀ : P × E} (hG : ContDiffAt ℝ 1 G p₀) (hH : ContDiffAt ℝ 1 H p₀)
    (hinv : (G p₀).IsInvertible) :
    ContDiffAt ℝ 0 (fun p : P × E ↦
      divergenceInChart (fun z ↦ G (p.1, z)) (fun z ↦ H (p.1, z)) p.2) p₀ := by
  set traceCLM' : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)
  have hG' : ContDiffAt ℝ (0 + 1) G p₀ := by rw [zero_add]; exact hG
  have hH' : ContDiffAt ℝ (0 + 1) H p₀ := by rw [zero_add]; exact hH
  have hΓ := contDiffAt_christoffel_family hG' hinv
  have hDH := contDiffAt_fderiv_snd hH'
  have hH0 := hH.of_le zero_le_one
  have hI : ContDiffAt ℝ 0 (fun p ↦ (G p).inverse) p₀ :=
    hinv.contDiffAt_map_inverse.comp p₀ (hG.of_le zero_le_one)
  have hC (v : E) : ContDiffAt ℝ 0 (fun p : P × E ↦
      covDerivInChart (fun z ↦ G (p.1, z)) (fun z ↦ H (p.1, z)) p.2 v) p₀ := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro a
    rw [contDiffWithinAt_clm_apply]
    intro w
    rw [contDiffWithinAt_univ]
    simp only [covDerivInChart_apply]
    exact ((((hDH.clm_apply contDiffAt_const).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).sub ((hH0.clm_apply ((hΓ.clm_apply contDiffAt_const).clm_apply
        contDiffAt_const)).clm_apply contDiffAt_const)).sub
      ((hH0.clm_apply contDiffAt_const).clm_apply
        ((hΓ.clm_apply contDiffAt_const).clm_apply contDiffAt_const))
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_univ]
  exact traceCLM'.contDiff.contDiffAt.comp p₀ (hI.clm_comp (hC v))

omit [FiniteDimensional ℝ E] in
/-- Linear families are jointly smooth: `(y, z) ↦ Σ cᵢ(y) Gᵢ(z)` is `C^n` at every point over
the open set where the `Gᵢ` are, for `C^n` coefficients `cᵢ`. -/
lemma contDiffAt_sum_smul_family {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ι → E → F} {c : ι → P → ℝ}
    {U : Set E} (hU : IsOpen U) {n : ℕ∞ω} (hG : ∀ i, ContDiffOn ℝ n (G i) U)
    (hc : ∀ i, ContDiff ℝ n (c i)) {y : P × E} (hy : y.2 ∈ U) :
    ContDiffAt ℝ n (fun y : P × E ↦ ∑ i, c i y.1 • G i y.2) y :=
  ContDiffAt.sum fun i _ ↦ ((hc i).contDiffAt.comp y contDiffAt_fst).smul
    (((hG i).contDiffAt (hU.mem_nhds hy)).comp y contDiffAt_snd)

/-- Trace-free parts of families are smooth: for `G`, `A` of class `C^n` at `y₀` with `G y₀`
invertible, `y ↦ A y - (tr (G y⁻¹ A y) / c) G y` is `C^n` at `y₀`. -/
lemma contDiffAt_sub_trace_smul_family {G A : P → E →L[ℝ] E →L[ℝ] ℝ} {y₀ : P} {n : ℕ∞ω}
    (hG : ContDiffAt ℝ n G y₀) (hA : ContDiffAt ℝ n A y₀) (hinv : (G y₀).IsInvertible) (c : ℝ) :
    ContDiffAt ℝ n (fun y ↦ A y -
      (LinearMap.trace ℝ E (((G y).inverse).comp (A y)).toLinearMap / c) • G y) y₀ := by
  set traceCLM' : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)
  have hI : ContDiffAt ℝ n (fun y ↦ (G y).inverse) y₀ :=
    hinv.contDiffAt_map_inverse.comp y₀ hG
  have htr : ContDiffAt ℝ n (fun y ↦ traceCLM' (((G y).inverse).comp (A y))) y₀ :=
    traceCLM'.contDiff.contDiffAt.comp y₀ (hI.clm_comp hA)
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_clm_apply]
  intro w
  rw [contDiffWithinAt_univ]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  exact ((hA.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
    ((htr.div_const c).mul ((hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const))

end PseudoRiemannian

namespace PseudoRiemannian

open Bundle FiberBundle Set Filter CovariantDerivative PseudoInnerProductSpace

section Readout

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {x₀ : M}

/-- The readout pairs coordinate vectors. -/
lemma formInChart_apply {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hx : x ∈ (chartAt H x₀).source) (v w : E) :
    formInChart x₀ h (extChartAt I x₀ x) v w =
      h x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w) := by
  have hx' : (extChartAt I x₀).symm (extChartAt I x₀ x) = x :=
    (extChartAt I x₀).left_inv (by rwa [extChartAt_source])
  have hxT : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  rw [formInChart, hx', inCoordinates_apply_eq₂ hxT hxT (by simp)]
  simp [Trivialization.symmL_apply _ hxT]

/-- The readout is additive in the field. -/
lemma formInChart_add (h₁ h₂ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (z : E) : formInChart x₀ (fun x ↦ h₁ x + h₂ x) z =
      formInChart x₀ h₁ z + formInChart x₀ h₂ z := by
  simp only [formInChart, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.add_comp]

/-- The readout is additive in the field: differences. -/
lemma formInChart_sub (h₁ h₂ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (z : E) : formInChart x₀ (fun x ↦ h₁ x - h₂ x) z =
      formInChart x₀ h₁ z - formInChart x₀ h₂ z := by
  simp only [formInChart, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.sub_comp]

/-- The readout of `f • h` is `f(φ⁻¹ z) • h_c(z)`. -/
lemma formInChart_smul (f : M → ℝ)
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (z : E) :
    formInChart x₀ (fun x ↦ f x • h x) z = f ((extChartAt I x₀).symm z) • formInChart x₀ h z := by
  simp only [formInChart, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp]

/-- The readout is additive over finite sums. -/
lemma formInChart_sum {ι : Type*} (s : Finset ι)
    (h : ι → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (z : E) :
    formInChart x₀ (fun x ↦ ∑ i ∈ s, h i x) z = ∑ i ∈ s, formInChart x₀ (h i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, formInChart, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [formInChart_add, ih]

/-- The readout of a linear combination of fields. -/
lemma formInChart_sum_smul {ι : Type*} [Fintype ι]
    (h : ι → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (q : ι → ℝ) (z : E) :
    formInChart x₀ (fun x ↦ ∑ i, q i • h i x) z = ∑ i, q i • formInChart x₀ (h i) z := by
  rw [formInChart_sum]
  exact Finset.sum_congr rfl fun i _ ↦ formInChart_smul (fun _ ↦ q i) (h i) z

/-- The readout of a metric plus a linear combination of fields. -/
lemma formInChart_add_sum_smul {ι : Type*} [Fintype ι]
    (g₀ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (h : ι → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (q : ι → ℝ) (z : E) :
    formInChart x₀ (fun x ↦ g₀ x + ∑ i, q i • h i x) z =
      formInChart x₀ g₀ z + ∑ i, q i • formInChart x₀ (h i) z := by
  rw [formInChart_add, formInChart_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ formInChart_smul (fun _ ↦ q i) (h i) z

local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- Regularity in coordinates: a field of bilinear forms that is `C^n` on the chart source has
`C^n` components on the chart target. -/
lemma contDiffOn_formInChart {n : ℕ∞ω} [IsManifold I (n + 1) M]
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (TB% h) (chartAt H x₀).source) :
    ContDiffOn ℝ n (formInChart x₀ h) (extChartAt I x₀).target := by
  have : IsManifold I n M := .of_le (n := n + 1) le_self_add
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact contDiffOn_formInChart_of_contMDiffVectorBundle hh

/-- A field of forms in a chart is its value conjugated by the frame: on the chart source,
`B_c = (· ∘ Φ⁻¹) ∘ B ∘ Φ⁻¹` for the frame isomorphism `Φ : T_x M ≃ E` of the chart at `x₀`. -/
lemma formInChart_extChartAt_eq_comp
    (B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    formInChart x₀ B (extChartAt I x₀ x) =
      ((((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x
          (by simpa using hx)).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ) :
          (TangentSpace I x →L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] ℝ)) : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] _) ∘L
        B x ∘L (((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x
          (by simpa using hx)).symm : E →L[ℝ] TangentSpace I x) := by
  ext v w
  rw [formInChart_apply hx]
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.refl_apply, Trivialization.symm_continuousLinearEquivAt_eq]

/-- The trace of a form against the inverse of another, in coordinates:
`tr (B⁻¹ ∘ k) = tr (B_c⁻¹ ∘ k_c)` for any two fields of forms, `B` invertible or not (both inverses
are then the junk `0`). With `B` the metric it is `metricTrace_eq_trace_inChart`. -/
lemma trace_inverse_comp_eq_trace_inChart
    (B k : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    LinearMap.trace ℝ (TangentSpace I x) (((B x).inverse).comp (k x)).toLinearMap =
      LinearMap.trace ℝ E (((formInChart x₀ B (extChartAt I x₀ x)).inverse).comp
        (formInChart x₀ k (extChartAt I x₀ x))).toLinearMap := by
  rw [formInChart_extChartAt_eq_comp B hx, formInChart_extChartAt_eq_comp k hx,
    inverse_equiv_comp, inverse_comp_equiv]
  set Φ := (trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x
    (by simpa using hx)
  rw [← LinearMap.trace_conj' _ Φ.toLinearEquiv]
  congr 1
  ext v
  simp only [toLinearMap_comp, LinearEquiv.conj_apply_apply,
    ContinuousLinearEquiv.coe_symm_toLinearEquiv, LinearMap.coe_comp, coe_coe, Function.comp_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.arrowCongr_symm, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq]
  congr 1
  ext w
  simp

/-- The inverse form on a covector, in coordinates: `α (B⁻¹ α) = tr (B_c⁻¹ ∘ (α ⊗ α)_c)`, for
any field of forms `B` and covector field `α`. -/
lemma apply_inverse_apply_eq_trace_inChart [FiniteDimensional ℝ E]
    (B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) {x : M} (hx : x ∈ (chartAt H x₀).source) :
    α x ((B x).inverse (α x)) =
      LinearMap.trace ℝ E (((formInChart x₀ B (extChartAt I x₀ x)).inverse).comp
        (formInChart x₀ (fun y ↦ (α y).smulRight (α y)) (extChartAt I x₀ x))).toLinearMap :=
  (trace_inverse_comp_smulRight (B x) (α x)).symm.trans
    (trace_inverse_comp_eq_trace_inChart B (fun y ↦ (α y).smulRight (α y)) hx)

end Readout

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {x₀ : M}
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The readout of `g + s h` is `G + s h_c`, `G = metricInChart`. -/
lemma formInChart_flatEquiv_add_smul
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (s : ℝ) (z : E) :
    formInChart x₀ (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) z =
      metricInChart I x₀ z + s • formInChart x₀ h z := by
  rw [formInChart_add, formInChart_smul (fun _ ↦ s), metricInChart_eq_formInChart]
  congr 2

/-- The raised index in coordinates: the readout of `♯ω` is `G⁻¹ (ω ∘ ∂)`. -/
lemma continuousLinearMapAt_sharpL {x : M} (hx : x ∈ (chartAt H x₀).source)
    (om : TangentSpace I x →L[ℝ] ℝ) :
    (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x
        (sharpL (TangentSpace I x) om) =
      (metricInChart I x₀ (extChartAt I x₀ x)).inverse
        (om.comp ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x)) := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hxT : x ∈ e.baseSet := by simpa [e] using hx
  have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hx)
  have hG : metricInChart I x₀ (extChartAt I x₀ x) (e.continuousLinearMapAt ℝ x (sharpL _ om)) =
      om.comp (e.symmL ℝ x) := by
    ext c
    rw [metricInChart_apply hx, e.symmL_continuousLinearMapAt hxT, pseudoInner_sharpL_left]
    rfl
  rw [← hG, (isInvertible_metricInChart (I := I) hz).inverse_apply_self]

/-- The frame readout at a point of the chart source conjugates the raised field `♯ ∘ h` to
`G⁻¹ ∘ h_c`, with `G` and `h_c` the metric and the field in the chart. -/
lemma continuousLinearMapAt_sharpL_comp
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hx : x ∈ (chartAt H x₀).source) (b : E) :
    (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x
        (sharpL (TangentSpace I x) (h x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x b))) =
      (metricInChart I x₀ (extChartAt I x₀ x)).inverse
        (formInChart x₀ h (extChartAt I x₀ x) b) := by
  rw [continuousLinearMapAt_sharpL hx]
  congr 1
  ext c
  exact (formInChart_apply hx b c).symm

/-- The metric trace in coordinates: `tr_g h = tr (G⁻¹ h_c)`
(`trace_inverse_comp_eq_trace_inChart` with `B` the metric). -/
lemma metricTrace_eq_trace_inChart
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    metricTrace (h x) = LinearMap.trace ℝ E (((metricInChart I x₀ (extChartAt I x₀ x)).inverse).comp
      (formInChart x₀ h (extChartAt I x₀ x))).toLinearMap := by
  rw [metricTrace_eq_trace_sharpL, ← inverse_flatEquiv, coe_flatEquiv, metricInChart_eq_formInChart]
  exact trace_inverse_comp_eq_trace_inChart (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E :=
    TangentSpace I y)) h hx

/-- The induced scalar product in coordinates: `⟨h, k⟩_g = tr (G⁻¹ h_c G⁻¹ k_cᵀ)`, with `G`, `h_c`
and `k_c` the metric and the fields in the chart. -/
lemma metricInner_eq_trace_inChart
    {h k : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    metricInner (h x) (k x) = LinearMap.trace ℝ E
      ((((metricInChart I x₀ (extChartAt I x₀ x)).inverse).comp
        (formInChart x₀ h (extChartAt I x₀ x))).comp
        (((metricInChart I x₀ (extChartAt I x₀ x)).inverse).comp
          (formInChart x₀ k (extChartAt I x₀ x)).flip)).toLinearMap := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hxT : x ∈ e.baseSet := by simpa [e] using hx
  set Φ := (e.continuousLinearEquivAt ℝ x hxT).toLinearEquiv
  have hΦ (u : TangentSpace I x) : Φ u = e.continuousLinearMapAt ℝ x u := by
    simp [Φ, ← e.coe_continuousLinearEquivAt_eq hxT]
  have hΦs (a : E) : Φ.symm a = e.symmL ℝ x a := by
    simp [Φ, ← e.symm_continuousLinearEquivAt_eq hxT]
  have hk (b : E) : e.continuousLinearMapAt ℝ x (sharpL (TangentSpace I x)
      (LinearMap.toContinuousLinearMap ((k x).toBilinForm.flip (e.symmL ℝ x b)))) =
      (metricInChart I x₀ (extChartAt I x₀ x)).inverse
        ((formInChart x₀ k (extChartAt I x₀ x)).flip b) := by
    rw [continuousLinearMapAt_sharpL hx]
    congr 1
    ext c
    rw [ContinuousLinearMap.flip_apply, formInChart_apply hx]
    rfl
  rw [metricInner_eq_trace_symmCompOfNondegenerate, symmCompOfNondegenerate_toBilinForm,
    ← LinearMap.trace_conj' _ Φ]
  congr 1
  ext b
  simp only [LinearEquiv.conj_apply_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, hΦ, hΦs, symmCompOfNondegenerate_metricForm_apply]
  rw [← hk, ← continuousLinearMapAt_sharpL_comp hx, e.symmL_continuousLinearMapAt hxT]

/-- The metric square in coordinates: `|h|²_g = tr (G⁻¹ h_c G⁻¹ h_cᵀ)`. -/
lemma metricNormSq_eq_trace_inChart
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    metricNormSq (h x) = LinearMap.trace ℝ E
      ((((metricInChart I x₀ (extChartAt I x₀ x)).inverse).comp
        (formInChart x₀ h (extChartAt I x₀ x))).comp
        (((metricInChart I x₀ (extChartAt I x₀ x)).inverse).comp
          (formInChart x₀ h (extChartAt I x₀ x)).flip)).toLinearMap :=
  metricInner_eq_trace_inChart hx

/-- The dual square in coordinates: `⟪♯ω, ♯ω⟫ = ω_c(G⁻¹ ω_c)` with `ω_c = ω ∘ ∂`. -/
lemma inner_sharpL_self_eq_inChart {x : M} (hx : x ∈ (chartAt H x₀).source)
    (om : TangentSpace I x →L[ℝ] ℝ) :
    pseudoInner ℝ (sharpL (TangentSpace I x) om) (sharpL (TangentSpace I x) om) =
      (om.comp ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x))
        ((metricInChart I x₀ (extChartAt I x₀ x)).inverse
          (om.comp ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x))) := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hxT : x ∈ e.baseSet := by simpa [e] using hx
  rw [pseudoInner_sharpL_left, ← continuousLinearMapAt_sharpL hx, ContinuousLinearMap.comp_apply,
    e.symmL_continuousLinearMapAt hxT]

end Metric

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {x₀ : M}

local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- The covariant derivative of a field of bilinear forms in coordinates (O'Neill, Exercise 3.2,
for a `(0, 2)` field): `(∇_{∂_a} h)(∂_v, ∂_w) = ∂_a h_c(v, w) - h_c(Γ(a, v), w) - h_c(v, Γ(a, w))`,
with `Γ` the Christoffel symbols of the metric in the chart. -/
lemma homBundle_symmL_eq_covDerivInChart (hcov : cov.IsPseudoLeviCivitaConnection)
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hx : x ∈ (chartAt H x₀).source) (hh : MDiffAt (TB% h) x)
    (hhc : DifferentiableAt ℝ (formInChart x₀ h) (extChartAt I x₀ x)) (a v w : E) :
    cov.homBundle (cov.homBundle (trivial I M ℝ)) h x
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x a)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w) =
      covDerivInChart (metricInChart I x₀) (formInChart x₀ h) (extChartAt I x₀ x) v a w := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  set e := trivializationAt E (TangentSpace I) x₀
  have hxT : x ∈ e.baseSet := by simpa [e] using hx
  have hc (b : E) : MDiffAt (T% (fun y ↦ e.symmL ℝ y b)) x :=
    ((e.contMDiffOn_symmL_const (n := 1) b).contMDiffAt
      (e.open_baseSet.mem_nhds hxT)).mdifferentiableAt one_ne_zero
  have hcov' (b : E) : cov (fun y ↦ e.symmL ℝ y b) x (e.symmL ℝ x a) =
      e.symmL ℝ x (christoffel (metricInChart I x₀) (extChartAt I x₀ x) a b) := by
    have h1 := hcov.continuousLinearMapAt_apply_symmL hx b (e.symmL ℝ x a)
    rw [e.continuousLinearMapAt_symmL hxT] at h1
    rw [← h1, e.symmL_continuousLinearMapAt hxT]
  have key := cov.homBundle_homBundle_apply cov (trivial I M ℝ) hh (hc v) (hc w) (e.symmL ℝ x a)
  rw [key, trivial_apply, hcov' v, hcov' w, ← formInChart_apply hx, ← formInChart_apply hx]
  have hev : (fun y ↦ h y (e.symmL ℝ y v) (e.symmL ℝ y w)) =ᶠ[𝓝 x]
      (fun z ↦ formInChart x₀ h z v w) ∘ extChartAt I x₀ := by
    filter_upwards [(chartAt H x₀).open_source.mem_nhds hx] with y hy
    exact (formInChart_apply hy v w).symm
  have hd : DifferentiableAt ℝ (fun z ↦ formInChart x₀ h z v w) (extChartAt I x₀ x) :=
    (hhc.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)
  rw [hev.mvfderiv_eq, mvfderiv_comp_extChartAt hx hd, e.continuousLinearMapAt_symmL hxT,
    ← fderiv_apply₂ hhc, covDerivInChart_apply]

/-- The divergence of a field of bilinear forms in coordinates:
`(div h)(∂_v) = tr (a ↦ G⁻¹ (∇_a h)(v, ·))`. -/
lemma divergenceBilin_symmL_eq_divergenceInChart (hcov : cov.IsPseudoLeviCivitaConnection)
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hx : x ∈ (chartAt H x₀).source) (hh : MDiffAt (TB% h) x)
    (hhc : DifferentiableAt ℝ (formInChart x₀ h) (extChartAt I x₀ x)) (v : E) :
    cov.divergenceBilin h x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v) =
      divergenceInChart (metricInChart I x₀) (formInChart x₀ h) (extChartAt I x₀ x) v := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hxT : x ∈ e.baseSet := by simpa [e] using hx
  set Φ := (e.continuousLinearEquivAt ℝ x hxT).toLinearEquiv
  have hΦ (u : TangentSpace I x) : Φ u = e.continuousLinearMapAt ℝ x u := by
    simp [Φ, ← e.coe_continuousLinearEquivAt_eq hxT]
  have hΦs (a : E) : Φ.symm a = e.symmL ℝ x a := by
    simp [Φ, ← e.symm_continuousLinearEquivAt_eq hxT]
  rw [divergenceBilin_apply, divergenceInChart_apply, ← LinearMap.trace_conj' _ Φ]
  congr 1
  ext a
  simp only [LinearEquiv.conj_apply_apply, LinearMap.coe_mk, AddHom.coe_mk, hΦ, hΦs,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  rw [continuousLinearMapAt_sharpL hx]
  congr 1
  ext w
  simp only [ContinuousLinearMap.comp_apply]
  exact homBundle_symmL_eq_covDerivInChart hcov hx hh hhc a v w

variable [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [ContMDiffCovariantDerivative cov 1]

/-- The Ricci tensor in coordinates of a Levi-Civita connection: on coordinate vectors it is
`ricciInChart` of the metric in the chart, the trace of the curvature tensor in coordinates. -/
lemma ricci_symmL_eq_ricciInChart (hcov : cov.IsPseudoLeviCivitaConnection) {x : M}
    (hx : x ∈ (chartAt H x₀).source) (b c : E) :
    cov.ricci x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x b)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x c) =
      ricciInChart (metricInChart I x₀) (extChartAt I x₀ x) b c := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hxT : x ∈ e.baseSet := by simpa [e] using hx
  set Φ := (e.continuousLinearEquivAt ℝ x hxT).toLinearEquiv
  have hΦ (u : TangentSpace I x) : Φ u = e.continuousLinearMapAt ℝ x u := by
    simp [Φ, ← e.coe_continuousLinearEquivAt_eq hxT]
  have hΦs (a : E) : Φ.symm a = e.symmL ℝ x a := by
    simp [Φ, ← e.symm_continuousLinearEquivAt_eq hxT]
  rw [ricci_apply, ricciInChart_apply, ← LinearMap.trace_conj' _ Φ]
  congr 1
  ext a
  simp only [LinearEquiv.conj_apply_apply, LinearMap.coe_mk, AddHom.coe_mk, hΦ, hΦs]
  rw [hcov.continuousLinearMapAt_curvatureTensor hx]
  rfl

/-- The scalar curvature in coordinates: for every Levi-Civita connection,
`scal = tr (G⁻¹ Ric_c)` with `G = metricInChart I x₀` and `Ric_c = ricciInChart G` at the chart
point. -/
lemma scalarCurvature_eq_scalarCurvatureInChart (hcov : cov.IsPseudoLeviCivitaConnection) {x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    cov.scalarCurvature x = scalarCurvatureInChart (metricInChart I x₀) (extChartAt I x₀ x) := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hxT : x ∈ e.baseSet := by simpa [e] using hx
  set Φ := (e.continuousLinearEquivAt ℝ x hxT).toLinearEquiv
  have hΦ (u : TangentSpace I x) : Φ u = e.continuousLinearMapAt ℝ x u := by
    simp [Φ, ← e.coe_continuousLinearEquivAt_eq hxT]
  have hΦs (a : E) : Φ.symm a = e.symmL ℝ x a := by
    simp [Φ, ← e.symm_continuousLinearEquivAt_eq hxT]
  have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hx)
  have hinv := isInvertible_metricInChart (I := I) hz
  rw [scalarCurvature, scalarCurvatureInChart, ← LinearMap.trace_conj' _ Φ]
  congr 1
  ext b
  simp only [LinearEquiv.conj_apply_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, hΦ, hΦs]
  set om := cov.ricci x (e.symmL ℝ x b)
  have hG : metricInChart I x₀ (extChartAt I x₀ x) (e.continuousLinearMapAt ℝ x (sharpL _ om)) =
      ricciInChart (metricInChart I x₀) (extChartAt I x₀ x) b := by
    ext c
    rw [metricInChart_apply hx, e.symmL_continuousLinearMapAt hxT, pseudoInner_sharpL_left,
      ricci_symmL_eq_ricciInChart hcov hx]
  rw [← hG, hinv.inverse_apply_self]

end Connection

end PseudoRiemannian
