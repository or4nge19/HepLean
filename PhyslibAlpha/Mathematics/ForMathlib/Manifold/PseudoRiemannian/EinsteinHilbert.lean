/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.DivergenceIntegrals
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Variation
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart.Jet
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CurvatureInChart.ReducedRicciFamily
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Einstein
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Christoffel.Trace

/-!
# The first variation of the Einstein–Hilbert integral

Let `g` be a `C²` pseudo-Riemannian metric of any signature on a boundaryless manifold `M` of
dimension `k + 1`, `h` a symmetric `C²` field of bilinear forms vanishing off a compact set, and
`gₛ = g + s h` for `s` near `0`, with Levi-Civita connections `∇ˢ`.

## i. Overview

With `dvol` the volume
density `Manifold.volumeDensity`, which needs no orientation, and `G = Ric - (scal / 2) g` the
Einstein tensor, we prove Hilbert's first variation
`d/ds ∫_M ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g) = -∫_M ⟨G + Λ g, h⟩_g dvol_g`
at `s = 0`. The integrand vanishes off the support of `h`, so nothing is asked of `g` at
infinity. The variation of `∫_M scal dvol` itself follows when `scal_g dvol_g` is integrable, as
it is on a compact manifold.

**Implementation notes**

In the chart at a point the integrand is a smooth function of the `2`-jets of `G` and `H`, which
gives uniform `O(|s|)` increments and lets the derivative pass under the density integral
(`Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`); the divergence terms of the
pointwise variation integrate to zero because the model has no boundary
(`ModelWithCorners.Boundaryless`). The statements at regularity `C²` take a `C²` metric and `h`
on a `C³` manifold, whose tangent bundle is `C²`; the others are their `C³` cases on a smooth
manifold. Besse treats a smooth Riemannian metric on a compact manifold; here the metric
is `C²` of any signature, `M` need be neither compact nor oriented, and the relative integral asks
no integrability of `scal_g dvol_g`.

## ii. Key results

* `PseudoRiemannian.contDiffAt_scalarCurvatureInChart_mul_sqrt_abs_det_add_smul`: in a chart the
  integrand `scal(G + s H) √|det (G + s H)|` is jointly `C¹` in `(s, z)`.
* `PseudoRiemannian.exists_eventually_abs_add_mul_mul_scalarCurvatureInChart_sub_le`: for `C²`
  forms its increments are `O(|s|) √|det G|`, uniformly near `(0, z₀)`.
* `ContDiffAt.exists_eventually_norm_comp_sub_le`: increments of a `C¹` family along a
  convergent parameter are `O(|s|)`.
* `PseudoRiemannian.exists_contMDiffPseudoRiemannianMetric_add_smul`,
  `PseudoRiemannian.exists_pseudoLeviCivitaConnection_family_add_smul`: the metrics `g + s h` and
  their Levi-Civita connections exist for `s` near `0`.

In the namespace `CovariantDerivative.IsPseudoLeviCivitaConnection`:

* `hasDerivAt_scalarCurvature_mul_volumeDensity`: the pointwise first variation of the
  Einstein–Hilbert density, `(-⟨G, h⟩ + div div h - Δ tr_g h) dvol_g`.
* `continuous_scalarCurvature_of_two`, `contMDiff_ricci_of_two`,
  `contMDiff_einsteinTensor_of_two`: the curvatures of a `C²` metric are continuous.
* `densityIntegrable_sub_scalarCurvature_sub_mul_volumeDensity_of_two`:
  `(scal_{g'} - 2Λ) dvol_{g'} - (scal_g - 2Λ) dvol_g` is integrable for every `C²` metric `g'`
  equal to `g` off a compact set.
* `hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two`: the first
  variation of the relative integral.
* `hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity_of_two`,
  `hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity_of_compactSpace`: the first
  variation of `∫_M scal dvol`, when `scal_g dvol_g` is integrable and on a compact manifold.

## iii. Table of contents

- A. The Einstein–Hilbert integrand in a chart
- B. The first variation of the Einstein–Hilbert density at a point
- C. The first variation of the Einstein–Hilbert integral

## iv. References

* D. Hilbert, *Die Grundlagen der Physik (Erste Mitteilung)*, Göttinger Nachrichten (1915).
* Robert M. Wald, *General Relativity*, University of Chicago Press (1984).
* Arthur L. Besse, *Einstein Manifolds*, Springer (1987), §4.C.
* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, §§10–11.
-/

open PseudoRiemannian
open Bundle Set Filter Module PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative
open scoped Manifold Topology ContDiff

public section

namespace PseudoRiemannian

/-!
## A. The Einstein–Hilbert integrand in a chart
-/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The scalar curvature of a family is `C^m`: for `G` jointly `C^(m+2)` at `p₀` and
invertible there, `p ↦ scalarCurvatureInChart (G(p.1, ·)) p.2` is `C^m` at `p₀`
(`continuousAt_scalarCurvatureInChart_family` is `m = 0`). -/
lemma contDiffAt_scalarCurvatureInChart_family {G : P × E → E →L[ℝ] E →L[ℝ] ℝ}
    {p₀ : P × E} {m : ℕ} (hG : ContDiffAt ℝ (m + 2) G p₀) (hinv : (G p₀).IsInvertible) :
    ContDiffAt ℝ m (fun p : P × E ↦ scalarCurvatureInChart (fun z ↦ G (p.1, z)) p.2) p₀ := by
  set traceCLM' : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)
  have hG' : ContDiffAt ℝ ((m + 1 : ℕ) + 1) G p₀ := by
    convert hG using 1
    push_cast
    ring
  have hΓ := contDiffAt_christoffel_family hG' hinv
  have hι (q : P) : ContDiff ℝ ω (fun z : E ↦ (q, z)) := contDiff_const.prodMk contDiff_id
  have hΓuv (u v : E) : ContDiffAt ℝ ((m : ℕ∞ω) + 1)
      (fun p : P × E ↦ christoffel (fun z ↦ G (p.1, z)) p.2 u v) p₀ := by
    rw [← Nat.cast_succ]
    exact (hΓ.clm_apply (contDiffAt_const (c := u))).clm_apply (contDiffAt_const (c := v))
  have hDΓuv (u v : E) := contDiffAt_fderiv_snd (m := (m : ℕ∞ω))
    (G := fun p : P × E ↦ christoffel (fun z ↦ G (p.1, z)) p.2 u v) (hΓuv u v)
  have hdiff : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ (christoffel (fun z ↦ G (p.1, z))) p.2 := by
    filter_upwards [hΓ.eventually (by simp)] with p hp
    have hc := ContDiffAt.comp (g := fun p : P × E ↦ christoffel (fun z ↦ G (p.1, z)) p.2)
      (f := fun z : E ↦ (p.1, z)) p.2 hp ((hι p.1).contDiffAt.of_le le_top)
    exact hc.differentiableAt (by simp)
  have hΓm : ContDiffAt ℝ m (fun p : P × E ↦ christoffel (fun z ↦ G (p.1, z)) p.2) p₀ :=
    hΓ.of_le (by exact_mod_cast Nat.le_succ m)
  have hI : ContDiffAt ℝ m (fun p ↦ (G p).inverse) p₀ :=
    hinv.contDiffAt_map_inverse.comp p₀ (hG.of_le (by exact_mod_cast Nat.le_add_right m 2))
  have hR (v w : E) : ContDiffAt ℝ m (fun p : P × E ↦
      LinearMap.toContinuousLinearMap (riemannInChartLM (fun z ↦ G (p.1, z)) p.2 v w)) p₀ := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro u
    rw [contDiffWithinAt_univ]
    have e2 (a b c : E) : ContDiffAt ℝ m (fun p : P × E ↦
        christoffel (fun z ↦ G (p.1, z)) p.2 a (christoffel (fun z ↦ G (p.1, z)) p.2 b c)) p₀ :=
      (hΓm.clm_apply contDiffAt_const).clm_apply
        ((hΓm.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
    refine (((((hDΓuv v w).clm_apply (contDiffAt_const (c := u))).sub
      ((hDΓuv u w).clm_apply (contDiffAt_const (c := v)))).add (e2 u v w)).sub
      (e2 v u w)).congr_of_eventuallyEq ?_
    filter_upwards [hdiff] with p hp
    simp only [LinearMap.coe_toContinuousLinearMap', riemannInChartLM, LinearMap.coe_mk,
      AddHom.coe_mk, fderiv_christoffel_apply hp]
  have hRic : ContDiffAt ℝ m (fun p : P × E ↦ ricciInChart (fun z ↦ G (p.1, z)) p.2) p₀ := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro v
    rw [contDiffWithinAt_clm_apply]
    intro w
    rw [contDiffWithinAt_univ]
    exact traceCLM'.contDiff.contDiffAt.comp p₀ (hR v w)
  exact traceCLM'.contDiff.contDiffAt.comp p₀ (hI.clm_comp hRic)

omit [FiniteDimensional ℝ E] in
/-- Linear families are jointly regular: `(s, z) ↦ G z + s • H z` is `C^n` at `(s₁, z₁)` where
`G` and `H` are `C^n` at `z₁`. -/
lemma contDiffAt_add_smul_family {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G Hf : E → F} {n : ℕ∞ω} {s₁ : ℝ} {z₁ : E} (hG : ContDiffAt ℝ n G z₁)
    (hH : ContDiffAt ℝ n Hf z₁) :
    ContDiffAt ℝ n (fun p : ℝ × E ↦ G p.2 + p.1 • Hf p.2) (s₁, z₁) :=
  (hG.comp (s₁, z₁) contDiffAt_snd).add (contDiffAt_fst.smul (hH.comp (s₁, z₁) contDiffAt_snd))

/-- The Einstein–Hilbert integrand of a linear family in a chart is `C¹`: for fields of
forms `G`, `H` of class `C³` on an open set `U` and `G z₁ + s₁ H z₁` invertible,
`(s, z) ↦ scal(G + s H)(z) · √|det (G + s H)(z)|` (Gram determinant on any basis `e`) is `C¹`
at `(s₁, z₁)`. -/
lemma contDiffAt_scalarCurvatureInChart_mul_sqrt_abs_det_add_smul
    {G Hf : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ 3 G U)
    (hH : ContDiffOn ℝ 3 Hf U) {s₁ : ℝ} {z₁ : E} (hz₁ : z₁ ∈ U)
    (hinv : (G z₁ + s₁ • Hf z₁).IsInvertible) {n : ℕ} (e : Basis (Fin n) ℝ E) :
    ContDiffAt ℝ 1 (fun p : ℝ × E ↦ scalarCurvatureInChart (fun z ↦ G z + p.1 • Hf z) p.2 *
      √|(Matrix.of fun i j ↦ (G p.2 + p.1 • Hf p.2) (e i) (e j)).det|) (s₁, z₁) := by
  set Gp : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦ G p.2 + p.1 • Hf p.2 with hGp_def
  have hGp : ContDiffAt ℝ 3 Gp (s₁, z₁) :=
    contDiffAt_add_smul_family (hG.contDiffAt (hU.mem_nhds hz₁)) (hH.contDiffAt (hU.mem_nhds hz₁))
  have h1 : ContDiffAt ℝ 1 (fun p : ℝ × E ↦
      scalarCurvatureInChart (fun z ↦ Gp (p.1, z)) p.2) (s₁, z₁) :=
    contDiffAt_scalarCurvatureInChart_family (m := 1) (hGp.of_le (by norm_num)) hinv
  have hd : ContDiffAt ℝ 1 (fun p ↦ (Matrix.of fun i j ↦ Gp p (e i) (e j)).det) (s₁, z₁) := by
    rw [← contDiffWithinAt_univ]
    exact ContDiffWithinAt.matrix_det fun i j ↦ ((hGp.of_le (by norm_num)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const |>.contDiffWithinAt
  have hd0 : (Matrix.of fun i j ↦ Gp (s₁, z₁) (e i) (e j)).det ≠ 0 :=
    (ContinuousLinearMap.det_gram_ne_zero_iff e).2 hinv
  have h2 := (hd.norm ℝ hd0).sqrt (norm_ne_zero_iff.2 hd0)
  simp only [Real.norm_eq_abs] at h2
  exact h1.mul h2

/-- Increments of a `C¹` family along a convergent parameter are `O(|s|)`: for `Ψ` jointly
`C¹` at `(0, q₀)` and `u` tending to `q₀` along `l`, `‖Ψ (s, u z) - Ψ (0, u z)‖ ≤ C |s|` for `s`
near `0` and `z` eventually along `l`. Nothing is asked of `u` beyond the limit. -/
lemma _root_.ContDiffAt.exists_eventually_norm_comp_sub_le {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ψ : ℝ × P → X} {u : Z → P} {l : Filter Z} {q₀ : P}
    (hΨ : ContDiffAt ℝ 1 Ψ (0, q₀)) (hu : Tendsto u l (𝓝 q₀)) :
    ∃ C : ℝ, ∀ᶠ p : ℝ × Z in 𝓝 0 ×ˢ l, ‖Ψ (p.1, u p.2) - Ψ (0, u p.2)‖ ≤ C * |p.1| := by
  obtain ⟨L, t, ht, hL⟩ := hΨ.exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨L, ?_⟩
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds (0 : ℝ) hε)
    (hu (Metric.ball_mem_nhds q₀ hε))] with p hp
  obtain ⟨hp1, hp2⟩ := mem_prod.1 hp
  have hm (s : ℝ) (hs : |s| < ε) : ((s, u p.2) : ℝ × P) ∈ t := hεt (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt hs hp2)
  have hLd := hL.dist_le_mul _ (hm p.1 (by simpa using hp1)) _ (hm 0 (by simpa using hε))
  rw [dist_eq_norm, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
    max_eq_left (abs_nonneg _)] at hLd
  exact hLd

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- Weighted increments of an integrand that factors through a `C¹` map are `O(|s|)`: if
`F(s, z) = F̃(s, J z)` near `(0, z₀)` with `F̃` jointly `C¹` at `(0, J z₀)` and `J` continuous at
`z₀`, then for weights `Φ`, `Ψ` and a density `D > 0` continuous at `z₀`, the increment
`(Φ + s Ψ)(z) F(s, z) - Φ(z) F(0, z)` is bounded by `C |s| D(z)` near `(0, z₀)`: the increments of
`F̃` along `J` are `O(|s|)` (`ContDiffAt.exists_eventually_norm_comp_sub_le`). `J` is a `2`-jet, so
that a `C²` field gives a `C¹` `F̃`
(`exists_eventually_abs_add_mul_mul_scalarCurvatureInChart_sub_le`). -/
lemma _root_.ContDiffAt.exists_eventually_abs_add_mul_mul_comp_sub_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : ℝ × E → ℝ} {F' : ℝ × X → ℝ} {J : E → X}
    {Φ Ψ D : E → ℝ} {z₀ : E} (hF' : ContDiffAt ℝ 1 F' (0, J z₀)) (hJ : ContinuousAt J z₀)
    (hFF : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), F p = F' (p.1, J p.2)) (hΦ : ContinuousAt Φ z₀)
    (hΨ : ContinuousAt Ψ z₀) (hD : ContinuousAt D z₀) (hD0 : 0 < D z₀) :
    ∃ C : ℝ, ∀ᶠ p : ℝ × E in 𝓝 (0, z₀),
      |(Φ p.2 + p.1 * Ψ p.2) * F p - (Φ p.2 + 0 * Ψ p.2) * F (0, p.2)| ≤ C * |p.1| * D p.2 := by
  obtain ⟨L, hL⟩ := hF'.exists_eventually_norm_comp_sub_le hJ
  rw [← nhds_prod_eq] at hL
  have hK : ContinuousAt (fun p : ℝ × E ↦ (p.1, J p.2)) ((0 : ℝ), z₀) :=
    continuousAt_fst.prodMk (hJ.comp continuousAt_snd)
  have hZ : ContinuousAt (fun p : ℝ × E ↦ ((0 : ℝ), p.2)) ((0 : ℝ), z₀) :=
    continuousAt_const.prodMk continuousAt_snd
  set a := |Φ z₀| + 1
  set c := |Ψ z₀| + 1
  set f := |F' (0, J z₀)| + 1
  have hΦb : ∀ᶠ z in 𝓝 z₀, |Φ z| ≤ a :=
    (hΦ.abs.eventually (eventually_lt_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hΨb : ∀ᶠ z in 𝓝 z₀, |Ψ z| ≤ c :=
    (hΨ.abs.eventually (eventually_lt_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hFb : ∀ᶠ q in 𝓝 ((0 : ℝ), J z₀), |F' q| ≤ f :=
    (hF'.continuousAt.abs.eventually (eventually_lt_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hDev : ∀ᶠ z in 𝓝 z₀, D z₀ / 2 ≤ D z :=
    (hD.eventually (eventually_gt_nhds (half_lt_self hD0))).mono fun _ hz ↦ hz.le
  have hsnd := continuous_snd.continuousAt (x := ((0 : ℝ), z₀))
  refine ⟨2 * (a * L + c * f) / D z₀, ?_⟩
  filter_upwards [hL, hsnd.eventually hΦb, hsnd.eventually hΨb, hK.eventually hFb,
    hsnd.eventually hDev, hFF, hZ.eventually hFF] with p hLd hpΦ hpΨ hpF hpD hFp hF0
  rw [Real.norm_eq_abs] at hLd
  rw [hFp, hF0]
  have ha : 0 ≤ a := by positivity
  have hc : 0 ≤ c := by positivity
  have hs : 0 ≤ |p.1| := abs_nonneg _
  have key : |(Φ p.2 + p.1 * Ψ p.2) * F' (p.1, J p.2) -
      (Φ p.2 + 0 * Ψ p.2) * F' (((0 : ℝ), p.2).1, J ((0 : ℝ), p.2).2)| ≤
      (a * L + c * f) * |p.1| := by
    have he : (Φ p.2 + p.1 * Ψ p.2) * F' (p.1, J p.2) -
        (Φ p.2 + 0 * Ψ p.2) * F' (((0 : ℝ), p.2).1, J ((0 : ℝ), p.2).2) =
        Φ p.2 * (F' (p.1, J p.2) - F' (0, J p.2)) + p.1 * (Ψ p.2 * F' (p.1, J p.2)) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h1 : |Φ p.2| * |F' (p.1, J p.2) - F' (0, J p.2)| ≤ a * (L * |p.1|) :=
      mul_le_mul hpΦ hLd (abs_nonneg _) ha
    have h2 : |p.1| * (|Ψ p.2| * |F' (p.1, J p.2)|) ≤ |p.1| * (c * f) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hpΨ hpF (abs_nonneg _) hc) hs
    nlinarith
  have h1 : 1 ≤ 2 / D z₀ * D p.2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hD0]
    linarith
  calc _ ≤ (a * L + c * f) * |p.1| := key
    _ = (a * L + c * f) * |p.1| * 1 := (mul_one _).symm
    _ ≤ (a * L + c * f) * |p.1| * (2 / D z₀ * D p.2) :=
        mul_le_mul_of_nonneg_left h1 ((abs_nonneg _).trans key)
    _ = 2 * (a * L + c * f) / D z₀ * |p.1| * D p.2 := by ring

/-- Weighted increments through a smooth family of jets: if near `(0, z₀)` the scalar
curvature of `G + s H` at `z` is that of the member `𝒢((s, J z, z), ·)` of a `C³` family, at `z`,
with `J` continuous at `z₀` and `𝒢((s, J z, z), z) = G z + s H z`, then the weighted increments
of the Einstein–Hilbert integrand `(Φ + s Ψ)(z) (scal(G + s H)(z) - c) √|det (G + s H)(z)|` are
`O(|s|) √|det G(z)|` near `(0, z₀)`: the integrand is `F̃(s, J z, z)` with `F̃` jointly `C¹`
(`contDiffAt_scalarCurvatureInChart_family`), and
`ContDiffAt.exists_eventually_abs_add_mul_mul_comp_sub_le` applies. -/
lemma exists_eventually_abs_add_mul_mul_scalarCurvatureInChart_sub_le_of_family
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G Hf : E → E →L[ℝ] E →L[ℝ] ℝ}
    (𝒢 : (ℝ × (X × E)) × E → E →L[ℝ] E →L[ℝ] ℝ) (J : E → X)
    (h𝒢 : ∀ q, ContDiffAt ℝ 3 𝒢 q) {z₀ : E} (hJ : ContinuousAt J z₀)
    (hval : ∀ (s : ℝ) z, 𝒢 ((s, (J z, z)), z) = G z + s • Hf z)
    (hscal : ∀ᶠ p : ℝ × E in 𝓝 (0, z₀),
      scalarCurvatureInChart (fun z ↦ G z + p.1 • Hf z) p.2 =
        scalarCurvatureInChart (fun y ↦ 𝒢 ((p.1, (J p.2, p.2)), y)) p.2)
    (hinv : (G z₀).IsInvertible) (hGc : ContinuousAt G z₀) (c : ℝ) {Φ Ψ : E → ℝ}
    (hΦ : ContinuousAt Φ z₀) (hΨ : ContinuousAt Ψ z₀) {n : ℕ} (e : Basis (Fin n) ℝ E) :
    ∃ C : ℝ, ∀ᶠ p : ℝ × E in 𝓝 (0, z₀),
      |(Φ p.2 + p.1 * Ψ p.2) * ((scalarCurvatureInChart (fun z ↦ G z + p.1 • Hf z) p.2 - c) *
          √|(Matrix.of fun i j ↦ (G p.2 + p.1 • Hf p.2) (e i) (e j)).det|) -
        (Φ p.2 + 0 * Ψ p.2) *
          ((scalarCurvatureInChart (fun z ↦ G z + (0 : ℝ) • Hf z) p.2 - c) *
            √|(Matrix.of fun i j ↦ (G p.2 + (0 : ℝ) • Hf p.2) (e i) (e j)).det|)| ≤
        C * |p.1| * √|(Matrix.of fun i j ↦ G p.2 (e i) (e j)).det| := by
  have h0G : G z₀ + (0 : ℝ) • Hf z₀ = G z₀ := by
    ext v w
    simp
  have hinv𝒢 : (𝒢 (((0 : ℝ), (J z₀, z₀)), z₀)).IsInvertible := by
    rw [hval, h0G]
    exact hinv
  have hι : ContDiffAt ℝ 1 (fun q : ℝ × (X × E) ↦ (q, q.2.2)) ((0 : ℝ), (J z₀, z₀)) :=
    (contDiff_id.prodMk (contDiff_snd.comp contDiff_snd)).contDiffAt
  have hfam : ContDiffAt ℝ ((1 : ℕ) + 2) 𝒢 (((0 : ℝ), (J z₀, z₀)), z₀) := by
    have h3 := h𝒢 (((0 : ℝ), (J z₀, z₀)), z₀)
    exact h3
  have hS1 := contDiffAt_scalarCurvatureInChart_family (m := 1) hfam hinv𝒢
  have hS : ContDiffAt ℝ 1 (fun q : ℝ × (X × E) ↦
      scalarCurvatureInChart (fun y ↦ 𝒢 (q, y)) q.2.2) ((0 : ℝ), (J z₀, z₀)) := by
    have h := hS1.comp ((0 : ℝ), (J z₀, z₀)) hι
    exact h
  have hd : ContDiffAt ℝ 1 (fun q : ℝ × (X × E) ↦
      (Matrix.of fun i j ↦ 𝒢 (q, q.2.2) (e i) (e j)).det) ((0 : ℝ), (J z₀, z₀)) := by
    rw [← contDiffWithinAt_univ]
    exact ContDiffWithinAt.matrix_det fun i j ↦ (((((h𝒢 _).of_le (by norm_num)).comp
      ((0 : ℝ), (J z₀, z₀)) hι).clm_apply contDiffAt_const).clm_apply
        contDiffAt_const).contDiffWithinAt
  have hd0 : (Matrix.of fun i j ↦ 𝒢 (((0 : ℝ), (J z₀, z₀)), z₀) (e i) (e j)).det ≠ 0 :=
    (ContinuousLinearMap.det_gram_ne_zero_iff e).2 hinv𝒢
  have h2 := (hd.norm ℝ hd0).sqrt (norm_ne_zero_iff.2 hd0)
  simp only [Real.norm_eq_abs] at h2
  have hF' := (hS.sub (contDiffAt_const (c := c))).mul h2
  have hFF : ∀ᶠ p : ℝ × E in 𝓝 ((0 : ℝ), z₀),
      (scalarCurvatureInChart (fun z ↦ G z + p.1 • Hf z) p.2 - c) *
          √|(Matrix.of fun i j ↦ (G p.2 + p.1 • Hf p.2) (e i) (e j)).det| =
        (scalarCurvatureInChart (fun y ↦ 𝒢 ((p.1, (J p.2, p.2)), y)) (p.1, (J p.2, p.2)).2.2 -
            c) *
          √|(Matrix.of fun i j ↦ 𝒢 ((p.1, (J p.2, p.2)), (p.1, (J p.2, p.2)).2.2)
            (e i) (e j)).det| := by
    filter_upwards [hscal] with p hp
    rw [hp, hval]
  have hdet : ContinuousAt (fun z ↦ √|(Matrix.of fun i j ↦ G z (e i) (e j)).det|) z₀ := by
    have hdc : ContinuousAt (fun z ↦ (Matrix.of fun i j ↦ G z (e i) (e j)).det) z₀ := by
      have hm : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.det) :=
        continuous_id.matrix_det
      refine hm.continuousAt.comp ?_
      exact continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦
        ((hGc.clm_apply continuousAt_const).clm_apply continuousAt_const)
    exact (Real.continuous_sqrt.comp continuous_abs).continuousAt.comp hdc
  exact ContDiffAt.exists_eventually_abs_add_mul_mul_comp_sub_le (J := fun z ↦ (J z, z)) hF'
    (hJ.prodMk continuousAt_id) hFF hΦ hΨ hdet
    (Real.sqrt_pos.2 (abs_pos.2 ((ContinuousLinearMap.det_gram_ne_zero_iff e).2 hinv)))

/-- The weighted increments of the Einstein–Hilbert integrand of a `C²` linear family are
`O(|s|)` (the textbook regularity): for fields of forms `G`, `H` of class `C²` on an open `U`,
`G z₀` invertible, a constant `c` and weights `Φ`, `Ψ` continuous at `z₀`, the increment of
`(Φ + s Ψ)(z) (scal(G + s H)(z) - c) √|det (G + s H)(z)|` is `O(|s|) √|det G(z)|` uniformly
near `(0, z₀)`. The integrand is not jointly `C¹`, but it factors through the `2`-jets: by
`scalarCurvatureInChart_eq_jetForm` the scalar curvature of `G + s H` at `z` is that of the
polynomial form `jetForm (j²G(z)) z + s jetForm (j²H(z)) z`, a smooth family in
`(s, j²G(z), j²H(z), z)`, and `j²` is continuous for `C²` fields
(`exists_eventually_abs_add_mul_mul_scalarCurvatureInChart_sub_le_of_family`). -/
lemma exists_eventually_abs_add_mul_mul_scalarCurvatureInChart_sub_le
    {G Hf : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U)
    (hH : ContDiffOn ℝ 2 Hf U) {z₀ : E} (hz₀ : z₀ ∈ U) (hinv : (G z₀).IsInvertible) (c : ℝ)
    {Φ Ψ : E → ℝ} (hΦ : ContinuousAt Φ z₀) (hΨ : ContinuousAt Ψ z₀) {n : ℕ}
    (e : Basis (Fin n) ℝ E) :
    ∃ C : ℝ, ∀ᶠ p : ℝ × E in 𝓝 (0, z₀),
      |(Φ p.2 + p.1 * Ψ p.2) * ((scalarCurvatureInChart (fun z ↦ G z + p.1 • Hf z) p.2 - c) *
          √|(Matrix.of fun i j ↦ (G p.2 + p.1 • Hf p.2) (e i) (e j)).det|) -
        (Φ p.2 + 0 * Ψ p.2) *
          ((scalarCurvatureInChart (fun z ↦ G z + (0 : ℝ) • Hf z) p.2 - c) *
            √|(Matrix.of fun i j ↦ (G p.2 + (0 : ℝ) • Hf p.2) (e i) (e j)).det|)| ≤
        C * |p.1| * √|(Matrix.of fun i j ↦ G p.2 (e i) (e j)).det| := by
  set b := Module.finBasis ℝ E
  have hU0 := hU.mem_nhds hz₀
  have hJ : ContDiffAt ℝ 0 (fun z ↦ (formJet b G z, formJet b Hf z)) z₀ :=
    (contDiffAt_formJet b (hG.contDiffAt hU0)).prodMk (contDiffAt_formJet b (hH.contDiffAt hU0))
  have hGH : ContinuousAt (fun p : ℝ × E ↦ G p.2 + p.1 • Hf p.2) ((0 : ℝ), z₀) :=
    (contDiffAt_add_smul_family (n := 0) ((hG.contDiffAt hU0).of_le (by norm_num))
      ((hH.contDiffAt hU0).of_le (by norm_num))).continuousAt
  have h0G : G z₀ + (0 : ℝ) • Hf z₀ = G z₀ := by
    ext v w
    simp
  have hinv0 : (G z₀ + (0 : ℝ) • Hf z₀).IsInvertible := by rwa [h0G]
  have hscal : ∀ᶠ p : ℝ × E in 𝓝 ((0 : ℝ), z₀),
      scalarCurvatureInChart (fun z ↦ G z + p.1 • Hf z) p.2 =
        scalarCurvatureInChart (fun y ↦ jetForm b (formJet b G p.2) p.2 y +
          p.1 • jetForm b (formJet b Hf p.2) p.2 y) p.2 := by
    filter_upwards [hGH.eventually hinv0.eventually_nhds,
      (continuousAt_snd (p := ((0 : ℝ), z₀))).eventually (hU.mem_nhds hz₀)] with p hp hpU
    exact scalarCurvatureInChart_add_smul_eq_jetForm b (hG.contDiffAt (hU.mem_nhds hpU))
      (hH.contDiffAt (hU.mem_nhds hpU)) hp
  let : NormedAddCommGroup ((E →L[ℝ] E →L[ℝ] ℝ) × (Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ) ×
      (Fin (finrank ℝ E) → Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ)) := inferInstance
  refine exists_eventually_abs_add_mul_mul_scalarCurvatureInChart_sub_le_of_family
    (X := ((E →L[ℝ] E →L[ℝ] ℝ) × (Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ) ×
        (Fin (finrank ℝ E) → Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ)) ×
        ((E →L[ℝ] E →L[ℝ] ℝ) × (Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ) ×
        (Fin (finrank ℝ E) → Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ)))
    (fun q ↦ jetForm b q.1.2.1.1 q.1.2.2 q.2 + q.1.1 • jetForm b q.1.2.1.2 q.1.2.2 q.2)
    (fun z ↦ (formJet b G z, formJet b Hf z)) (fun q ↦ ?_) hJ.continuousAt
    (fun s z ↦ by simp only [jetForm_self, formJet]) hscal hinv
    (hG.continuousOn.continuousAt hU0) c hΦ hΨ e
  · have hr := contDiff_id (𝕜 := ℝ) (E := ((((E →L[ℝ] E →L[ℝ] ℝ) ×
        (Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ) ×
        (Fin (finrank ℝ E) → Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ)) ×
        ((E →L[ℝ] E →L[ℝ] ℝ) × (Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ) ×
        (Fin (finrank ℝ E) → Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ))) × E) × E) (n := 3)
    have hA := (contDiff_fst.comp (contDiff_fst.comp (contDiff_fst.comp hr))).jetForm b
      (contDiff_snd.comp (contDiff_fst.comp hr)) (contDiff_snd.comp hr)
    have hB := (contDiff_snd.comp (contDiff_fst.comp (contDiff_fst.comp hr))).jetForm b
      (contDiff_snd.comp (contDiff_fst.comp hr)) (contDiff_snd.comp hr)
    have h := contDiffAt_add_smul_family (s₁ := q.1.1) (z₁ := (q.1.2, q.2)) hA.contDiffAt
      hB.contDiffAt
    have hre : ContDiff ℝ 3 (fun q : (ℝ × ((((E →L[ℝ] E →L[ℝ] ℝ) ×
        (Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ) ×
        (Fin (finrank ℝ E) → Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ)) ×
        ((E →L[ℝ] E →L[ℝ] ℝ) × (Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ) ×
        (Fin (finrank ℝ E) → Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ))) × E)) × E ↦
          (q.1.1, (q.1.2, q.2))) :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
    have h' := h.comp q hre.contDiffAt
    exact h'

end Chart

section Readout

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 2 M]
  [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- The Einstein–Hilbert density in a chart: for a Levi-Civita connection and a constant `a`,
on the target of the chart at `x₀` the chart density of `(scal - a) dvol_g` is
`(scal(G)(z) - a) · √|det G(z)|`, with `G = metricInChart I x₀` and the Gram determinant on the
model basis (`scalarCurvature_eq_scalarCurvatureInChart`,
`chartDensity_volumeDensity_pseudoInnerSL`). -/
lemma chartDensity_scalarCurvature_sub_mul_volumeDensity
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative c 1]
    (hc : c.IsPseudoLeviCivitaConnection) (a : ℝ) {n : ℕ} [Fact (finrank ℝ E = n)] {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    Manifold.chartDensity I (fun x ↦ (c.scalarCurvature x - a) •
        Manifold.volumeDensity (n := n) I (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x)
        x₀ z =
      (scalarCurvatureInChart (metricInChart I x₀) z - a) *
        √|(Matrix.of fun i j ↦ metricInChart I x₀ z
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)).det| := by
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  have h1 : c.scalarCurvature ((extChartAt I x₀).symm z) =
      scalarCurvatureInChart (metricInChart I x₀) z := by
    rw [scalarCurvature_eq_scalarCurvatureInChart hc hy, (extChartAt I x₀).right_inv hz]
  rw [← chartDensity_volumeDensity_pseudoInnerSL hz, ← h1]
  rfl

end Readout

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

/-!
## B. The first variation of the Einstein–Hilbert density at a point
-/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- The first variation of the Einstein–Hilbert density (Wald, *General Relativity*), at a
point and on any basis `b` of the tangent space: along Levi-Civita connections `∇ˢ` of `g + s h`
near `x`, `d/ds (scalˢ · √|det (g + s h)(bᵢ, bⱼ)|)` at `s = 0` is
`(-⟨G, h⟩_g + div div h - Δ (tr_g h)) · √|det g(bᵢ, bⱼ)|`, with `G = Ric - ½ scal g` the Einstein
tensor, in every signature. The product of the first variations of the scalar curvature
(`hasDerivAt_scalarCurvature`) and of the volume
(`hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`), with `⟨Ric, h⟩ - ½ scal tr_g h = ⟨G, h⟩`. -/
lemma hasDerivAt_scalarCurvature_mul_volumeDensity (hcov : cov.IsPseudoLeviCivitaConnection)
    {covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (covs s).torsion y = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0)
    {n : ℕ} (b : Basis (Fin n) ℝ (TangentSpace I x)) :
    HasDerivAt (fun s ↦ LinearMap.trace ℝ (TangentSpace I x)
        (((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse) ∘L
            (covs s).ricci x).toLinearMap *
        Manifold.volumeDensity I (fun y ↦
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x b)
      ((-metricInner (h x) (cov.einsteinTensor x) +
        (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.divergence (gradient I (fun y ↦ metricTrace (h y))) x)) *
        Manifold.volumeDensity I (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b) 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Nonempty (Basis (Fin n) ℝ (TangentSpace I x)) := ⟨b⟩
  -- At `s = 0` the Ricci tensor is that of `∇`.
  have hD0 := (hcov.eventually_difference_eq_smul (hh.self_of_nhds.mdifferentiableAt (by norm_num))
    hsymm.self_of_nhds (hcovs.mono fun s hs ↦ hs.self_of_nhds)).self_of_nhds
  have hDD0 := (hcov.eventually_homBundle_difference_eq_smul hh hsymm hcovs).self_of_nhds
  simp only [zero_smul] at hD0 hDD0
  have hR0 : (covs 0).ricci x = cov.ricci x := by
    ext v w
    rw [ricci_apply, ricci_apply]
    congr 1
    ext u
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [cov.curvatureTensor_eq_add_difference_of_torsion_eq_zero (covs 0) hcov.torsion x u v w]
    simp [hD0, hDD0]
  have h00 : ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
    TangentSpace I x →L[ℝ] ℝ) +
      (0 : ℝ) • h x = ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
    ext v w
    simp
  have hA0 : LinearMap.trace ℝ (TangentSpace I x)
      (((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) +
        (0 : ℝ) • h x).inverse) ∘L (covs 0).ricci x).toLinearMap = cov.scalarCurvature x := by
    rw [h00, inverse_flatEquiv, hR0]
    rfl
  have hvol0 : √|(Matrix.of fun i j ↦
    (((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + (0 : ℝ) • h x) (b i) (b j)).det| =
      Manifold.volumeDensity I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b := by
    rw [h00, coe_flatEquiv, Manifold.volumeDensity_apply]
  have hvol1 : √|(Matrix.of fun i j ↦ pseudoInner ℝ (b i) (b j) : Matrix (Fin n) (Fin n) ℝ).det| =
      Manifold.volumeDensity I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b := by
    rw [Manifold.volumeDensity_apply]
    congr 3
  have hG : metricInner (h x) (cov.einsteinTensor x) = metricInner (h x) (cov.ricci x) -
      cov.scalarCurvature x / 2 * metricTrace (h x) := by
    rw [← metricInner_pseudoInnerSL (h x), ← metricInner_smul_right, einsteinTensor,
      metricInner_sub_right]
  refine (((hcov.hasDerivAt_scalarCurvature hh hsymm hcovs).mul
    (hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul b (h x))).congr_deriv
      ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · rw [hA0, hvol0, hvol1, hG, linearizedScalarCurvature]
    ring
  · simp only [Manifold.volumeDensity_apply, Pi.mul_apply]

/-- The first variation of the Einstein–Hilbert density with a cosmological constant `Λ`, at a
point and on any basis `b`: along Levi-Civita connections `∇ˢ` of `g + s h` near `x`,
`d/ds ((scalˢ - 2Λ) · √|det (g + s h)(bᵢ, bⱼ)|)` at `s = 0` is
`(-⟨G, h⟩_g + div div h - Δ (tr_g h) - Λ tr_g h) · √|det g(bᵢ, bⱼ)|`
(`hasDerivAt_scalarCurvature_mul_volumeDensity`, and Jacobi's formula
`hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul` for the cosmological term). -/
lemma hasDerivAt_scalarCurvature_mul_volumeDensity_sub (hcov : cov.IsPseudoLeviCivitaConnection)
    {covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (covs s).torsion y = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0)
    (Λ : ℝ) {n : ℕ} (b : Basis (Fin n) ℝ (TangentSpace I x)) :
    HasDerivAt (fun s ↦ LinearMap.trace ℝ (TangentSpace I x)
        (((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse) ∘L
            (covs s).ricci x).toLinearMap *
        Manifold.volumeDensity I (fun y ↦
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x b -
        2 * Λ * Manifold.volumeDensity I
          (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
          TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) x b)
      ((-metricInner (h x) (cov.einsteinTensor x) +
        (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.divergence (gradient I (fun y ↦ metricTrace (h y))) x) - Λ * metricTrace (h x)) *
        Manifold.volumeDensity I (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b) 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Nonempty (Basis (Fin n) ℝ (TangentSpace I x)) := ⟨b⟩
  have hvol : √|(Matrix.of fun i j ↦ pseudoInner ℝ (b i) (b j) : Matrix (Fin n) (Fin n) ℝ).det| =
      Manifold.volumeDensity I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x b := by
    rw [Manifold.volumeDensity_apply]
    congr 3
  refine (((hcov.hasDerivAt_scalarCurvature_mul_volumeDensity hh hsymm hcovs b).sub
    ((hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul b (h x)).const_mul (2 * Λ))).congr_deriv
      ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · rw [hvol]
    ring
  · simp only [Manifold.volumeDensity_apply, Pi.sub_apply]

end Pointwise

section MetricObject

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I] {m : ℕ∞ω}

omit [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I] in
/-- An installed `C³` metric has a `C¹` Levi-Civita connection (`pseudoLeviCivitaConnection`, of
class `C¹` by `contMDiffCovariantDerivative_pseudoLeviCivitaConnection`), read with no ambient
pseudo-inner product. -/
lemma _root_.Bundle.ContMDiffPseudoRiemannianMetric.exists_pseudoLeviCivitaConnection
    [IsManifold I 3 M] (g' : ContMDiffPseudoRiemannianMetric I 3 E (TangentSpace I : M → Type _)) :
    ∃ c : CovariantDerivative I E (TangentSpace I : M → Type _),
      ContMDiffCovariantDerivative c 1 ∧
        letI := g'.toPseudoInnerProductSpace; c.IsPseudoLeviCivitaConnection := by
  let _ := g'.toPseudoInnerProductSpace
  have : IsManifold I (1 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  exact ⟨pseudoLeviCivitaConnection I M,
    contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M,
    isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I⟩

omit [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I] in
/-- An installed `C²` metric has a `C¹` Levi-Civita connection (`pseudoLeviCivitaConnection`, of
class `C¹` by `contMDiffCovariantDerivative_pseudoLeviCivitaConnection`), read with no ambient
pseudo-inner product. -/
lemma _root_.Bundle.ContMDiffPseudoRiemannianMetric.exists_pseudoLeviCivitaConnection_of_two
    [IsManifold I 3 M] (g' : ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _)) :
    ∃ c : CovariantDerivative I E (TangentSpace I : M → Type _),
      ContMDiffCovariantDerivative c 1 ∧
        letI := g'.toPseudoInnerProductSpace; c.IsPseudoLeviCivitaConnection := by
  let _ := g'.toPseudoInnerProductSpace
  have : IsManifold I (1 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  exact ⟨pseudoLeviCivitaConnection I M,
    contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M,
    isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I⟩

end MetricObject

/-!
## C. The first variation of the Einstein–Hilbert integral
-/

section MetricFamily

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] {n : ℕ}
  [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)]
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] in
/-- Nondegeneracy is read in a chart: a field of forms whose reading in the chart at `x₀` is
invertible at `φ x` is nondegenerate at `x`. -/
lemma _root_.PseudoRiemannian.nondegenerate_of_isInvertible_formInChart {x₀ x : M}
    (hx : x ∈ (chartAt H x₀).source)
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : (formInChart x₀ B (extChartAt I x₀ x)).IsInvertible) (v : TangentSpace I x)
    (hv : ∀ w, B x v w = 0) : v = 0 := by
  set T := trivializationAt E (TangentSpace I) x₀
  have hxT : x ∈ T.baseSet := by simpa [T] using hx
  have ha : formInChart x₀ B (extChartAt I x₀ x) (T.continuousLinearMapAt ℝ x v) = 0 := by
    ext c
    rw [formInChart_apply hx, T.symmL_continuousLinearMapAt (R := ℝ) hxT]
    exact hv _
  have ha0 : T.continuousLinearMapAt ℝ x v = 0 := by
    obtain ⟨L, hL⟩ := hB
    rw [← hL] at ha
    exact L.injective (ha.trans (map_zero L).symm)
  rw [← T.symmL_continuousLinearMapAt (R := ℝ) hxT v, ha0, map_zero]

/-- The metrics `g + s h` exist for `s` near `0`, as `C^n` metrics of the tangent bundle, for a
`C^n` metric and a `C^n` symmetric field `h` vanishing off a compact set: `g + s h` is
nondegenerate for `s` near `0` uniformly in the point, since in charts its Gram determinant is
continuous in `(s, z)` and nonzero at `s = 0` (tube lemma over the compact set; off it
`g + s h = g`). So the metric families of the first variations are never vacuous. -/
lemma _root_.PseudoRiemannian.exists_contMDiffPseudoRiemannianMetric_add_smul
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (TB% h))
    (hsymm : ∀ x a b, h x a b = h x b a) {K : Set M} (hK : IsCompact K)
    (hhK : ∀ x ∉ K, h x = 0) :
    ∃ gs : ℝ → ContMDiffPseudoRiemannianMetric I n E (TangentSpace I : M → Type _),
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
        ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
          TangentSpace I x →L[ℝ] ℝ) +
          s • h x := by
  classical
  set g' : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun s x ↦
    ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
      TangentSpace I x →L[ℝ] ℝ) + s • h x
    with hg'
  have hflat : (fun x : M ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) =
      fun x ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x) :=
    funext fun _ ↦ coe_flatEquiv
  have hsm (s : ℝ) : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (TB% g' s) := by
    have h1 := (contMDiff_pseudoInnerSL I n E (TangentSpace I : M → Type _)).add_section
      (hh.const_smul_section (a := s))
    refine h1.congr fun x ↦ ?_
    simp only [hg', coe_flatEquiv]
    rfl
  have hsy (s : ℝ) (x : M) (v w : TangentSpace I x) : g' s x v w = g' s x w v := by
    simp only [hg', add_apply, smul_apply, coe_flatEquiv_apply, hsymm x v w,
      real_pseudoInner_comm w v]
  have hnd0 (x : M) (v : TangentSpace I x) (hv : ∀ w,
    ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) v w = 0) : v = 0 :=
    PseudoInnerProductSpace.pseudoInner_nondegenerate v fun w ↦ by
      rw [← hv w, ← coe_flatEquiv (V := TangentSpace I x)]
  have hloc : ∀ x₀ ∈ K, ∃ V ∈ 𝓝 x₀, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ V,
      ∀ v : TangentSpace I x, (∀ w, g' s x v w = 0) → v = 0 := by
    intro x₀ _
    set e := Module.finBasis ℝ E
    set G := metricInChart I x₀
    set Hf := formInChart x₀ h
    have hz₀ := mem_extChartAt_target (I := I) x₀
    have hU := (isOpen_extChartAt_target (I := I) x₀).mem_nhds hz₀
    have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
      IsContMDiffPseudoRiemannianBundle.of_le (n := (n : ℕ∞ω)) zero_le
    have : IsManifold I ((0 : ℕ∞ω) + 1) M := by
      rw [zero_add]
      infer_instance
    have hG : ContDiffAt ℝ 0 G (extChartAt I x₀ x₀) :=
      (contDiffOn_metricInChart (n := 0) x₀).contDiffAt hU
    have hH : ContDiffAt ℝ 0 Hf (extChartAt I x₀ x₀) :=
      (contDiffOn_formInChart (x₀ := x₀) (n := 0)
        (hh.of_le zero_le).contMDiffOn).contDiffAt hU
    have hD : ContinuousAt (fun p : ℝ × E ↦
        (Matrix.of fun i j ↦ (G p.2 + p.1 • Hf p.2) (e i) (e j)).det) (0, extChartAt I x₀ x₀) := by
      have hGp := contDiffAt_add_smul_family (s₁ := 0) hG hH
      rw [← continuousWithinAt_univ]
      exact (ContDiffWithinAt.matrix_det fun i j ↦ ((hGp.clm_apply contDiffAt_const).clm_apply
        contDiffAt_const).contDiffWithinAt).continuousWithinAt
    have hD0 : (Matrix.of fun i j ↦ (G (extChartAt I x₀ x₀) + (0 : ℝ) • Hf (extChartAt I x₀ x₀))
        (e i) (e j)).det ≠ 0 := by
      refine (ContinuousLinearMap.det_gram_ne_zero_iff e).2 ?_
      have h0 : G (extChartAt I x₀ x₀) + (0 : ℝ) • Hf (extChartAt I x₀ x₀) =
          G (extChartAt I x₀ x₀) := by
        ext a c
        simp
      rw [h0]
      exact isInvertible_metricInChart (I := I) hz₀
    have hev := hD.eventually_ne hD0
    rw [nhds_prod_eq] at hev
    obtain ⟨pa, hpa, pb, hpb, hP⟩ := Filter.eventually_prod_iff.1 hev
    refine ⟨(chartAt H x₀).source ∩ extChartAt I x₀ ⁻¹' {z | pb z},
      inter_mem ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
        ((continuousAt_extChartAt x₀).preimage_mem_nhds hpb), ?_⟩
    filter_upwards [hpa] with s hs x hx
    refine nondegenerate_of_isInvertible_formInChart hx.1 ?_
    have hform : formInChart x₀ (g' s) (extChartAt I x₀ x) =
        G (extChartAt I x₀ x) + s • Hf (extChartAt I x₀ x) := by
      change formInChart x₀ (fun y ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) _ = _
      rw [formInChart_add, hflat, ← metricInChart_eq_formInChart]
      congr 1
      exact formInChart_smul (fun _ ↦ s) h _
    rw [hform]
    exact (ContinuousLinearMap.det_gram_ne_zero_iff e).1 (hP hs hx.2)
  choose! V hV hVs using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V hV
  have hnd : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x (v : TangentSpace I x), (∀ w, g' s x v w = 0) → v = 0 := by
    filter_upwards [(t.eventually_all).2 fun x₀ hx₀ ↦ hVs x₀ (htK x₀ hx₀)] with s hs x v hv
    by_cases hx : x ∈ K
    · obtain ⟨x₀, hx₀t, hxV⟩ := mem_iUnion₂.1 (hcover hx)
      exact hs x₀ hx₀t x hxV v hv
    · refine hnd0 x v fun w ↦ (Eq.trans ?_ (hv w))
      rw [hg']
      dsimp only
      rw [hhK x hx, add_apply, add_apply, smul_apply, smul_apply, zero_apply, zero_apply,
        smul_eq_mul, mul_zero, add_zero]
  refine ⟨fun s ↦ if H : ∀ x (v : TangentSpace I x), (∀ w, g' s x v w = 0) → v = 0 then
      ⟨g' s, hsy s, H, hsm s⟩ else ⟨g' 0, hsy 0, fun x v hv ↦ hnd0 x v fun w ↦ by
        simpa [hg'] using hv w, hsm 0⟩, ?_⟩
  filter_upwards [hnd] with s hs x
  rw [dite_eq_left hs]

end MetricFamily

section IntegralTwo

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

omit [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = k + 1)] in
/-- The scalar curvature of a `C²` metric is continuous: in the chart at `x₀` it is the chart
scalar curvature of the `C²` form `metricInChart I x₀`
(`scalarCurvature_eq_scalarCurvatureInChart`), continuous by
`continuousAt_scalarCurvatureInChart_family`. -/
lemma continuous_scalarCurvature_of_two (hcov : cov.IsPseudoLeviCivitaConnection) :
    Continuous cov.scalarCurvature := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  have hz₀ := mem_extChartAt_target (I := I) x₀
  have hO := (isOpen_extChartAt_target (I := I) x₀).mem_nhds hz₀
  have hG := ((contDiffOn_metricInChart (n := 2) x₀).contDiffAt hO).comp
    ((0 : ℝ), extChartAt I x₀ x₀) contDiffAt_snd
  have hsc := (continuousAt_scalarCurvatureInChart_family (P := ℝ)
    (G := fun p : ℝ × E ↦ metricInChart I x₀ p.2) hG
    (isInvertible_metricInChart (I := I) hz₀)).comp (x := extChartAt I x₀ x₀)
      (continuous_const.prodMk continuous_id).continuousAt
  have hev : (fun y ↦ scalarCurvatureInChart (metricInChart I x₀) (extChartAt I x₀ y)) =ᶠ[𝓝 x₀]
      cov.scalarCurvature :=
    Filter.eventually_of_mem (extChartAt_source_mem_nhds (I := I) x₀) fun y hy ↦
      (scalarCurvature_eq_scalarCurvatureInChart hcov
        (by simpa [extChartAt_source] using hy)).symm
  exact (hsc.comp (continuousAt_extChartAt x₀)).congr hev

omit [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = k + 1)] in
/-- The Ricci tensor of a `C²` metric is continuous: in the chart at `x₀` it is the chart Ricci
tensor of the `C²` form `metricInChart I x₀` (`ricci_symmL_eq_ricciInChart`), continuous by
`contDiffAt_ricciInChart_family` at `m = 0`. -/
lemma contMDiff_ricci_of_two (hcov : cov.IsPseudoLeviCivitaConnection) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% cov.ricci) := fun x₀ ↦ by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ContMDiffOn.contMDiffAt
    (contMDiffOn_zero_iff.2 (ContinuousOn.congr (f := fun x ↦ ricciInChart (metricInChart I x₀)
      (extChartAt I x₀ x)) (fun x hx ↦ ?_) fun x hx ↦ ?_))
    ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))⟩
  · have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target :=
      (extChartAt I x₀).map_source (by simpa using hx)
    exact ((contDiffAt_ricciInChart_family (P := ℝ) (m := 0)
      (G := fun p : ℝ × E ↦ metricInChart I x₀ p.2)
      ((((contDiffOn_metricInChart (n := 2) x₀).contDiffAt
        ((isOpen_extChartAt_target (I := I) x₀).mem_nhds hz)).comp ((0 : ℝ), extChartAt I x₀ x)
          contDiffAt_snd).of_le (by norm_num))
      (isInvertible_metricInChart (I := I) hz)).continuousAt.comp (x := extChartAt I x₀ x)
        (continuous_const.prodMk continuous_id).continuousAt |>.comp
          (continuousAt_extChartAt' (by simpa using hx))).continuousWithinAt
  · ext v w
    rw [← ricci_symmL_eq_ricciInChart hcov hx, ← formInChart_apply hx, formInChart,
      (extChartAt I x₀).left_inv (by simpa using hx)]

omit [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = k + 1)] in
/-- The Einstein tensor of a `C²` metric is continuous: Ricci and the scalar curvature are
(`contMDiff_ricci_of_two`, `continuous_scalarCurvature_of_two`). -/
lemma contMDiff_einsteinTensor_of_two (hcov : cov.IsPseudoLeviCivitaConnection) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% cov.einsteinTensor) :=
  hcov.contMDiff_ricci_of_two.sub_section ((contMDiff_zero_iff.2
    ((continuous_scalarCurvature_of_two hcov).div_const 2)).smul_section
      (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)))

omit [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = k + 1)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] in
/-- The scalar curvature is local in the metric: a Levi-Civita connection of a `C¹` metric
`g'` has the scalar curvature of `∇` at every point near which `g'` is the metric of `∇`; both are
the chart scalar curvature of the same form (`scalarCurvature_eq_scalarCurvatureInChart`). -/
lemma scalarCurvature_eq_of_eventuallyEq
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (g' : ContMDiffPseudoRiemannianMetric I 1 E (TangentSpace I : M → Type _))
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative c 1]
    (hc : letI := g'.toPseudoInnerProductSpace; c.IsPseudoLeviCivitaConnection) {x : M}
    (hx : ∀ᶠ y in 𝓝 x, g'.pseudoInner y = PseudoInnerProductSpace.pseudoInnerSL) :
    (letI := g'.toPseudoInnerProductSpace; c.scalarCurvature x) = cov.scalarCurvature x := by
  have hy : x ∈ (chartAt H x).source := mem_chart_source H x
  have hev : formInChart x g'.pseudoInner =ᶠ[𝓝 (extChartAt I x x)] metricInChart I x := by
    filter_upwards [(continuousAt_extChartAt_symm x).eventually
      (by rwa [extChartAt_to_inv x])] with z hz
    simp only [formInChart, metricInChart_eq_formInChart, hz]
  rw [scalarCurvature_eq_scalarCurvatureInChart hcov hy, ← scalarCurvatureInChart_congr hev]
  let _ := g'.toPseudoInnerProductSpace
  exact scalarCurvature_eq_scalarCurvatureInChart hc hy

omit [I.Boundaryless] [IsManifold I 3 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] in
/-- Compactly supported changes of a density against volume densities are integrable: for
`f`, `f'` continuous at the points of a compact `K` and fields of forms `g`, `g'` continuous
there, with `f' = f` and `g' = g` off `K`, the density `f' dvol_{g'} - f dvol_g` is integrable,
whether or not `f dvol_g` is. -/
lemma _root_.Manifold.densityIntegrable_mul_volumeDensity_sub_mul_volumeDensity
    [IsManifold I 1 M] {f f' : M → ℝ}
    {g g' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {K : Set M} (hK : IsCompact K) (hfK : ∀ x ∉ K, f' x = f x) (hgK : ∀ x ∉ K, g' x = g x)
    (hf' : ∀ x ∈ K, ContinuousAt f' x) (hf : ∀ x ∈ K, ContinuousAt f x)
    (hg' : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% g') x)
    (hg : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% g) x) :
    Manifold.DensityIntegrable I (fun x ↦ f' x • Manifold.volumeDensity (n := k + 1) I g' x -
      f x • Manifold.volumeDensity (n := k + 1) I g x) :=
  Manifold.densityIntegrable_of_continuousWithinAt I hK
    (fun x hx ↦ by simp only [Manifold.volumeDensity, hfK x hx, hgK x hx, sub_self])
    fun x hx ↦ (Manifold.continuousWithinAt_chartDensity_mul_volumeDensity I (hf' x hx)
      (hg' x hx)).sub (Manifold.continuousWithinAt_chartDensity_mul_volumeDensity I (hf x hx)
        (hg x hx))

/-- The relative Einstein–Hilbert action of a compactly supported change of metric is an
integral: for a `C²` metric `g'` equal to `g` off a compact set, a Levi-Civita connection `∇'`
of `g'` and a constant `Λ`, the density `(scal_{g'} - 2Λ) dvol_{g'} - (scal_g - 2Λ) dvol_g` is
integrable, with no condition on `g` at infinity: it vanishes off the compact set
(`scalarCurvature_eq_of_eventuallyEq`) and is continuous
(`Manifold.densityIntegrable_mul_volumeDensity_sub_mul_volumeDensity`). -/
lemma densityIntegrable_sub_scalarCurvature_sub_mul_volumeDensity_of_two
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (g' : ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative c 1]
    (hc : letI := g'.toPseudoInnerProductSpace; c.IsPseudoLeviCivitaConnection) {K : Set M}
    (hK : IsCompact K) (hgK : ∀ x ∉ K,
      g'.pseudoInner x = PseudoInnerProductSpace.pseudoInnerSL) (Λ : ℝ) :
    Manifold.DensityIntegrable I (fun x ↦
      ((letI := g'.toPseudoInnerProductSpace; c.scalarCurvature x) - 2 * Λ) •
          Manifold.volumeDensity (n := k + 1) I g'.pseudoInner x -
        (cov.scalarCurvature x - 2 * Λ) • Manifold.volumeDensity (n := k + 1) I (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) :=
  Manifold.densityIntegrable_mul_volumeDensity_sub_mul_volumeDensity hK
    (fun _ hx ↦ congrArg (· - 2 * Λ) (hcov.scalarCurvature_eq_of_eventuallyEq
      ⟨g'.pseudoInner, g'.symm, g'.nondegenerate, g'.contMDiff.of_le one_le_two⟩ hc
      (Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hx) hgK)))
    hgK
    (fun _ _ ↦ ((letI := g'.toPseudoInnerProductSpace
      continuous_scalarCurvature_of_two hc).sub continuous_const).continuousAt)
    (fun _ _ ↦ ((continuous_scalarCurvature_of_two hcov).sub continuous_const).continuousAt)
    (fun x _ ↦ (g'.contMDiff x).of_le zero_le_two)
    fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt

/-- The first variation of the relative Einstein–Hilbert action (Hilbert; Wald, *General
Relativity*; Besse, *Einstein Manifolds*, 4.C), in every signature, with no orientation of `M`
and no integrability of the action of `g`: for a `C²` metric `g` on a `C³` boundaryless
manifold, a constant `Λ`, a symmetric `C²` field of forms `h` vanishing off a compact
set, and metrics `gₛ = g + s h` for `s` near `0` with Levi-Civita connections `∇ˢ`,
`d/ds ∫_M ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g) = -∫_M ⟨G + Λ g, h⟩_g dvol_g` at
`s = 0`, `G = Ric - ½ scal g` the Einstein tensor (`einsteinTensor`). The integrand vanishes off
the compact support of the variation, so it is integrable whatever `g` does at infinity
(`densityIntegrable_sub_scalarCurvature_sub_mul_volumeDensity_of_two`). In each chart it is a
smooth function of the metric's two-jet on the locus of invertible forms; continuity of the
two-jets gives a uniform bound for the difference quotients along the affine metric variation
(`exists_eventually_abs_add_mul_mul_scalarCurvatureInChart_sub_le`). The pointwise derivative is
`(-⟨G, h⟩ + div div h - Δ tr_g h - Λ tr_g h) dvol_g`
(`hasDerivAt_scalarCurvature_mul_volumeDensity`,
`hasDerivAt_sqrt_abs_det_gram_flatEquiv_add_smul`), and the two divergences integrate to zero
(`densityIntegral_divergence_sharpL_divergenceBilin_mul_volumeDensity_eq_zero`,
`densityIntegral_laplacian_mul_volumeDensity_eq_zero`). -/
lemma hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h))
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0) (Λ : ℝ)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
        ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
            Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x -
          (cov.scalarCurvature x - 2 * Λ) • Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x))
      (-Manifold.densityIntegral I (fun x ↦ metricInner (h x) (cov.einsteinTensor x +
          (Λ • PseudoInnerProductSpace.pseudoInnerSL :
            TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) •
        Manifold.volumeDensity (n := k + 1) I (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x)) 0 := by
  classical
  -- `h` is symmetric: `g + s h` is, for some `s ≠ 0`.
  have hsymm : ∀ x a b, h x a b = h x b a := by
    have hgs' : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ x, (gs s).pseudoInner x =
        ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
          TangentSpace I x →L[ℝ] ℝ) +
          s • h x :=
      nhdsWithin_le_nhds hgs
    obtain ⟨s, hs, hs0⟩ := (hgs'.and self_mem_nhdsWithin).exists
    intro x a b
    have h1 := (gs s).symm x a b
    rw [hs x] at h1
    simp only [add_apply, smul_apply, coe_flatEquiv_apply, smul_eq_mul,
      real_pseudoInner_comm b a] at h1
    exact mul_left_cancel₀ hs0 (by linarith)
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1) with he
  set g₀ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y) with hg₀
  set vol : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) :=
    Manifold.volumeDensity (n := k + 1) I g₀ with hvol
  set ρ : ℝ → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun s x ↦
    ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
      Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x with hρ_def
  set S₀ : Set ℝ := {s | (∀ x, (gs s).pseudoInner x =
    ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x) ∧
    (letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection)} with hS₀_def
  have hS₀ : S₀ ∈ 𝓝 (0 : ℝ) := hgs.and hcovs
  have h0S : (0 : ℝ) ∈ S₀ := mem_of_mem_nhds hS₀
  -- At `s = 0` the metric is `g`, the scalar curvature that of `∇`; off the compact set too.
  have hflat0 (y : M) : ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + (0 : ℝ) • h y = g₀ y := by
    ext a b
    simp only [add_apply, smul_apply, zero_smul, add_zero, coe_flatEquiv_apply, hg₀]
    exact (real_pseudoInnerSL_apply a b).symm
  have hmet0 : (gs 0).pseudoInner = g₀ := funext fun y ↦ by rw [h0S.1 y, hflat0]
  have hscal0 (x : M) : (letI := (gs 0).toPseudoInnerProductSpace;
      (covs 0).scalarCurvature x) = cov.scalarCurvature x :=
    hcov.scalarCurvature_eq_of_eventuallyEq ⟨(gs 0).pseudoInner, (gs 0).symm, (gs 0).nondegenerate,
      (gs 0).contMDiff.of_le one_le_two⟩ h0S.2 (Eventually.of_forall fun y ↦ congrFun hmet0 y)
  have hρ0 : ρ 0 = fun x ↦ (cov.scalarCurvature x - 2 * Λ) • vol x := by
    funext x
    simp only [hρ_def, hscal0, hmet0, hvol]
  have hgK (s : ℝ) (hs : s ∈ S₀) (x : M) (hx : x ∉ K) : (gs s).pseudoInner x = g₀ x := by
    ext a b
    simp only [hs.1 x, hhK x hx, add_apply, smul_apply, zero_apply, smul_zero, add_zero,
      coe_flatEquiv_apply, hg₀]
    exact (real_pseudoInnerSL_apply a b).symm
  -- The family in charts.
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have hG3 (x₀ : M) : ContDiffOn ℝ 2 (formInChart x₀ g₀) (extChartAt I x₀).target :=
    contDiffOn_metricInChart (n := 2) x₀
  have hH3 (x₀ : M) : ContDiffOn ℝ 2 (formInChart x₀ h) (extChartAt I x₀).target :=
    contDiffOn_formInChart hh.contMDiffOn
  have hform (s : ℝ) (hs : s ∈ S₀) (x₀ : M) (w : E) : formInChart x₀ (gs s).pseudoInner w =
      formInChart x₀ g₀ w + s • formInChart x₀ h w := by
    rw [show (gs s).pseudoInner = fun y ↦ g₀ y + s • h y from
      funext fun y ↦ by rw [hs.1 y, coe_flatEquiv], formInChart_add]
    congr 1
    exact formInChart_smul (fun _ ↦ s) h w
  have hread (s : ℝ) (hs : s ∈ S₀) (x₀ : M) (z : E) (hz : z ∈ (extChartAt I x₀).target) :
      Manifold.chartDensity I (ρ s) x₀ z =
        (scalarCurvatureInChart (fun w ↦ formInChart x₀ g₀ w + s • formInChart x₀ h w) z -
          2 * Λ) * √|(Matrix.of fun i j ↦
            (formInChart x₀ g₀ z + s • formInChart x₀ h z) (e i) (e j)).det| :=
    calc Manifold.chartDensity I (ρ s) x₀ z
        = (scalarCurvatureInChart (formInChart x₀ (gs s).pseudoInner) z - 2 * Λ) *
          √|(Matrix.of fun i j ↦ formInChart x₀ (gs s).pseudoInner z (e i) (e j)).det| := by
          let _ := (gs s).toPseudoInnerProductSpace
          exact chartDensity_scalarCurvature_sub_mul_volumeDensity hs.2 (2 * Λ) hz
      _ = _ := by rw [funext (hform s hs x₀)]
  have hvolread (x₀ : M) (z : E) (hz : z ∈ (extChartAt I x₀).target) :
      Manifold.chartDensity I vol x₀ z =
        √|(Matrix.of fun i j ↦ formInChart x₀ g₀ z (e i) (e j)).det| :=
    chartDensity_volumeDensity_pseudoInnerSL hz
  -- Off the compact set the integrands do not move.
  have hoff (s : ℝ) (hs : s ∈ S₀) (x : M) (hx : x ∉ K) (b : Fin (k + 1) → E) :
      ρ s x b = ρ 0 x b := by
    obtain ⟨r, -, hr⟩ := Manifold.exists_forall_apply_eq_smul_chartDensity I (W := ℝ)
      (mem_extChartAt_source x) b
    have hz := mem_extChartAt_target (I := I) x
    rw [hr (ρ s), hr (ρ 0), hread s hs x _ hz, hread 0 h0S x _ hz]
    have hmem : (extChartAt I x).symm ⁻¹' Kᶜ ∈ 𝓝 (extChartAt I x x) :=
      (continuousAt_extChartAt_symm x).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact hK.isClosed.isOpen_compl.mem_nhds hx)
    have hH0 : ∀ᶠ w in 𝓝 (extChartAt I x x), formInChart x h w = 0 := by
      filter_upwards [hmem] with w hw
      simp only [formInChart, hhK _ hw, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
    have hc (c : ℝ) (w : E) (hw : formInChart x h w = 0) :
        formInChart x g₀ w + c • formInChart x h w = formInChart x g₀ w := by
      rw [hw]
      ext a b'
      simp
    rw [scalarCurvatureInChart_congr (g₂ := formInChart x g₀) (hH0.mono fun w hw ↦ hc s w hw),
      scalarCurvatureInChart_congr (g₂ := formInChart x g₀) (hH0.mono fun w hw ↦ hc 0 w hw),
      hc s _ hH0.self_of_nhds, hc 0 _ hH0.self_of_nhds]
  -- The increments are integrable: compactly supported and chart-continuous.
  have hi : ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.DensityIntegrable I (fun x ↦ ρ s x - ρ 0 x) := by
    filter_upwards [hS₀] with s hs
    rw [hρ0]
    exact densityIntegrable_sub_scalarCurvature_sub_mul_volumeDensity_of_two hcov (gs s) hs.2 hK
      (hgK s hs) Λ
  -- The increments are `O(|s|)` near each point of the compact set, uniformly.
  have hloc : ∀ x₀ ∈ K, ∃ C : ℝ, ∃ V ∈ 𝓝 x₀, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ V, ∀ b,
      ‖ρ s x b - ρ 0 x b‖ ≤ C * |s| * vol x b := by
    intro x₀ _
    have hz₀ := mem_extChartAt_target (I := I) x₀
    obtain ⟨C, hC'⟩ := exists_eventually_abs_add_mul_mul_scalarCurvatureInChart_sub_le
      (isOpen_extChartAt_target x₀) (hG3 x₀) (hH3 x₀) hz₀
      (isInvertible_metricInChart (I := I) hz₀) (2 * Λ) (Φ := fun _ ↦ 1) (Ψ := fun _ ↦ 0)
      continuousAt_const continuousAt_const e
    have hC : ∀ᶠ p : ℝ × E in 𝓝 (0, extChartAt I x₀ x₀),
        |(scalarCurvatureInChart (fun z ↦ formInChart x₀ g₀ z + p.1 • formInChart x₀ h z) p.2 -
              2 * Λ) *
            √|(Matrix.of fun i j ↦ (formInChart x₀ g₀ p.2 + p.1 • formInChart x₀ h p.2)
              (e i) (e j)).det| -
          ((scalarCurvatureInChart (fun z ↦ formInChart x₀ g₀ z + (0 : ℝ) • formInChart x₀ h z)
              p.2 - 2 * Λ) *
            √|(Matrix.of fun i j ↦ (formInChart x₀ g₀ p.2 + (0 : ℝ) • formInChart x₀ h p.2)
              (e i) (e j)).det|)| ≤
          C * |p.1| * √|(Matrix.of fun i j ↦ formInChart x₀ g₀ p.2 (e i) (e j)).det| :=
      hC'.mono fun p hp ↦ by simpa only [mul_zero, add_zero, one_mul] using hp
    rw [nhds_prod_eq] at hC
    obtain ⟨pa, hpa, pb, hpb, hP⟩ := Filter.eventually_prod_iff.1 hC
    refine ⟨C, (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' {z | pb z},
      inter_mem (extChartAt_source_mem_nhds x₀)
        ((continuousAt_extChartAt x₀).preimage_mem_nhds hpb), ?_⟩
    filter_upwards [hpa, hS₀] with s hsa hs x hx b
    obtain ⟨r, hr0, hr⟩ := Manifold.exists_forall_apply_eq_smul_chartDensity I (W := ℝ) hx.1 b
    have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hx.1
    have hb := hP hsa hx.2
    rw [hr (ρ s), hr (ρ 0), hr vol,
      hread s hs x₀ _ hz, hread 0 h0S x₀ _ hz, hvolread x₀ _ hz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr0]
    calc r * |_| ≤ r * (C * |s| * √|(Matrix.of fun i j ↦
          formInChart x₀ g₀ (extChartAt I x₀ x) (e i) (e j)).det|) :=
          mul_le_mul_of_nonneg_left hb hr0
      _ = _ := by ring
  -- Compactness: one constant, and a dominating density `χ dvol_g`, `χ = 1` on `K`.
  choose! C V hV hCV using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V hV
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨χ, hχK, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  set ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun x ↦ χ x • vol x
  have hρ₀ : Manifold.DensityIntegrable I ρ₀ :=
    Manifold.densityIntegrable_mul_volumeDensity I hχc.isCompact
      (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) (fun _ _ ↦ χ.continuous.continuousAt)
      fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  have hdom : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x b, ‖ρ s x b - ρ 0 x b - (ρ 0 x b - ρ 0 x b)‖ ≤
      (∑ x₀ ∈ t, |C x₀|) * |s - 0| * ‖ρ₀ x b‖ := by
    filter_upwards [(t.eventually_all).2 fun x₀ hx₀ ↦ hCV x₀ (htK x₀ hx₀), hS₀] with s hs hsS x b
    have hv : 0 ≤ vol x b := Manifold.volumeDensity_nonneg I g₀ x b
    have hC0 : 0 ≤ ∑ x₀ ∈ t, |C x₀| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [sub_self, sub_zero, sub_zero]
    by_cases hx : x ∈ K
    · obtain ⟨x₀, hx₀t, hxV⟩ := mem_iUnion₂.1 (hcover hx)
      have hρ₀x : ‖ρ₀ x b‖ = vol x b := by
        simp only [ρ₀, hχK hx, Pi.one_apply, one_smul, Real.norm_eq_abs, abs_of_nonneg hv]
      rw [hρ₀x]
      refine (hs x₀ hx₀t x hxV b).trans ?_
      have hCt : C x₀ ≤ ∑ x₀ ∈ t, |C x₀| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun x₀ ↦ |C x₀|)
          (fun _ _ ↦ abs_nonneg _) hx₀t)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCt (abs_nonneg _)) hv
    · rw [hoff s hsS x hx b, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hC0 (abs_nonneg _)) (norm_nonneg _)
  -- The pointwise derivative.
  have hsc (s : ℝ) (hs : s ∈ S₀) (x : M) :
      (letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) =
        LinearMap.trace ℝ (TangentSpace I x)
          (((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse) ∘L
            (covs s).ricci x).toLinearMap := by
    rw [(gs s).scalarCurvature_eq_trace_inverse_comp_ricci, hs.1 x]
  have hcovs' (x : M) : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (covs s).torsion y = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0 := by
    filter_upwards [hS₀] with s hs
    refine Eventually.of_forall fun y ↦ ?_
    rw [show (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
        TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) = fun z ↦ (gs s).pseudoInner z
      from funext fun z ↦ (hs.1 z).symm]
    let _ := (gs s).toPseudoInnerProductSpace
    have : IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffPseudoRiemannianBundle.of_le (n := 2) (by norm_num)
    exact ⟨congrFun hs.2.torsion y, hs.2.isPseudoMetricCompatible.homBundle_pseudoInnerSL y⟩
  set ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun x ↦
    (-metricInner (h x) (cov.einsteinTensor x) +
      (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
        cov.divergence (gradient I (fun y ↦ metricTrace (h y))) x) - Λ * metricTrace (h x)) • vol x
    with hρ'_def
  have hderiv (x : M) (b : Fin (k + 1) → TangentSpace I x) :
      HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) 0 := by
    rw [funext fun s ↦ Manifold.apply_eq_abs_det_smul_apply_finBasis I (ρ := ρ s) x b,
      Manifold.apply_eq_abs_det_smul_apply_finBasis I (ρ := ρ') x b]
    simp only [smul_eq_mul]
    refine ((hcov.hasDerivAt_scalarCurvature_mul_volumeDensity_sub (covs := covs)
      (Eventually.of_forall fun y ↦ (hh y).of_le (by norm_num))
      (Eventually.of_forall fun y ↦ hsymm y) (hcovs' x) Λ
      (e : Basis (Fin (k + 1)) ℝ E)).congr_of_eventuallyEq ?_).const_mul _
    filter_upwards [hS₀] with s hs
    rw [hρ_def]
    dsimp only
    refine (Module.Density.smul_apply _ _ _).trans ?_
    rw [smul_eq_mul, hsc s hs x, funext hs.1, sub_mul]
    rfl
  obtain ⟨hρ'i, hD⟩ := Manifold.densityIntegrable_and_hasDerivAt_densityIntegral I
    (ρ := fun s x ↦ ρ s x - ρ 0 x) hi hρ₀ hdom (N := ∅) (fun _ ↦ by simp)
    fun x _ b ↦ (hderiv x b).sub_const _
  -- The two divergences integrate to zero.
  have hh2 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) := hh
  have htrK : ∀ x ∉ K, metricTrace (h x) = 0 := fun x hx ↦ by rw [hhK x hx, metricTrace_zero]
  have htr2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ metricTrace (h y)) := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_metricTrace isOpen_univ hh2.contMDiffOn
  set B₁ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun x ↦
    cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x • vol x
  set B₂ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun x ↦
    cov.divergence (gradient I (fun y ↦ metricTrace (h y))) x • vol x
  set Gd : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun x ↦
    metricInner (h x) (cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) • vol x
  have hB₁i : Manifold.DensityIntegrable I B₁ :=
    hcov.densityIntegrable_divergence_sharpL_divergenceBilin_mul_volumeDensity hK hhK hh2
  have hB₂i : Manifold.DensityIntegrable I B₂ :=
    hcov.densityIntegrable_laplacian_mul_volumeDensity hK htrK fun x _ ↦ htr2 x
  have hB₁0 : Manifold.densityIntegral I B₁ = 0 :=
    hcov.densityIntegral_divergence_sharpL_divergenceBilin_mul_volumeDensity_eq_zero hK hhK hh2
  have hB₂0 : Manifold.densityIntegral I B₂ = 0 :=
    hcov.densityIntegral_laplacian_mul_volumeDensity_eq_zero hK htrK fun x _ ↦ htr2 x
  have h1 := Manifold.densityIntegrable_add_and_densityIntegral_add I hρ'i hB₂i
  have h2 := Manifold.densityIntegrable_sub_and_densityIntegral_sub I h1.1 hB₁i
  have hQ : ρ' + B₂ - B₁ = -Gd := by
    funext x
    ext b
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, ρ', B₁, B₂, Gd, Module.Density.add_apply,
      Module.Density.sub_apply, Module.Density.neg_apply, Module.Density.smul_apply, smul_eq_mul]
    rw [metricInner_add_right, metricInner_smul_right, metricInner_pseudoInnerSL]
    ring
  rw [hQ, Manifold.densityIntegral_neg I, h1.2, hB₁0, hB₂0] at h2
  rw [hρ0] at hD
  refine hD.congr_deriv ?_
  linarith [h2.2]

/-- The first variation of the Einstein–Hilbert integral (Hilbert; Wald, *General Relativity*;
Besse, *Einstein Manifolds*, 4.C), in every signature and with no orientation of `M`: for a `C²`
metric `g` on a boundaryless `C³` manifold, a symmetric `C²` field of forms `h`
vanishing off a compact set, metrics `gₛ = g + s h` for `s` near `0` with Levi-Civita connections
`∇ˢ`, and `∫_M scal_g dvol_g` integrable,
`d/ds ∫_M scal_{gₛ} dvol_{gₛ} = -∫_M ⟨G, h⟩_g dvol_g` at `s = 0`, `G = Ric - ½ scal g` the Einstein
tensor (`einsteinTensor`). The relative variation at `Λ = 0`
(`hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two`) plus the constant
`∫_M scal_g dvol_g`: for `s` near `0` the action is the relative action plus that constant
(`densityIntegrable_sub_scalarCurvature_sub_mul_volumeDensity_of_two`). -/
lemma hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity_of_two
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h))
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection)
    (hint : Manifold.DensityIntegrable I (fun x ↦ cov.scalarCurvature x •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
        x)) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
        (letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) •
          Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x))
      (-Manifold.densityIntegral I (fun x ↦ metricInner (h x) (cov.einsteinTensor x) •
        Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
          x)) 0 := by
  have hG0 (x : M) : metricInner (h x) (cov.einsteinTensor x + ((0 : ℝ) •
      PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) =
        metricInner (h x) (cov.einsteinTensor x) := by
    rw [metricInner_add_right, metricInner_smul_right, zero_mul, add_zero]
  have hrel := hasDerivAt_densityIntegral_sub_scalarCurvature_sub_mul_volumeDensity_of_two (k := k)
    hcov hh hK hhK 0 gs hgs covs hcovs
  simp only [mul_zero, sub_zero, hG0] at hrel
  refine (hrel.add_const (Manifold.densityIntegral I (fun x ↦ cov.scalarCurvature x •
    Manifold.volumeDensity (n := k + 1) I (fun y ↦
      PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x))
    ).congr_of_eventuallyEq ?_
  filter_upwards [hgs, hcovs] with s hs hcs
  have hi := densityIntegrable_sub_scalarCurvature_sub_mul_volumeDensity_of_two (k := k) hcov
    (gs s) hcs hK (fun x hx ↦ by
      ext a b
      simp only [hs x, hhK x hx, add_apply, smul_apply, zero_apply, smul_zero, add_zero,
        coe_flatEquiv_apply]
      exact (real_pseudoInnerSL_apply a b).symm) 0
  simp only [mul_zero, sub_zero] at hi
  rw [← (Manifold.densityIntegrable_add_and_densityIntegral_add I hi hint).2]
  congr 1
  funext x
  simp only [Pi.add_apply, sub_add_cancel]

end IntegralTwo

section FamilyTwo

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- The `C²` metrics `g + s h` and their `C¹` Levi-Civita connections exist for `s` near `0`,
for a `C²` symmetric field `h` vanishing off a compact set
(`exists_contMDiffPseudoRiemannianMetric_add_smul`,
`ContMDiffPseudoRiemannianMetric.exists_pseudoLeviCivitaConnection_of_two`): the family hypotheses
of `hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity_of_two` are never vacuous. -/
lemma _root_.PseudoRiemannian.exists_pseudoLeviCivitaConnection_family_add_smul_of_two
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h))
    (hsymm : ∀ x a b, h x a b = h x b a) {K : Set M} (hK : IsCompact K)
    (hhK : ∀ x ∉ K, h x = 0) :
    ∃ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
      (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)),
      (∀ s, ContMDiffCovariantDerivative (covs s) 1) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
        ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
          TangentSpace I x →L[ℝ] ℝ) +
          s • h x) ∧
      ∀ s, letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection := by
  obtain ⟨gs, hgs⟩ := exists_contMDiffPseudoRiemannianMetric_add_smul (n := 2) hh hsymm hK hhK
  choose covs hc hLC using fun s ↦ (gs s).exists_pseudoLeviCivitaConnection_of_two
  exact ⟨gs, covs, hc, hgs, hLC⟩

end FamilyTwo

section Integral

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 3 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- The first variation of the Einstein–Hilbert integral (Hilbert; Wald, *General Relativity*;
Besse, *Einstein Manifolds*, 4.C), in every signature and with no orientation of `M`: for a `C³`
metric `g` on a smooth boundaryless manifold, a symmetric `C³` field of forms `h`
vanishing off a compact set, metrics `gₛ = g + s h` for `s` near `0` with Levi-Civita connections
`∇ˢ`, and `∫_M scal_g dvol_g` integrable,
`d/ds ∫_M scal_{gₛ} dvol_{gₛ} = -∫_M ⟨G, h⟩_g dvol_g` at `s = 0`, `G = Ric - ½ scal g` the Einstein
tensor (`einsteinTensor`). The integrands differ from the one at `s = 0` only on the compact set;
in charts they are `scal(G + s H) √|det (G + s H)|`, jointly `C¹` in `(s, z)`, so their increments
are `O(|s|)` uniformly (`Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`); the pointwise
derivative is `(-⟨G, h⟩ + div div h - Δ tr_g h) dvol_g`
(`hasDerivAt_scalarCurvature_mul_volumeDensity`), and the two divergences integrate to zero
(`densityIntegral_divergence_sharpL_divergenceBilin_mul_volumeDensity_eq_zero`,
`densityIntegral_laplacian_mul_volumeDensity_eq_zero`). The case `C³` of
`hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity_of_two`. -/
lemma hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 3 (TB% h))
    {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (gs : ℝ → ContMDiffPseudoRiemannianMetric I 3 E (TangentSpace I : M → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection)
    (hint : Manifold.DensityIntegrable I (fun x ↦ cov.scalarCurvature x •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
        x)) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
        (letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) •
          Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x))
      (-Manifold.densityIntegral I (fun x ↦ metricInner (h x) (cov.einsteinTensor x) •
        Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y))
          x)) 0 := by
  have : IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 3) (by norm_num)
  have h := hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity_of_two hcov
    (hh.of_le (by norm_num)) hK hhK (fun s ↦ ⟨(gs s).pseudoInner, (gs s).symm, (gs s).nondegenerate,
      (gs s).contMDiff.of_le (by norm_num)⟩) hgs covs hcovs hint
  exact h

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] in
/-- The metrics `g + s h` and their Levi-Civita connections exist for `s` near `0`, for a `C³`
symmetric field `h` vanishing off a compact set (`exists_contMDiffPseudoRiemannianMetric_add_smul`,
`ContMDiffPseudoRiemannianMetric.exists_pseudoLeviCivitaConnection`): the family hypotheses of
`hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity` are never vacuous. -/
lemma _root_.PseudoRiemannian.exists_pseudoLeviCivitaConnection_family_add_smul
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 3 (TB% h))
    (hsymm : ∀ x a b, h x a b = h x b a) {K : Set M} (hK : IsCompact K)
    (hhK : ∀ x ∉ K, h x = 0) :
    ∃ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 3 E (TangentSpace I : M → Type _))
      (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)),
      (∀ s, ContMDiffCovariantDerivative (covs s) 1) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
        ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
          TangentSpace I x →L[ℝ] ℝ) +
          s • h x) ∧
      ∀ s, letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection := by
  obtain ⟨gs, hgs⟩ := exists_contMDiffPseudoRiemannianMetric_add_smul hh hsymm hK hhK
  choose covs hc hLC using fun s ↦ (gs s).exists_pseudoLeviCivitaConnection
  exact ⟨gs, covs, hc, hgs, hLC⟩

/-- The first variation of the Einstein–Hilbert integral, with its family constructed: for a
`C³` metric with integrable Einstein–Hilbert density and a symmetric `C³` field `h` vanishing off
a compact set, the metrics `gₛ = g + s h` (`s` near `0`) and Levi-Civita connections `∇ˢ` of them
exist, and along them `d/ds ∫_M scal_{gₛ} dvol_{gₛ} = -∫_M ⟨G, h⟩_g dvol_g` at `s = 0`
(`hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity`, which holds for every such
family). -/
lemma exists_hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 3 (TB% h))
    (hsymm : ∀ x a b, h x a b = h x b a) {K : Set M} (hK : IsCompact K) (hhK : ∀ x ∉ K, h x = 0)
    (hint : Manifold.DensityIntegrable I (fun x ↦ cov.scalarCurvature x •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x)) :
    ∃ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 3 E (TangentSpace I : M → Type _))
      (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (_ : ∀ s, ContMDiffCovariantDerivative (covs s) 1),
      (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
        ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
          TangentSpace I x →L[ℝ] ℝ) +
          s • h x) ∧
      (∀ s, letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) ∧
      HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
          (letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) •
            Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x))
        (-Manifold.densityIntegral I (fun x ↦ metricInner (h x) (cov.einsteinTensor x) •
          Manifold.volumeDensity (n := k + 1) I (fun y ↦
            PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x)) 0 := by
  obtain ⟨gs, covs, hc, hgs, hLC⟩ :=
    PseudoRiemannian.exists_pseudoLeviCivitaConnection_family_add_smul hh hsymm hK hhK
  exact ⟨gs, covs, hc, hgs, hLC, hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity hcov
    hh hK hhK gs hgs covs (Eventually.of_forall hLC) hint⟩

omit [I.Boundaryless] in
/-- On a compact manifold the Einstein–Hilbert density is integrable: the scalar curvature of
the Levi-Civita connection of a `C³` metric is continuous (the trace of the `C¹` Ricci tensor of a
`C²` connection, `contMDiff_ricci`). -/
lemma densityIntegrable_scalarCurvature_mul_volumeDensity [CompactSpace M]
    (hcov : cov.IsPseudoLeviCivitaConnection) :
    Manifold.DensityIntegrable I (fun x ↦ cov.scalarCurvature x •
      Manifold.volumeDensity (n := k + 1) I (fun y ↦
        PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x) := by
  have : IsManifold I (2 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (2 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  have : ContMDiffCovariantDerivative cov 2 := hcov.contMDiffCovariantDerivative
  have hS : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ metricTrace (cov.ricci x)) := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_metricTrace isOpen_univ cov.contMDiff_ricci.contMDiffOn
  exact Manifold.densityIntegrable_mul_volumeDensity I isCompact_univ
    (fun x hx ↦ absurd (mem_univ x) hx) (fun x _ ↦ (hS x).continuousAt)
    fun _ _ ↦ (contMDiff_pseudoInnerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt

/-- The first variation of the Einstein–Hilbert action of a closed manifold (Hilbert; Besse,
*Einstein Manifolds*, 4.C), in every signature and with no orientation: for a `C³` metric on a
compact boundaryless manifold, a symmetric `C³` field of forms `h`, metrics `gₛ = g + s h` for `s`
near `0` with Levi-Civita connections `∇ˢ`,
`d/ds ∫_M scal_{gₛ} dvol_{gₛ} = -∫_M ⟨G, h⟩_g dvol_g` at `s = 0`. The case `K = M` of
`hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity`, the integrability of the action
being a theorem (`densityIntegrable_scalarCurvature_mul_volumeDensity`). -/
lemma hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity_of_compactSpace
    [CompactSpace M] (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 3 (TB% h))
    (gs : ℝ → ContMDiffPseudoRiemannianMetric I 3 E (TangentSpace I : M → Type _))
    (hgs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) + s • h x)
    (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ),
      letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) :
    HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
        (letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) •
          Manifold.volumeDensity (n := k + 1) I (gs s).pseudoInner x))
      (-Manifold.densityIntegral I (fun x ↦ metricInner (h x) (cov.einsteinTensor x) •
        Manifold.volumeDensity (n := k + 1) I (fun y ↦
          PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x)) 0 :=
  hasDerivAt_densityIntegral_scalarCurvature_mul_volumeDensity hcov hh isCompact_univ
    (fun x hx ↦ absurd (mem_univ x) hx) gs hgs covs hcovs
    (densityIntegrable_scalarCurvature_mul_volumeDensity hcov)

end Integral

end CovariantDerivative.IsPseudoLeviCivitaConnection
