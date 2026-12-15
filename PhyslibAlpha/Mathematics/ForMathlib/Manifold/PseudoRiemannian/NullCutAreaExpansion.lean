/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Symmetric
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullFocusing

/-!
# The second-order area of a transported cut

Along a generator `γ` of an affinely parametrized null geodesic field `X`, the area density
`A = √det G` of Lie-transported connecting fields satisfies `A' = θ A`
(`CovariantDerivative.hasDerivAt_cutArea`), and the expansion satisfies the Raychaudhuri equation
`θ' = -θ² / n - tr σ² - Ric(X, X)` (`CovariantDerivative.raychaudhuri_null`).

## i. Overview

Hence `A` has the
second-order expansion `A(t) = A(0) + A(0) θ t + A(0) (θ² + θ') t² / 2 + o(t²)`, with no `C²`
hypothesis on `A`. Where the screen block of `∇X` vanishes (expansion, shear and twist zero), the
area deficit is the null Ricci curvature: `(A(t) - A(0)) / t² → -A(0) Ric(X, X) / 2`. In general
relativity this is the area deficit of Jacobson's local Rindler horizons.

**Implementation notes**

The hypotheses of `hasDerivAt_cutArea` and `raychaudhuri_null` are asked on a neighbourhood of
`t = 0`, since `A'` must exist near `0`. The vanishing of the screen block cannot be dropped: on
the converging light cone of Minkowski space `Ric = 0` while `det G = (R - t)⁴`
(`MinkowskiConeTest.det_gram_gen`), so `A(t) = (R - t)²` and `(A(t) - A(0)) / t²` diverges.

## ii. Key results

* `CovariantDerivative.tendsto_cutArea_sub_div_sq`: the second-order area expansion.
* `CovariantDerivative.tendsto_cutArea_sub_div_sq_of_screenBlock_eq_zero`: the area deficit of a
  cut whose screen block vanishes.

## iii. Table of contents

- A. The second-order area of a transported cut

## iv. References

* T. Jacobson, *Thermodynamics of spacetime: the Einstein equation of state*, Phys. Rev. Lett.
  75 (1995), 1260.
-/

/-!
## A. The second-order area of a transported cut
-/

public section

open Bundle FiberBundle Filter Set Module
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {X : Π x : M, TangentSpace I x} {γ : ℝ → M}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The second-order area expansion along a null generator: for Lie-transported connecting
fields of an affine null geodesic congruence, the area density `A = √det G` satisfies
`(A(t) - A(0) - A(0) θ t) / t² → A(0) (θ² - θ² / n - tr σ² - Ric(X, X)) / 2`, with `θ`, `σ` the
expansion and the trace-free screen block at `γ 0` in any adapted frame `o`. The proof combines
`hasDerivAt_cutArea`, `raychaudhuri_null` and the one-variable Peano form
`tendsto_inv_sub_sq_smul_sub_sub_smul_of_eventually_hasDerivAt`. -/
lemma tendsto_cutArea_sub_div_sq (hm : cov.IsPseudoMetricCompatible)
    (e : ι → Π x : M, TangentSpace I x)
    (c : ∀ t : ℝ, Basis (Option (Option ι)) ℝ (TangentSpace I (γ t)))
    (o : Basis (Option (Option ι)) ℝ (TangentSpace I (γ 0)))
    (hfields : ∀ᶠ t in 𝓝 0, CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), pseudoInner ℝ (X y) (X y) = 0))
    (hcut : ∀ᶠ t in 𝓝 0, (c t) none = X (γ t) ∧
      (∀ v, (c t).repr v (some none) = -pseudoInner ℝ (X (γ t)) v) ∧
      ∀ i, (c t) (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0)
    (hframe : o none = X (γ 0) ∧ ∀ v, o.repr v (some none) = -pseudoInner ℝ (X (γ 0)) v) :
    let A := fun t ↦ √((Matrix.of fun i j ↦ pseudoInner ℝ (e i (γ t)) (e j (γ t))).det)
    let θ := cov.divergence X (γ 0)
    let σ := Matrix.traceFreePart (Matrix.screenBlock
      (LinearMap.toMatrix o o (cov X (γ 0)).toLinearMap))
    Tendsto (fun t ↦ (A t - A 0 - A 0 * θ * t) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (A 0 * (θ ^ 2 - θ ^ 2 / Fintype.card ι - (σ ^ 2).trace -
        cov.ricci (γ 0) (X (γ 0)) (X (γ 0))) / 2)) := by
  intro A θ σ
  have hA : ∀ᶠ t in 𝓝 0, HasDerivAt A (A t * cov.divergence X (γ t)) t := by
    filter_upwards [hfields, hcut] with t ⟨hx, hγ, hv, htor, hg, hn⟩ ⟨hl, hnormal, hE⟩
    exact hasDerivAt_cutArea hm htor hx hg hn hγ hv e (fun i ↦ (hE i).2.1)
      (fun i ↦ (hE i).2.2) (c t) hl hnormal fun i ↦ (hE i).1
  obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := hfields.self_of_nhds
  have hθ : HasDerivAt (cov.divergence X ∘ γ) (-(θ ^ 2) / Fintype.card ι - (σ ^ 2).trace -
      cov.ricci (γ 0) (X (γ 0)) (X (γ 0))) 0 := by
    refine (hasDerivAt_expansion (cov := cov) hx hγ hv).congr_deriv ?_
    exact (cov.raychaudhuri_null hm htor hx hg hn o hframe.1 hframe.2).2
  have h := tendsto_inv_sub_sq_smul_sub_sub_smul_of_eventually_hasDerivAt hA
    (hA.self_of_nhds.mul hθ)
  simp only [sub_zero, smul_eq_mul] at h
  convert h using 2
  · ring
  · ring

/-- The area deficit of a cut with vanishing screen block is the null Ricci curvature: if the
screen block of `∇X` vanishes at `γ 0` (expansion, shear and twist zero), then
`(A(t) - A(0)) / t² → -A(0) Ric(X, X) / 2` for the area density `A = √det G` of Lie-transported
connecting fields. This is `tendsto_cutArea_sub_div_sq` with `θ = 0`, `σ = 0`. -/
lemma tendsto_cutArea_sub_div_sq_of_screenBlock_eq_zero (hm : cov.IsPseudoMetricCompatible)
    (e : ι → Π x : M, TangentSpace I x)
    (c : ∀ t : ℝ, Basis (Option (Option ι)) ℝ (TangentSpace I (γ t)))
    (o : Basis (Option (Option ι)) ℝ (TangentSpace I (γ 0)))
    (hfields : ∀ᶠ t in 𝓝 0, CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), pseudoInner ℝ (X y) (X y) = 0))
    (hcut : ∀ᶠ t in 𝓝 0, (c t) none = X (γ t) ∧
      (∀ v, (c t).repr v (some none) = -pseudoInner ℝ (X (γ t)) v) ∧
      ∀ i, (c t) (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0)
    (hframe : o none = X (γ 0) ∧ ∀ v, o.repr v (some none) = -pseudoInner ℝ (X (γ 0)) v)
    (hB : (LinearMap.toMatrix o o (cov X (γ 0)).toLinearMap).screenBlock = 0) :
    Tendsto (fun t ↦ (√((Matrix.of fun i j ↦ pseudoInner ℝ
        (e i (γ t)) (e j (γ t))).det) - √((Matrix.of fun i j ↦ pseudoInner ℝ
            (e i (γ 0))
            (e j (γ 0))).det)) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (-(√((Matrix.of fun i j ↦ pseudoInner ℝ
          (e i (γ 0)) (e j (γ 0))).det) * cov.ricci (γ 0) (X (γ 0)) (X (γ 0))) / 2)) := by
  have h := tendsto_cutArea_sub_div_sq hm e c o hfields hcut hframe
  obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := hfields.self_of_nhds
  have hθ : cov.divergence X (γ 0) = 0 := by
    rw [(cov.raychaudhuri_null hm htor hx hg hn o hframe.1 hframe.2).1, hB, Matrix.trace_zero]
  simp only [hB, hθ, Matrix.traceFreePart, Matrix.trace_zero, zero_div, zero_smul, sub_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, zero_sub] at h
  convert h using 2
  ring
