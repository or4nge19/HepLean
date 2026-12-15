/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullCongruence
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Causal
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.ChainRule
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LorentzianLength
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Deriv.Det
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.NullFrame
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The area density of a transported cut

Let `G` be the Gram matrix of connecting fields `e₁, …, eₙ` along a generator of a null geodesic
field `X`, Lie transported (`[X, eᵢ] = 0`).

## i. Overview

Differentiating gives `G' = Bᵀ G + G B`, with `B` the
screen block of `∇X`, and Jacobi's formula in its adjugate form gives `(det G)' = 2 θ det G`,
with no invertibility of `G`, and `(√det G)' = θ √det G`, where `θ = div X`. Both hold for
arbitrary bases of the cut. The areal radius `ρ = (det G)^{1/(2n)}` is the `n`-th root of the area
density `√det G`.

* `CovariantDerivative.arealRadius e x`: the areal radius `(det G)^{1/(2n)}`, `n = card ι`.

**Implementation notes**

The area identity needs no sign of `det G`: a cut read in an adapted frame has `det G ≠ 0`, and
where `det G < 0` both sides are `0`, since `√` of a negative number is `0`. `arealRadius` is a
`Real.rpow`: for `det G < 0` it is the junk value `|det G|^{1/(2n)} cos (π / (2n))`, and for
`n = 0` the exponent is `1 / 0 = 0` and `ρ = 1`.

## ii. Key results

* `Matrix.hasDerivAt_det_of_deformation`: `(det G)' = 2 det G tr B` if `G' = Bᵀ G + G B`, over
  any nontrivially normed field.
* `Matrix.hasDerivAt_sqrt_det_of_deformation`: `(√det G)' = √det G tr B` if moreover
  `det G ≠ 0`.
* `CovariantDerivative.det_gram_ne_zero`: a cut read in an adapted frame is nondegenerate.
* `CovariantDerivative.hasDerivAt_det_gram`, `CovariantDerivative.hasDerivAt_cutArea`:
  transport of the determinant and of the area density along a generator.
* `CovariantDerivative.arealRadius_eq_sqrt_sqrt`: with two connecting fields the areal radius is
  `√√det G`.

## iii. Table of contents

- A. The area density of a transported cut

## iv. References

* `Mathlib.Analysis.SpecialFunctions.Sqrt`
* `Mathlib.Analysis.SpecialFunctions.Pow.Real`
-/

/-!
## A. The area density of a transported cut
-/

public section

open Bundle FiberBundle Filter Module
open scoped Manifold ContDiff Topology Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant transport by an arbitrary deformation matrix, over any nontrivially normed
field: if `G' = Bᵀ G + G B`, then `(det G)' = 2 det G tr B`. No invertibility is assumed:
Jacobi's formula in the adjugate form `Matrix.hasDerivAt_det` and
`adj G G = G adj G = det G • 1`. -/
lemma hasDerivAt_det_of_deformation {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {G : 𝕜 → Matrix ι ι 𝕜} {t : 𝕜} (B : Matrix ι ι 𝕜)
    (hd : ∀ i j, HasDerivAt (fun s ↦ G s i j) ((Bᵀ * G t + G t * B) i j) t) :
    HasDerivAt (fun s ↦ (G s).det) (2 * (G t).det * B.trace) t := by
  refine (hasDerivAt_det hd).congr_deriv ?_
  rw [Matrix.mul_add, trace_add, ← Matrix.mul_assoc, trace_mul_comm _ (G t), ← Matrix.mul_assoc,
    mul_adjugate, ← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
    one_mul, trace_smul, trace_smul, trace_transpose, smul_eq_mul]
  ring

/-- Volume transport by an arbitrary deformation matrix: if `G' = Bᵀ G + G B` and
`det G ≠ 0`, then `(√det G)' = √det G tr B`. Where `det G < 0` both sides are `0`. -/
lemma hasDerivAt_sqrt_det_of_deformation {G : ℝ → Matrix ι ι ℝ} {t : ℝ} (B : Matrix ι ι ℝ)
    (hg : (G t).det ≠ 0)
    (hd : ∀ i j, HasDerivAt (fun s ↦ G s i j) ((Bᵀ * G t + G t * B) i j) t) :
    HasDerivAt (fun s ↦ √((G s).det)) (√((G t).det) * B.trace) t := by
  have hD := hasDerivAt_det_of_deformation B hd
  rcases hg.lt_or_gt with hneg | hpos
  · rw [Real.sqrt_eq_zero'.mpr hneg.le, zero_mul]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hD.continuousAt.eventually (gt_mem_nhds hneg)] with s hs
    exact Real.sqrt_eq_zero'.mpr hs.le
  · apply (hD.sqrt hpos.ne').congr_deriv
    field_simp
    nlinarith only [congrArg (fun z ↦ z * B.trace) (Real.sq_sqrt hpos.le)]

end Matrix

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
  {X : Π x : M, TangentSpace I x} {γ : ℝ → M} {t : ℝ}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The _areal radius_ `ρ = (det G)^{1/(2n)}` of a cut with `n = card ι` connecting fields
`e`, with Gram matrix `G = (⟪eᵢ, eⱼ⟫)`: the `n`-th root of the area density `√det G`. It is a
`Real.rpow`; for `det G < 0` it is the junk value `|det G|^{1/(2n)} cos (π / (2n))`, and for
`n = 0` it is `1`. -/
@[expose] noncomputable def arealRadius (e : ι → Π x : M, TangentSpace I x) (x : M) : ℝ :=
  (Matrix.of fun i j ↦ pseudoInner ℝ (e i x) (e j x)).det ^ (1 / (2 * Fintype.card ι : ℝ))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- In dimension four, with two connecting fields, the areal radius is the fourth root
`√√det G` wherever `det G ≥ 0`. -/
lemma arealRadius_eq_sqrt_sqrt (hι : Fintype.card ι = 2) {e : ι → Π x : M, TangentSpace I x}
    {x : M} (hG : 0 ≤ (Matrix.of fun i j ↦ pseudoInner ℝ (e i x) (e j x)).det) :
    arealRadius e x = √(√((Matrix.of fun i j ↦ pseudoInner ℝ (e i x) (e j x)).det)) := by
  rw [arealRadius, hι, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hG]
  norm_num

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative cov 1] in
/-- A cut read in an adapted frame is nondegenerate: if the screen of a frame `c` adapted to
`X x` (`c none = X x`, transverse coordinate `-⟪X x, ·⟫`) consists of the connecting fields, their
Gram matrix is invertible (`PseudoInnerProductSpace.det_gram_screen_ne_zero`). -/
lemma det_gram_ne_zero {x : M} (e : ι → Π x : M, TangentSpace I x)
    (c : Basis (Option (Option ι)) ℝ (TangentSpace I x)) (hl : c none = X x)
    (hn : ∀ v, c.repr v (some none) = -pseudoInner ℝ (X x) v) (he : ∀ i,
      c (some (some i)) = e i x) :
    (Matrix.of fun i j ↦ pseudoInner ℝ (e i x) (e j x)).det ≠ 0 := by
  have h := PseudoInnerProductSpace.det_gram_screen_ne_zero c fun v ↦ by rw [hl]; exact hn v
  have hG : (Matrix.of fun i j ↦ pseudoInner ℝ
      (e i x) (e j x)) = Matrix.of fun i j ↦ pseudoInner ℝ (c (some (some i)))
    (c (some (some j))) := by
    ext i j
    simp only [Matrix.of_apply, he]
  rwa [hG]

/-- Determinant transport for Lie-transported connecting fields of a null geodesic congruence:
`(det G)' = 2 θ det G` along the generator, with no condition on `det G`. The frame need only
agree with the connecting fields at the evaluation point. -/
lemma hasDerivAt_det_gram (hm : cov.IsPseudoMetricCompatible) (ht : cov.torsion (γ t) = 0)
    (hX : CMDiffAt 2 (T% X) (γ t)) (hgeo : ∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0)
    (hnull : ∀ᶠ y in 𝓝 (γ t), pseudoInner ℝ (X y) (X y) = 0)
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hv : (velocity I γ t).2 = X (γ t))
    (e : ι → Π x : M, TangentSpace I x) (he : ∀ i, MDiffAt (T% (e i)) (γ t))
    (hLie : ∀ i, VectorField.mlieBracket I X (e i) (γ t) = 0)
    (b : Basis (Option (Option ι)) ℝ (TangentSpace I (γ t))) (hℓ : b none = X (γ t))
    (hn : ∀ v, b.repr v (some none) = -pseudoInner ℝ (X (γ t)) v)
    (hb : ∀ i, b (some (some i)) = e i (γ t)) :
    HasDerivAt (fun s ↦ (Matrix.of fun i j ↦ pseudoInner ℝ (e i (γ s)) (e j (γ s))).det)
      (2 * (Matrix.of fun i j ↦ pseudoInner ℝ
          (e i (γ t)) (e j (γ t))).det * cov.divergence X (γ t)) t := by
  let B := (LinearMap.toMatrix b b (cov X (γ t)).toLinearMap).screenBlock
  rw [(cov.raychaudhuri_null hm ht hX hgeo hnull b hℓ hn).1]
  apply Matrix.hasDerivAt_det_of_deformation (G := fun s ↦ (Matrix.of fun i j ↦ pseudoInner ℝ
      (e i (γ s)) (e j (γ s)))) B
  intro i j
  have hd := hX.mdifferentiableAt two_ne_zero
  have htpt (l : ι) : cov (e l) (γ t) (X (γ t)) = cov X (γ t) (e l (γ t)) := by
    have h := cov.torsion_apply hd (he l)
    simpa [ht, hLie, sub_eq_zero] using h.symm
  have hpair := hm.mvfderiv_inner_eq X (he i) (he j)
  have h := hasDerivAt_comp_velocity ((he i).pseudoInner_bundle (he j)) hγ
  apply h.congr_deriv
  rw [hv, hpair]
  change pseudoInner ℝ (cov (e i) (γ t) (X (γ t))) (e j (γ t)) +
    pseudoInner ℝ (e i (γ t)) (cov (e j) (γ t) (X (γ t))) = _
  rw [htpt, htpt]
  have hcol (v : TangentSpace I (γ t)) (l : ι)
      (hv' : pseudoInner ℝ (X (γ t)) v = 0) :
      pseudoInner ℝ v (e l (γ t)) =
        ∑ k, b.repr v (some (some k)) * pseudoInner ℝ (e k (γ t)) (e l (γ t)) := by
    have hl : pseudoInner ℝ (X (γ t)) (e l (γ t)) = 0 := by
      have h0 := hn (b (some (some l)))
      have hz : b.repr (b (some (some l))) (some none) = 0 := by simp
      rw [hz, hb] at h0
      linarith
    conv_lhs =>
      rw [real_pseudoInner_comm, ← PseudoInnerProductSpace.pseudoInnerSL_apply,
        ← b.sum_repr v, map_sum]
    simp only [map_smul, smul_eq_mul, PseudoInnerProductSpace.pseudoInnerSL_apply,
      Fintype.sum_option, hℓ, hb, hn v, hv', neg_zero, zero_mul, zero_add,
      real_pseudoInner_comm (X (γ t)) (e l (γ t)), hl, mul_zero]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (_ * ·)
      (real_pseudoInner_comm (e k (γ t)) (e l (γ t)))
  have hperp := hm.inner_cov_eq_zero_of_null hd hnull
  rw [hcol _ j (hperp _), real_pseudoInner_comm _ (e i (γ t)), hcol _ i (hperp _)]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    B, Matrix.screenBlock, Matrix.submatrix_apply, LinearMap.toMatrix_apply, hb, Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [real_pseudoInner_comm (e i (γ t)) (e k (γ t)), mul_comm]
  rfl

/-- Area transport for Lie-transported connecting fields of a null geodesic congruence:
`(√det G)' = θ √det G`. The frame need only agree with the connecting fields at the evaluation
point. No sign of `det G` is assumed: `det G ≠ 0` because `b` is adapted
(`det_gram_ne_zero`), and where `det G < 0` both sides are `0`. -/
lemma hasDerivAt_cutArea (hm : cov.IsPseudoMetricCompatible) (ht : cov.torsion (γ t) = 0)
    (hX : CMDiffAt 2 (T% X) (γ t)) (hgeo : ∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0)
    (hnull : ∀ᶠ y in 𝓝 (γ t), pseudoInner ℝ (X y) (X y) = 0)
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hv : (velocity I γ t).2 = X (γ t))
    (e : ι → Π x : M, TangentSpace I x) (he : ∀ i, MDiffAt (T% (e i)) (γ t))
    (hLie : ∀ i, VectorField.mlieBracket I X (e i) (γ t) = 0)
    (b : Basis (Option (Option ι)) ℝ (TangentSpace I (γ t))) (hℓ : b none = X (γ t))
    (hn : ∀ v, b.repr v (some none) = -pseudoInner ℝ (X (γ t)) v)
    (hb : ∀ i, b (some (some i)) = e i (γ t)) :
    HasDerivAt (fun s ↦ √((Matrix.of fun i j ↦ pseudoInner ℝ (e i (γ s)) (e j (γ s))).det))
      (√((Matrix.of fun i j ↦ pseudoInner ℝ
          (e i (γ t)) (e j (γ t))).det) * cov.divergence X (γ t)) t := by
  have hD := hasDerivAt_det_gram hm ht hX hgeo hnull hγ hv e he hLie b hℓ hn hb
  rcases (det_gram_ne_zero e b hℓ hn hb).lt_or_gt with hneg | hpos
  · rw [Real.sqrt_eq_zero'.mpr hneg.le, zero_mul]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hD.continuousAt.eventually (gt_mem_nhds hneg)] with s hs
    exact Real.sqrt_eq_zero'.mpr hs.le
  · apply (hD.sqrt hpos.ne').congr_deriv
    field_simp
    nlinarith only [congrArg (fun z ↦ z * cov.divergence X (γ t)) (Real.sq_sqrt hpos.le)]

end CovariantDerivative
