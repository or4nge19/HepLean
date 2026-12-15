/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.SturmComparison
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.NullFrame
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullConvergence
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullCutArea
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Focusing and the clock inequality of a null geodesic congruence

Let `X` be an affinely parametrized null geodesic field of a metric, torsion-free connection, with
expansion `θ = div X`, and `γ` an integral curve of `X`.

## i. Overview

For `n` Lie-transported connecting fields
with Gram matrix `G = (⟪eᵢ, eⱼ⟫)`, the areal radius `ρ = (det G)^{1/(2n)}` (`arealRadius`) satisfies
`ρ' = ρ θ / n`, and the Raychaudhuri equation becomes the per-ray Jacobi equation
`ρ'' = -ρ (tr σ² + Ric(X, X)) / n`, with `σ` the trace-free screen block of `∇X`. Under the null
convergence condition `Ric(X, X) ≥ 0` and without twist, `ρ` is concave in the affine parameter.
This gives the clock inequality `ρ(b) - ρ(a) ≤ ρ'(a) (b - a)`, with equality exactly when the shear
and the null Ricci curvature vanish on `(a, b)`. In a Lorentzian manifold it also gives the
focusing bound: a twist-free congruence converging at `γ a` cannot stay regular for an affine
duration of `(dim M - 2) / |θ(γ a)|`.

**Implementation notes**

All conditions are imposed on the open segment `(a, b)`, so a vertex of a cone may sit at an
endpoint, where the radius and its slope enter through continuity. The connecting fields are read
in a frame `c` adapted to `X`, so the cut is nondegenerate (`det_gram_ne_zero`), and the shear
in a second frame `o` with orthonormal screen, against which `det G ≥ 0`
(`PseudoInnerProductSpace.det_gram_nonneg`); neither frame need be differentiable in the affine
parameter, and no statement assumes a sign of `det G`. Twist-freeness enters only through
`Matrix.IsSymm.traceFreePart_sq_nonneg_eq_zero_iff`, which gives `tr σ² ≥ 0` with equality iff
`σ = 0`; a shear-free twisting congruence, such as Robinson's congruence of Minkowski space, has
`tr σ² < 0`. For an empty cut (`n = 0`) `ρ = 1` and the divisions by `n` are `x / 0 = 0`. On the
converging light cone of Minkowski space the focusing bound is the affine time to the vertex
(`MinkowskiConeTest.affine_duration_gen`) and the clock inequality is an equality
(`MinkowskiConeTest.shear_eq_zero_gen`). In general relativity the product of the areal radius
and the affine time is the clock of Chandrasekaran's null-cone quantization of gravity.

## ii. Key results

* `CovariantDerivative.hasDerivAt_expansion`: `(θ ∘ γ)' = X θ`.
* `CovariantDerivative.affine_duration_lt_of_negative_expansion`: the focusing bound.
* `CovariantDerivative.hasDerivAt_arealRadius`: `ρ' = ρ θ / n`.
* `CovariantDerivative.hasDerivAt_arealRadius_velocity`: the per-ray Jacobi equation
  `(ρ θ / n)' = -ρ (tr σ² + Ric(X, X)) / n`.
* `CovariantDerivative.clock_comparison_arealRadius`: the clock inequality and its equality case.
* `CovariantDerivative.hasDerivAt_cutRadius`, `CovariantDerivative.hasDerivAt_cutRadius_velocity`,
  `CovariantDerivative.clock_comparison_of_null_congruence`: the same in dimension four
  (`ι = Fin 2`), where the areal radius is `√√det G`.

## iii. Table of contents

- A. Focusing and the clock inequality of a null geodesic congruence
- B. Dimension four

## iv. References

* S. W. Hawking, G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University
  Press (1973).
* I. Robinson, *Null electromagnetic fields*, J. Math. Phys. 2 (1961), 290.
* R. Penrose, W. Rindler, *Spinors and Space-Time*, vol. 2, Cambridge University Press (1986).
* V. Chandrasekaran, *An algebraic quantization of gravity from the null cone*,
  arXiv:2611.34924 (2026).
-/

/-!
## A. Focusing and the clock inequality of a null geodesic congruence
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
  {a b : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- The derivative of expansion along a generator is the directional derivative
of the divergence of the generating field. -/
lemma hasDerivAt_expansion {t : ℝ} (hx : CMDiffAt 2 (T% X) (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hv : (velocity I γ t).2 = X (γ t)) :
    HasDerivAt (cov.divergence X ∘ γ) (mvfderiv I (cov.divergence X) (γ t) (X (γ t))) t := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num
    infer_instance
  have hreg : (1 + 1 : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)
  have hd : MDifferentiableAt I 𝓘(ℝ) (cov.divergence X) (γ t) :=
    ((cov.contMDiffAt (n := 1) hx hreg).mdifferentiableAt one_ne_zero).trace_bundle
  simpa only [hv] using hasDerivAt_comp_velocity hd hγ

/-- An initially converging, twist-free null congruence cannot remain regular for an
affine duration of `(dim M - 2) / |θ(a)|` under null convergence. This is an upper bound
on a regular segment, with endpoint continuity of expansion. For `b < a` the bound holds
because its right side is positive. -/
lemma affine_duration_lt_of_negative_expansion (hDim : 2 < Module.finrank ℝ E)
    (hm : cov.IsPseudoMetricCompatible) (hc : ContinuousOn (cov.divergence X ∘ γ) (Icc a b))
    (ha : cov.divergence X (γ a) < 0)
    (hfields : ∀ t ∈ Ioo a b, CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), pseudoInner ℝ (X y) (X y) = 0) ∧ X (γ t) ≠ 0)
    (hind : ∀ t ∈ Ioo a b, PseudoInnerProductSpace.coindex (TangentSpace I (γ t)) = 1)
    (hRic : ∀ t ∈ Ioo a b, 0 ≤ cov.ricci (γ t) (X (γ t)) (X (γ t)))
    (htwist : ∀ t ∈ Ioo a b, ∀ v w : PseudoInnerProductSpace.orthogonalHyperplane (X (γ t)),
      pseudoInner ℝ (cov X (γ t) v) (w : TangentSpace I (γ t)) =
        pseudoInner ℝ (v : TangentSpace I (γ t)) (cov X (γ t) w)) :
    b-a < -((Module.finrank ℝ E - 2 : ℕ) : ℝ) / cov.divergence X (γ a) := by
  let d : ℝ := (Module.finrank ℝ E - 2 : ℕ)
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast Nat.sub_pos_of_lt hDim
  rcases lt_or_ge b a with hba | hab
  · exact (sub_neg.mpr hba).trans (div_pos_of_neg_of_neg (neg_neg_of_pos hd) ha)
  apply (sub_lt_neg_div_of_deriv_le_neg_sq_div hab hd hc _ _ ha).2.2
  · intro t ht
    obtain ⟨hx, hγ, hv, -⟩ := hfields t ht
    exact (hasDerivAt_expansion (cov := cov) hx hγ hv).differentiableAt
  · intro t ht
    obtain ⟨hx, hγ, hv, htor, hg, hn, hne⟩ := hfields t ht
    have hl : PseudoInnerProductSpace.IsNull (X (γ t)) := ⟨hn.self_of_nhds, hne⟩
    have h := cov.raychaudhuri_nullScreen_le hm htor hx hg hn hne (hind t ht)
      (hRic t ht) ((cov.isSelfAdjoint_opticalEndomorphism_iff hm
        (hx.mdifferentiableAt two_ne_zero) hn _).mpr (htwist t ht))
    have he := h.1
    rw [PseudoInnerProductSpace.finrank_nullScreen hl] at he
    rw [(hasDerivAt_expansion (cov := cov) hx hγ hv).deriv]
    exact he

/-- Area transport of the areal radius for a cut of any dimension `n = card ι`: for
Lie-transported connecting fields of an affine null geodesic congruence, the areal radius
`ρ = (det G)^{1/(2n)}` satisfies `ρ' = ρ θ / n` along the generator. No sign of `det G` is assumed;
`det G ≠ 0` because `c` is adapted (`det_gram_ne_zero`). For `n = 0` both sides are `0`. -/
lemma hasDerivAt_arealRadius (hm : cov.IsPseudoMetricCompatible) {t : ℝ}
    (e : ι → Π x : M, TangentSpace I x)
    (c : Basis (Option (Option ι)) ℝ (TangentSpace I (γ t)))
    (hfields : CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), pseudoInner ℝ (X y) (X y) = 0))
    (hcut : c none = X (γ t) ∧ (∀ v, c.repr v (some none) = -pseudoInner ℝ (X (γ t)) v) ∧
      ∀ i, c (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0) :
    HasDerivAt (fun s ↦ arealRadius e (γ s))
      (arealRadius e (γ t) * cov.divergence X (γ t) / Fintype.card ι) t := by
  obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := hfields
  obtain ⟨hl, hnormal, hE⟩ := hcut
  have hD := cov.hasDerivAt_det_gram hm htor hx hg hn hγ hv e (fun i ↦ (hE i).2.1)
    (fun i ↦ (hE i).2.2) c hl hnormal (fun i ↦ (hE i).1)
  have h0 := det_gram_ne_zero e c hl hnormal fun i ↦ (hE i).1
  refine (hD.rpow_const (p := 1 / (2 * Fintype.card ι : ℝ)) (Or.inl h0)).congr_deriv ?_
  rw [Real.rpow_sub_one h0, arealRadius]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with hι | hι
  · simp [hι]
  · field_simp

/-- **The per-ray Jacobi equation** for a cut of any dimension `n = card ι`:
`(ρ θ / n)' = -ρ (tr σ² + Ric(X, X)) / n`, with `σ` the trace-free screen block of the optical
matrix in any frame `o` adapted to the generator; it is the geometric shear when the screen
vectors of `o` are orthonormal. With `hasDerivAt_arealRadius` this is the equation
`ρ'' = -ρ (tr σ² + Ric(X, X)) / n` of each ray. For `n = 0` both sides are `0`. -/
lemma hasDerivAt_arealRadius_velocity (hm : cov.IsPseudoMetricCompatible) {t : ℝ}
    (e : ι → Π x : M, TangentSpace I x)
    (c o : Basis (Option (Option ι)) ℝ (TangentSpace I (γ t)))
    (hfields : CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), pseudoInner ℝ (X y) (X y) = 0))
    (hcut : c none = X (γ t) ∧ (∀ v, c.repr v (some none) = -pseudoInner ℝ (X (γ t)) v) ∧
      ∀ i, c (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0)
    (hframe : o none = X (γ t) ∧ ∀ v, o.repr v (some none) = -pseudoInner ℝ (X (γ t)) v) :
    let σ := Matrix.traceFreePart (Matrix.screenBlock
      (LinearMap.toMatrix o o (cov X (γ t)).toLinearMap))
    HasDerivAt (fun s ↦ arealRadius e (γ s) * cov.divergence X (γ s) / Fintype.card ι)
      (-arealRadius e (γ t) *
        ((σ ^ 2).trace + cov.ricci (γ t) (X (γ t)) (X (γ t))) / Fintype.card ι) t := by
  intro σ
  have hρ := hasDerivAt_arealRadius hm e c hfields hcut
  obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := hfields
  have hθ : HasDerivAt (cov.divergence X ∘ γ) (-(cov.divergence X (γ t) ^ 2) / Fintype.card ι -
      ((σ ^ 2).trace + cov.ricci (γ t) (X (γ t)) (X (γ t)))) t := by
    apply (hasDerivAt_expansion (cov := cov) hx hγ hv).congr_deriv
    rw [(cov.raychaudhuri_null hm htor hx hg hn o hframe.1 hframe.2).2]
    simp only [σ]
    ring
  exact hρ.mul_div_of_riccati hθ

/-- Normalized affine travel time to a cut, for a cut of any dimension `n = card ι`. Let `r`
be continuous on `[a, b]` and equal to the areal radius `(det G)^{1/(2n)}` on `(a, b)`, and `p`
continuous with `p = r'` on `(a, b)`. Then `r(b) - r(a) ≤ p(a) (b - a)`; with `r(a) = ε r(b)` the
left side is `(1 - ε) r(b)`. Under null convergence equality holds iff the shear and the null Ricci
curvature vanish everywhere inside the segment; in vacuum only the shear condition remains. The
values of `r` and `p` at the endpoints are their continuous extensions, so a vertex may sit there.
The cut is positive inside, `det G > 0`: it is nondegenerate (`det_gram_ne_zero`) and equal to
`(det M)²` against the orthonormal screen of `o` (`PseudoInnerProductSpace.det_gram_nonneg`). -/
lemma clock_comparison_arealRadius (hab : a ≤ b) (hm : cov.IsPseudoMetricCompatible)
    (e : ι → Π x : M, TangentSpace I x)
    (c o : ∀ t : ℝ, Basis (Option (Option ι)) ℝ (TangentSpace I (γ t)))
    (hfields : ∀ t ∈ Ioo a b, CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), pseudoInner ℝ (X y) (X y) = 0))
    (hcut : ∀ t ∈ Ioo a b, (c t) none = X (γ t) ∧
      (∀ v, (c t).repr v (some none) = -pseudoInner ℝ (X (γ t)) v) ∧
      ∀ i, (c t) (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0)
    (hframe : ∀ t ∈ Ioo a b, (o t) none = X (γ t) ∧
      (∀ v, (o t).repr v (some none) = -pseudoInner ℝ (X (γ t)) v) ∧
      ∀ i v, (o t).repr v (some (some i)) = pseudoInner ℝ ((o t) (some (some i))) v)
    (htwist : ∀ t ∈ Ioo a b, ∀ i j : ι,
      pseudoInner ℝ (o t (some (some i))) (cov X (γ t) (o t (some (some j)))) =
      pseudoInner ℝ (o t (some (some j))) (cov X (γ t) (o t (some (some i)))))
    (hRic : ∀ t ∈ Ioo a b, 0 ≤ cov.ricci (γ t) (X (γ t)) (X (γ t))) :
    let σ := fun t ↦ Matrix.traceFreePart (Matrix.screenBlock
      (LinearMap.toMatrix (o t) (o t) (cov X (γ t)).toLinearMap))
    ∀ r p : ℝ → ℝ, (∀ t ∈ Ioo a b, r t = arealRadius e (γ t)) → ContinuousOn r (Icc a b) →
      ContinuousOn p (Icc a b) → (∀ t ∈ Ioo a b, p t = deriv r t) →
      r b - r a ≤ p a * (b - a) ∧ (r b - r a = p a * (b - a) ↔
        ∀ t ∈ Ioo a b, σ t = 0 ∧ cov.ricci (γ t) (X (γ t)) (X (γ t)) = 0) := by
  intro σ r p hr hrc hpc hp
  let θ := cov.divergence X ∘ γ
  let q := fun t ↦ ((σ t) ^ 2).trace + cov.ricci (γ t) (X (γ t)) (X (γ t))
  have hrev (t : ℝ) (ht : t ∈ Ioo a b) : (fun s ↦ arealRadius e (γ s)) =ᶠ[𝓝 t] r := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hr s hs).symm
  have hρ (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt r (r t * θ t / Fintype.card ι) t := by
    rw [hr t ht]
    exact (hasDerivAt_arealRadius hm e (c t) (hfields t ht) (hcut t ht)).congr_of_eventuallyEq
      (hrev t ht).symm
  have hσ (t : ℝ) (ht : t ∈ Ioo a b) :
      0 ≤ ((σ t) ^ 2).trace ∧ (((σ t) ^ 2).trace = 0 ↔ σ t = 0) := by
    apply Matrix.IsSymm.traceFreePart_sq_nonneg_eq_zero_iff
    ext i j
    simp only [Matrix.transpose_apply, Matrix.screenBlock, Matrix.submatrix_apply,
      LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, (hframe t ht).2.2]
    exact htwist t ht j i
  have heq (t : ℝ) (ht : t ∈ Ioo a b) : p t = r t * θ t / Fintype.card ι :=
    (hp t ht).trans (hρ t ht).deriv
  have ha (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt p (-r t * (2 * q t / Fintype.card ι) / 2) t := by
    refine ((hasDerivAt_arealRadius_velocity hm e (c t) (o t) (hfields t ht) (hcut t ht)
      ⟨(hframe t ht).1, (hframe t ht).2.1⟩).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      rw [heq u hu, hr u hu]
      rfl
    · rw [hr t ht]
      ring
  have hpos (t : ℝ) (ht : t ∈ Ioo a b) : 0 < (Matrix.of fun i j ↦ pseudoInner ℝ
      (e i (γ t)) (e j (γ t))).det := by
    obtain ⟨hl, hnormal, hE⟩ := hcut t ht
    obtain ⟨hol, hon, hos⟩ := hframe t ht
    refine lt_of_le_of_ne ?_ (det_gram_ne_zero e (c t) hl hnormal fun i ↦ (hE i).1).symm
    have hw (i : ι) : pseudoInner ℝ ((o t) none) (e i (γ t)) = 0 := by
      have h := hnormal ((c t) (some (some i)))
      simp only [Basis.repr_self, Finsupp.single_apply, Option.some.injEq, reduceCtorEq,
        ↓reduceIte] at h
      rw [hol, ← (hE i).1]
      linarith
    exact PseudoInnerProductSpace.det_gram_nonneg (o t) (fun v ↦ by rw [hol]; exact hon v) hos hw
  have hrpos (t : ℝ) (ht : t ∈ Ioo a b) : 0 < r t := by
    rw [hr t ht]
    exact Real.rpow_pos_of_pos (hpos t ht) _
  have hq (t : ℝ) (ht : t ∈ Ioo a b) : 0 ≤ 2 * q t / Fintype.card ι :=
    div_nonneg (mul_nonneg zero_le_two (add_nonneg (hσ t ht).1 (hRic t ht))) (Nat.cast_nonneg _)
  have h := sub_le_mul_sub_and_eq_iff_of_hasDerivAt hab hrc hpc
    (fun t ht ↦ (hρ t ht).congr_deriv (heq t ht).symm) ha hrpos hq
  refine ⟨h.1, h.2.trans ?_⟩
  rcases eq_or_ne (Fintype.card ι) 0 with hι | hι
  · -- an empty cut: `σ` is an empty matrix and `θ = 0`, so Raychaudhuri gives `Ric(X, X) = 0`
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    have hθ0 (s : ℝ) (hs : s ∈ Ioo a b) : cov.divergence X (γ s) = 0 := by
      obtain ⟨hx, -, -, htor, hg, hn⟩ := hfields s hs
      rw [(cov.raychaudhuri_null hm htor hx hg hn (o s) (hframe s hs).1 (hframe s hs).2.1).1]
      simp [Matrix.trace]
    refine ⟨fun _ t ht ↦ ⟨Subsingleton.elim _ _, ?_⟩, fun _ t _ ↦ by simp⟩
    obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := hfields t ht
    have h0 : HasDerivAt (cov.divergence X ∘ γ) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hθ0 s hs)
    have h1 := (hasDerivAt_expansion (cov := cov) hx hγ hv).unique h0
    rw [(cov.raychaudhuri_null hm htor hx hg hn (o t) (hframe t ht).1 (hframe t ht).2.1).2,
      hθ0 t ht] at h1
    simpa [Matrix.trace] using h1
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hι
    apply forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
    rw [div_eq_zero_iff, or_iff_left hn, mul_eq_zero, or_iff_right two_ne_zero,
      show q t = _ from rfl, add_eq_zero_iff_of_nonneg (hσ t ht).1 (hRic t ht), (hσ t ht).2]

/-!
## B. Dimension four
-/

/-- Area transport of the areal radius in dimension four: for two Lie-transported connecting
fields of an affine null geodesic congruence, `ρ = (det G)^{1/4}` satisfies `ρ' = ρ θ / 2` along
the generator. It is `hasDerivAt_arealRadius` where `det G > 0`; where `det G < 0` both sides
vanish (`√` of a negative number is `0`). -/
lemma hasDerivAt_cutRadius (hm : cov.IsPseudoMetricCompatible) {t : ℝ}
    (e : Fin 2 → Π x : M, TangentSpace I x)
    (c : Basis (Option (Option (Fin 2))) ℝ (TangentSpace I (γ t)))
    (hfields : CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), pseudoInner ℝ (X y) (X y) = 0))
    (hcut : c none = X (γ t) ∧ (∀ v, c.repr v (some none) = -pseudoInner ℝ (X (γ t)) v) ∧
      ∀ i, c (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0) :
    HasDerivAt (fun s ↦ √(√((Matrix.of fun i j ↦ pseudoInner ℝ (e i (γ s)) (e j (γ s))).det)))
      (√(√((Matrix.of fun i j ↦ pseudoInner ℝ
          (e i (γ t)) (e j (γ t))).det)) * cov.divergence X (γ t) / 2) t := by
  have h0 := det_gram_ne_zero e c hcut.1 hcut.2.1 fun i ↦ (hcut.2.2 i).1
  have hD : ContinuousAt (fun s ↦ (Matrix.of fun i j ↦ pseudoInner ℝ
      (e i (γ s)) (e j (γ s))).det) t := by
    obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := hfields
    exact (cov.hasDerivAt_det_gram hm htor hx hg hn hγ hv e (fun i ↦ (hcut.2.2 i).2.1)
      (fun i ↦ (hcut.2.2 i).2.2) c hcut.1 hcut.2.1 fun i ↦ (hcut.2.2 i).1).continuousAt
  rcases h0.lt_or_gt with hneg | hpos
  · rw [Real.sqrt_eq_zero'.mpr hneg.le, Real.sqrt_zero, zero_mul, zero_div]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hD.eventually (gt_mem_nhds hneg)] with s hs
    rw [Real.sqrt_eq_zero'.mpr hs.le, Real.sqrt_zero]
  · have h := hasDerivAt_arealRadius hm e c hfields hcut
    rw [arealRadius_eq_sqrt_sqrt (Fintype.card_fin 2) hpos.le, Fintype.card_fin,
      Nat.cast_ofNat] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hD.eventually (lt_mem_nhds hpos)] with s hs
    exact (arealRadius_eq_sqrt_sqrt (Fintype.card_fin 2) hs.le).symm

/-- **The per-ray Jacobi equation** in dimension four, `(ρ θ / 2)' = -ρ (tr σ² + Ric(X, X)) / 2`,
with `σ` the trace-free screen block of the optical matrix in any frame `o` adapted to the
generator: `hasDerivAt_arealRadius_velocity` for `ι = Fin 2`, where `det G > 0`, and `0 = 0` where
`det G < 0`. With `hasDerivAt_cutRadius` this is the equation `ρ'' = -ρ (tr σ² + Ric(X, X)) / 2`
of each ray. -/
lemma hasDerivAt_cutRadius_velocity (hm : cov.IsPseudoMetricCompatible) {t : ℝ}
    (e : Fin 2 → Π x : M, TangentSpace I x)
    (c o : Basis (Option (Option (Fin 2))) ℝ (TangentSpace I (γ t)))
    (hfields : CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), pseudoInner ℝ (X y) (X y) = 0))
    (hcut : c none = X (γ t) ∧ (∀ v, c.repr v (some none) = -pseudoInner ℝ (X (γ t)) v) ∧
      ∀ i, c (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0)
    (hframe : o none = X (γ t) ∧ ∀ v, o.repr v (some none) = -pseudoInner ℝ (X (γ t)) v) :
    let σ := Matrix.traceFreePart (Matrix.screenBlock
      (LinearMap.toMatrix o o (cov X (γ t)).toLinearMap))
    HasDerivAt (fun s ↦ √(√((Matrix.of fun i j ↦ pseudoInner ℝ
        (e i (γ s)) (e j (γ s))).det)) * cov.divergence X (γ s) / 2)
      (-√(√((Matrix.of fun i j ↦ pseudoInner ℝ (e i (γ t)) (e j (γ t))).det)) *
        ((σ ^ 2).trace + cov.ricci (γ t) (X (γ t)) (X (γ t))) / 2) t := by
  intro σ
  have h0 := det_gram_ne_zero e c hcut.1 hcut.2.1 fun i ↦ (hcut.2.2 i).1
  have hD : ContinuousAt (fun s ↦ (Matrix.of fun i j ↦ pseudoInner ℝ
      (e i (γ s)) (e j (γ s))).det) t := by
    obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := hfields
    exact (cov.hasDerivAt_det_gram hm htor hx hg hn hγ hv e (fun i ↦ (hcut.2.2 i).2.1)
      (fun i ↦ (hcut.2.2 i).2.2) c hcut.1 hcut.2.1 fun i ↦ (hcut.2.2 i).1).continuousAt
  rcases h0.lt_or_gt with hneg | hpos
  · rw [Real.sqrt_eq_zero'.mpr hneg.le, Real.sqrt_zero, neg_zero, zero_mul, zero_div]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hD.eventually (gt_mem_nhds hneg)] with s hs
    rw [Real.sqrt_eq_zero'.mpr hs.le, Real.sqrt_zero, zero_mul, zero_div]
  · have h := hasDerivAt_arealRadius_velocity hm e c o hfields hcut hframe
    simp only [arealRadius_eq_sqrt_sqrt (Fintype.card_fin 2) hpos.le, Fintype.card_fin,
      Nat.cast_ofNat] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hD.eventually (lt_mem_nhds hpos)] with s hs
    rw [arealRadius_eq_sqrt_sqrt (Fintype.card_fin 2) hs.le]

/-- Normalized affine travel time to a cut in dimension four: `clock_comparison_arealRadius`
for `ι = Fin 2` and `r = √√det G`. With `ρ(a) = ε ρ(b)` the LHS is `(1-ε)ρ(b)`. Under null
convergence equality requires vanishing shear and null Ricci curvature everywhere inside the
segment. In vacuum only the shear condition remains. The initial slope can be prescribed by its
continuous extension at a vertex. -/
lemma clock_comparison_of_null_congruence (hab : a ≤ b) (hm : cov.IsPseudoMetricCompatible)
    (e : Fin 2 → Π x : M, TangentSpace I x)
    (c o : ∀ t : ℝ, Basis (Option (Option (Fin 2))) ℝ (TangentSpace I (γ t)))
    (hfields : ∀ t ∈ Ioo a b, CMDiffAt 2 (T% X) (γ t) ∧
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ (velocity I γ t).2 = X (γ t) ∧
      cov.torsion (γ t) = 0 ∧ (∀ᶠ y in 𝓝 (γ t), cov X y (X y) = 0) ∧
      (∀ᶠ y in 𝓝 (γ t), pseudoInner ℝ (X y) (X y) = 0))
    (hcut : ∀ t ∈ Ioo a b, (c t) none = X (γ t) ∧
      (∀ v, (c t).repr v (some none) = -pseudoInner ℝ (X (γ t)) v) ∧
      ∀ i, (c t) (some (some i)) = e i (γ t) ∧ MDiffAt (T% (e i)) (γ t) ∧
        VectorField.mlieBracket I X (e i) (γ t) = 0)
    (hframe : ∀ t ∈ Ioo a b, (o t) none = X (γ t) ∧
      (∀ v, (o t).repr v (some none) = -pseudoInner ℝ (X (γ t)) v) ∧
      ∀ i v, (o t).repr v (some (some i)) = pseudoInner ℝ ((o t) (some (some i))) v)
    (htwist : ∀ t ∈ Ioo a b, ∀ i j : Fin 2,
      pseudoInner ℝ (o t (some (some i))) (cov X (γ t) (o t (some (some j)))) =
      pseudoInner ℝ (o t (some (some j))) (cov X (γ t) (o t (some (some i)))))
    (hRic : ∀ t ∈ Ioo a b, 0 ≤ cov.ricci (γ t) (X (γ t)) (X (γ t))) :
    let ρ := fun t ↦ √(√((Matrix.of fun i j ↦ pseudoInner ℝ (e i (γ t)) (e j (γ t))).det))
    let σ := fun t ↦ Matrix.traceFreePart (Matrix.screenBlock
      (LinearMap.toMatrix (o t) (o t) (cov X (γ t)).toLinearMap))
    ∀ p : ℝ → ℝ, ContinuousOn ρ (Icc a b) → ContinuousOn p (Icc a b) →
      (∀ t ∈ Ioo a b, p t = deriv ρ t) →
      ρ b - ρ a ≤ p a * (b - a) ∧ (ρ b - ρ a = p a * (b - a) ↔
        ∀ t ∈ Ioo a b, σ t = 0 ∧ cov.ricci (γ t) (X (γ t)) (X (γ t)) = 0) := by
  intro ρ σ p hρc hpc hp
  refine clock_comparison_arealRadius hab hm e c o hfields hcut hframe htwist hRic ρ p
    (fun t ht ↦ ?_) hρc hpc hp
  obtain ⟨-, hnormal, hE⟩ := hcut t ht
  obtain ⟨hol, hon, hos⟩ := hframe t ht
  have hw (i : Fin 2) : pseudoInner ℝ ((o t) none) (e i (γ t)) = 0 := by
    have h := hnormal ((c t) (some (some i)))
    simp only [Basis.repr_self, Finsupp.single_apply, Option.some.injEq, reduceCtorEq,
      ↓reduceIte] at h
    rw [hol, ← (hE i).1]
    linarith
  exact (arealRadius_eq_sqrt_sqrt (Fintype.card_fin 2)
    (PseudoInnerProductSpace.det_gram_nonneg (o t) (fun v ↦ by rw [hol]; exact hon v) hos hw)).symm

end CovariantDerivative
