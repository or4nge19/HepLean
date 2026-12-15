/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeOrientation

/-!
# Lipschitz metrics are causally plain

The cone structure of a time orientation of a Lorentzian metric whose components are Lipschitz
near the centre of every chart has no causal bubbles: the end of every causal curve is a limit of
the chronological future of its start, and dually
(`PseudoRiemannian.TimeOrientation.isCausallyPlain_coneStructure_of_locallyLipschitz`). Push-up,
O'Neill's Lemma 14.6 and the horismos theorems of `Causality/PushUp.lean` then hold for these
metrics, in particular for every `C¹` metric (`TimeOrientation.isCausallyPlain_coneStructure`).

## i. Overview

The proof is the relaxation argument of Chruściel–Grant (Lemma 1.15) and Minguzzi (Theorem 2.6),
made quantitative in one chart (`eventually_rel_add_smul_of_lipschitzOnWith`). A causal curve `z`
in the chart is pushed to `w = z + δ e`, where `e` is a timelike coordinate vector and
`δ(t) = ε (exp (L t) - 1)`. The Lipschitz constant of the metric costs `K δ ‖ż‖²` in `g(ẇ, ẇ)`; the
rate `L` makes `δ̇ = L (δ + ε)` pay for it, so `ẇ` is timelike with a margin, uniformly at almost
every time. On a short parameter interval the velocities stay in one closed convex set of
timelike vectors (the reversed triangle inequality), so the chord does
(`Convex.inv_sub_smul_sub_mem_of_ae_hasDerivAt`), and a straight chart segment along the chord is
a timelike curve (`ConeStructure.chronoLT_of_forall_mem_segment`). The polygon through the points
of `w` reaches `z 1 + ε' e`, which tends to `z 1` with `ε' → 0`.

The Lipschitz hypothesis is the regularity of the theorem: for every Hölder exponent below one,
continuous metrics have bubbles (Chruściel–Grant, Theorem 1.20 (i)). Boundarylessness is used to
push the curve in the direction `e` inside the chart: on the half-plane `t ≥ x` of Minkowski space
the boundary is a null line, a causal segment along it ends at a point with empty chronological
past, and the past half of plainness fails.

## ii. Key results

* `Convex.inv_sub_smul_sub_mem_of_ae_hasDerivAt`: the mean velocity of a Lipschitz curve whose
  derivative lies almost everywhere in a closed convex set lies in that set.
* `PseudoInnerProductSpace.convex_setOf_le_pseudoInner_self`: in a Lorentzian space the future
  vectors with `⟪v, v⟫ ≥ μ ≥ 0` form a convex set.
* `ConeStructure.chronoLT_of_forall_mem_segment`: a chart segment whose direction is timelike at
  each of its points joins its ends by `≪`.
* `PseudoRiemannian.isContMDiffPseudoRiemannianBundle_zero_of_continuousWithinAt`: a metric whose
  components are continuous at the centre of every chart is continuous.
* `eventually_rel_add_smul_of_lipschitzOnWith`: the relaxation estimate in a normed space.
* `PseudoRiemannian.TimeOrientation.isCausallyPlain_coneStructure_of_locallyLipschitz`,
  `PseudoRiemannian.TimeOrientation.isCausallyPlain_coneStructure`: Lipschitz and `C¹` metrics
  are causally plain (Chruściel–Grant, Corollary 1.17 and Theorem 1.20 (ii)).

The hypothesis is Lipschitz continuity of the components near the centre of the chart at each
point, for a `C¹` atlas, in any dimension and for a model with corners; the conclusion is
endpoint approximation (`ConeStructure.IsCausallyPlain`).

## iii. Table of contents

- A. Mean velocities and the Lorentzian convex sets
- B. Lipschitz fields of bilinear forms
- C. Chart segments
- D. Curves read in a chart
- E. The metric
- F. Lipschitz metrics are causally plain

## iv. References

* P. T. Chruściel, J. D. E. Grant, *On Lorentzian causality with continuous metrics*, Classical
  Quantum Gravity 29 (2012), arXiv:1111.0400, Lemma 1.15, Definition 1.16, Corollary 1.17 and
  Theorem 1.20, pp. 14–17.
* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) 1930001, arXiv:1709.06494, Theorems 2.6 and 2.8, pp. 23–25.
-/

@[expose] public section

open Set Filter MeasureTheory Metric PseudoInnerProductSpace Manifold
open scoped Topology Manifold NNReal ContDiff

/-!
## A. Mean velocities and the Lorentzian convex sets
-/

/-- **The mean velocity of a Lipschitz curve lies in the closed convex hull of its velocities.**
If the derivative of a Lipschitz curve lies in a closed convex set `K` at almost every time of
`[a, b]`, then `(f b - f a) / (b - a) ∈ K`. -/
lemma Convex.inv_sub_smul_sub_mem_of_ae_hasDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Set F} (hK : Convex ℝ K) (hKc : IsClosed K) {f f' : ℝ → F}
    {a b : ℝ} {L : ℝ≥0} (hab : a < b) (hf : LipschitzOnWith L f (Icc a b))
    (hf' : ∀ᵐ t ∂(volume.restrict (Icc a b)), HasDerivAt f (f' t) t ∧ f' t ∈ K) :
    (b - a)⁻¹ • (f b - f a) ∈ K := by
  by_contra hnot
  obtain ⟨ℓ, u, hℓu, hℓK⟩ := geometric_hahn_banach_point_closed hK hKc hnot
  have hac : AbsolutelyContinuousOnInterval (ℓ ∘ f) a b := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := ‖ℓ‖₊ * L) ?_
    rw [uIcc_of_le hab.le]
    exact ℓ.lipschitzWith.comp_lipschitzOnWith hf
  have hle := intervalIntegral.integral_mono_ae_restrict hab.le intervalIntegrable_const
    hac.intervalIntegrable_deriv (f := fun _ ↦ u) <| by
      filter_upwards [hf'] with t ht
      rw [(ℓ.hasFDerivAt.comp_hasDerivAt t ht.1).deriv]
      exact (hℓK _ ht.2).le
  rw [intervalIntegral.integral_const, hac.integral_deriv_eq_sub, smul_eq_mul] at hle
  simp only [Function.comp_apply] at hle
  rw [map_smul, map_sub, smul_eq_mul, inv_mul_lt_iff₀ (sub_pos.2 hab)] at hℓu
  linarith

/-- In a Lorentzian space the future vectors with `⟪v, v⟫ ≥ μ ≥ 0` form a convex set: two of
them pair to at least `μ` (the reversed Cauchy–Schwarz inequality). -/
lemma PseudoInnerProductSpace.convex_setOf_le_pseudoInner_self {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [PseudoInnerProductSpace ℝ V] (hV : coindex V = 1) {t : V}
    (ht : IsTimelike t) {μ : ℝ} (hμ : 0 ≤ μ) :
    Convex ℝ {v : V | μ ≤ pseudoInner ℝ v v ∧ 0 < pseudoInner ℝ v t} := by
  intro v hv w hw a b ha hb hab
  have hc : ∀ {u : V}, μ ≤ pseudoInner ℝ u u ∧ 0 < pseudoInner ℝ u t → IsFutureCausal t u :=
    fun {u} hu ↦ ⟨⟨hμ.trans hu.1, fun h ↦ by simp [h] at hu⟩, hu.2⟩
  have hvw : μ ≤ pseudoInner ℝ v w :=
    calc μ = √μ * √μ := (Real.mul_self_sqrt hμ).symm
      _ ≤ √(pseudoInner ℝ v v) * √(pseudoInner ℝ w w) :=
          mul_le_mul (Real.sqrt_le_sqrt hv.1) (Real.sqrt_le_sqrt hw.1) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ ≤ pseudoInner ℝ v w := (hc hv).sqrt_mul_sqrt_le_inner hV ht (hc hw)
  have hμ' : a ^ 2 * μ + 2 * a * b * μ + b ^ 2 * μ = μ := by
    have h : a ^ 2 * μ + 2 * a * b * μ + b ^ 2 * μ = (a + b) ^ 2 * μ := by ring
    rw [h, hab, one_pow, one_mul]
  have hm : a * min (pseudoInner ℝ v t) (pseudoInner ℝ w t) +
      b * min (pseudoInner ℝ v t) (pseudoInner ℝ w t) =
      min (pseudoInner ℝ v t) (pseudoInner ℝ w t) := by
    rw [← add_mul, hab, one_mul]
  have hwv : μ ≤ pseudoInner ℝ w v := by rwa [real_pseudoInner_comm]
  simp only [mem_ofPred_eq, pseudoInner_add_left, pseudoInner_add_right,
    real_pseudoInner_smul_left, pseudoInner_smul_right]
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 hv.1),
      mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hvw),
      mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hwv),
      mul_nonneg (sq_nonneg b) (sub_nonneg.2 hw.1)]
  · nlinarith [mul_nonneg ha (sub_nonneg.2 (min_le_left (pseudoInner ℝ v t) (pseudoInner ℝ w t))),
      mul_nonneg hb (sub_nonneg.2 (min_le_right (pseudoInner ℝ v t) (pseudoInner ℝ w t))),
      lt_min hv.2 hw.2]

/-!
## B. Lipschitz fields of bilinear forms
-/

section Relaxation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `K`-Lipschitz field of bilinear forms moves each value by at most
`K ‖p - q‖ ‖a‖ ‖b‖`. -/
lemma LipschitzOnWith.abs_apply_apply_sub_le {G : E → E →L[ℝ] E →L[ℝ] ℝ} {K : ℝ≥0}
    {s : Set E} (hG : LipschitzOnWith K G s) {p q : E} (hp : p ∈ s) (hq : q ∈ s) (a b : E) :
    |G p a b - G q a b| ≤ K * ‖p - q‖ * ‖a‖ * ‖b‖ := by
  have h₁ : ‖G p - G q‖ ≤ K * ‖p - q‖ := by
    simpa [dist_eq_norm] using hG.dist_le_mul p hp q hq
  calc |G p a b - G q a b| = ‖(G p - G q) a b‖ := by
        rw [sub_apply, sub_apply, Real.norm_eq_abs]
    _ ≤ ‖G p - G q‖ * ‖a‖ * ‖b‖ := (G p - G q).le_opNorm₂ a b
    _ ≤ K * ‖p - q‖ * ‖a‖ * ‖b‖ := by gcongr

/-- **The margin of the exponential push.** At `p = q + d • e₀`, a velocity `a` causal at `q`,
with `c ‖a‖ ≤ G_{z₀} a e₀`, pushed by `d' • e₀` with `d' ≥ L d` and `d' ≥ L ε`, satisfies
`G_p ≥ c₀ (L ε)²` and `G_p (·, e₀) ≥ c₀ L ε`, provided `‖a‖ ≤ S`, `K ‖e₀‖ S ≤ c L` and
`K r ‖e₀‖ ≤ c / 2`; the bounds are strict margins when `L ε > 0`. -/
lemma le_apply_add_smul_of_lipschitzOnWith {G : E → E →L[ℝ] E →L[ℝ] ℝ} {z₀ e₀ p q a : E}
    {r c c₀ S L ε d d' : ℝ} {K : ℝ≥0} (hG : LipschitzOnWith K G (closedBall z₀ r))
    (hKr : K * r * ‖e₀‖ ≤ c / 2) (hLc : K * ‖e₀‖ * S ≤ c * L) (hp : p ∈ closedBall z₀ r)
    (hq : q ∈ closedBall z₀ r) (hpq : p = q + d • e₀) (hd : 0 ≤ d)
    (hsymm : G p e₀ a = G p a e₀) (he₀ : c₀ ≤ G p e₀ e₀) (hc : 0 < c) (hc₀ : 0 < c₀)
    (ha : ‖a‖ ≤ S) (haa : 0 ≤ G q a a) (hac : c * ‖a‖ ≤ G z₀ a e₀) (hd'₁ : L * d ≤ d')
    (hd'₂ : L * ε ≤ d') (hLε : 0 ≤ L * ε) :
    c₀ * (L * ε) ^ 2 ≤ G p (a + d' • e₀) (a + d' • e₀) ∧ c₀ * (L * ε) ≤ G p (a + d' • e₀) e₀ := by
  have hr : 0 ≤ r := dist_nonneg.trans hq
  have hz₀ : z₀ ∈ closedBall z₀ r := mem_closedBall_self hr
  have hd' : 0 ≤ d' := hLε.trans hd'₂
  have hpq' : ‖p - q‖ = d * ‖e₀‖ := by
    rw [hpq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
  have hpz : ‖p - z₀‖ ≤ r := by rw [← dist_eq_norm]; exact hp
  have h₁ : -(K * (d * ‖e₀‖) * ‖a‖ * ‖a‖) ≤ G p a a := by
    have h := hG.abs_apply_apply_sub_le hp hq a a
    rw [hpq'] at h
    linarith [neg_abs_le (G p a a - G q a a)]
  have h₂ : c / 2 * ‖a‖ ≤ G p a e₀ := by
    have h := hG.abs_apply_apply_sub_le hp hz₀ a e₀
    have hK : K * ‖p - z₀‖ * ‖a‖ * ‖e₀‖ ≤ c / 2 * ‖a‖ := by
      calc K * ‖p - z₀‖ * ‖a‖ * ‖e₀‖ ≤ K * r * ‖a‖ * ‖e₀‖ := by gcongr
        _ = K * r * ‖e₀‖ * ‖a‖ := by ring
        _ ≤ c / 2 * ‖a‖ := by gcongr
    linarith [neg_abs_le (G p a e₀ - G z₀ a e₀)]
  have hk : K * (d * ‖e₀‖) * ‖a‖ * ‖a‖ ≤ c * d' * ‖a‖ := by
    calc K * (d * ‖e₀‖) * ‖a‖ * ‖a‖ ≤ K * (d * ‖e₀‖) * S * ‖a‖ := by gcongr
      _ = d * (K * ‖e₀‖ * S) * ‖a‖ := by ring
      _ ≤ d * (c * L) * ‖a‖ := by gcongr
      _ = c * (L * d) * ‖a‖ := by ring
      _ ≤ c * d' * ‖a‖ := by gcongr
  have hexp : G p (a + d' • e₀) (a + d' • e₀) =
      G p a a + 2 * d' * G p a e₀ + d' ^ 2 * G p e₀ e₀ := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hsymm]
    ring
  have hexp' : G p (a + d' • e₀) e₀ = G p a e₀ + d' * G p e₀ e₀ := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hexp]
    have hc2 := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ 2 * d')
    have hc3 := mul_le_mul_of_nonneg_left he₀ (by positivity : (0 : ℝ) ≤ d' ^ 2)
    have hc5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLε hd'₂ 2) hc₀.le
    linarith
  · rw [hexp']
    have hz2 : 0 ≤ G p a e₀ := le_trans (by positivity) h₂
    have hc3 := mul_le_mul_of_nonneg_left he₀ hd'
    have hc4 := mul_le_mul_of_nonneg_left hd'₂ hc₀.le
    linarith

/-- **The chord of a uniformly timelike Lipschitz curve is timelike.** If on `[t, t']` a
`Sw`-Lipschitz curve in `B(z₀, r)` has almost everywhere a velocity of norm at most `Sw` with
`G ẇ ẇ ≥ m` and `G ẇ e₀ ≥ m'`, and `t' - t ≤ η` is small against the Lipschitz constant `K` of
`G`, then along the whole chord its direction `w t' - w t` is `G`-timelike with `G (·) e₀ > 0`. -/
lemma forall_mem_segment_of_ae_hasDerivAt {G : E → E →L[ℝ] E →L[ℝ] ℝ} {z₀ e₀ : E}
    {r m m' η : ℝ} {K Sw : ℝ≥0} (hG : LipschitzOnWith K G (closedBall z₀ r))
    (hconv : ∀ p ∈ closedBall z₀ r, ∀ μ, 0 ≤ μ → Convex ℝ {a | μ ≤ G p a a ∧ 0 < G p a e₀})
    (hm : 0 < m) (hm' : 0 < m') (hη₁ : K * Sw ^ 3 * η ≤ m / 4)
    (hη₂ : K * Sw ^ 2 * ‖e₀‖ * η ≤ m' / 4) {w w' : ℝ → E} {t t' : ℝ} (htt' : t < t')
    (hη : t' - t ≤ η) (hw : LipschitzOnWith Sw w (Icc t t'))
    (hwB : MapsTo w (Icc t t') (closedBall z₀ r))
    (hpoint : ∀ᵐ s ∂(volume.restrict (Icc t t')), HasDerivAt w (w' s) s ∧ ‖w' s‖ ≤ Sw ∧
      m ≤ G (w s) (w' s) (w' s) ∧ m' ≤ G (w s) (w' s) e₀) :
    ∀ s ∈ Icc (0 : ℝ) 1, w t + s • (w t' - w t) ∈ closedBall z₀ r ∧
      0 < G (w t + s • (w t' - w t)) (w t' - w t) (w t' - w t) ∧
        0 < G (w t + s • (w t' - w t)) (w t' - w t) e₀ := by
  have hh : 0 < t' - t := sub_pos.2 htt'
  have hη0 : 0 ≤ η := by linarith
  have ht : t ∈ Icc t t' := ⟨le_rfl, htt'.le⟩
  have ht' : t' ∈ Icc t t' := ⟨htt'.le, le_rfl⟩
  have hp₀ := hwB ht
  have hdist : ∀ s ∈ Icc t t', ‖w s - w t‖ ≤ Sw * η := fun s hs ↦ by
    have h₁ := hw.dist_le_mul s hs t ht
    rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])] at h₁
    calc ‖w s - w t‖ ≤ Sw * (s - t) := h₁
      _ ≤ Sw * η := by gcongr; linarith [hs.2]
  have hKconv : Convex ℝ {a | 3 * m / 4 ≤ G (w t) a a ∧ 3 * m' / 4 ≤ G (w t) a e₀} := by
    have hKeq : {a | 3 * m / 4 ≤ G (w t) a a ∧ 3 * m' / 4 ≤ G (w t) a e₀} =
        {a | 3 * m / 4 ≤ G (w t) a a ∧ 0 < G (w t) a e₀} ∩ {a | 3 * m' / 4 ≤ G (w t) a e₀} := by
      ext a
      exact ⟨fun ha ↦ ⟨⟨ha.1, by linarith [ha.2]⟩, ha.2⟩, fun ha ↦ ⟨ha.1.1, ha.2⟩⟩
    rw [hKeq]
    refine (hconv (w t) hp₀ _ (by positivity)).inter ?_
    intro a ha b hb s u hs hu hsu
    simp only [mem_ofPred_eq, map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at ha hb ⊢
    have h₁ := mul_le_mul_of_nonneg_left ha hs
    have h₂ := mul_le_mul_of_nonneg_left hb hu
    have h₃ : s * (3 * m' / 4) + u * (3 * m' / 4) = 3 * m' / 4 := by
      rw [← add_mul, hsu, one_mul]
    linarith
  have hKclosed : IsClosed {a | 3 * m / 4 ≤ G (w t) a a ∧ 3 * m' / 4 ≤ G (w t) a e₀} := by
    have h₁ : IsClosed {a | 3 * m / 4 ≤ G (w t) a a} := isClosed_le continuous_const (by fun_prop)
    have h₂ : IsClosed {a | 3 * m' / 4 ≤ G (w t) a e₀} := isClosed_le continuous_const (by fun_prop)
    exact h₁.inter h₂
  have hmean := hKconv.inv_sub_smul_sub_mem_of_ae_hasDerivAt hKclosed htt' hw <| by
    filter_upwards [hpoint, ae_restrict_mem measurableSet_Icc] with s ⟨hd, hn, hm₁, hm₂⟩ hs
    refine ⟨hd, ?_, ?_⟩
    · have h₁ := hG.abs_apply_apply_sub_le hp₀ (hwB hs) (w' s) (w' s)
      have h₂ : K * ‖w t - w s‖ * ‖w' s‖ * ‖w' s‖ ≤ m / 4 := by
        calc K * ‖w t - w s‖ * ‖w' s‖ * ‖w' s‖ ≤ K * (Sw * η) * Sw * Sw := by
              have := hdist s hs
              rw [norm_sub_rev]
              gcongr
          _ = K * Sw ^ 3 * η := by ring
          _ ≤ m / 4 := hη₁
      linarith [neg_abs_le (G (w t) (w' s) (w' s) - G (w s) (w' s) (w' s))]
    · have h₁ := hG.abs_apply_apply_sub_le hp₀ (hwB hs) (w' s) e₀
      have h₂ : K * ‖w t - w s‖ * ‖w' s‖ * ‖e₀‖ ≤ m' / 4 := by
        calc K * ‖w t - w s‖ * ‖w' s‖ * ‖e₀‖ ≤ K * (Sw * η) * Sw * ‖e₀‖ := by
              have := hdist s hs
              rw [norm_sub_rev]
              gcongr
          _ = K * Sw ^ 2 * ‖e₀‖ * η := by ring
          _ ≤ m' / 4 := hη₂
      linarith [neg_abs_le (G (w t) (w' s) e₀ - G (w s) (w' s) e₀)]
  obtain ⟨u, hudef⟩ : ∃ u : E, u = (t' - t)⁻¹ • (w t' - w t) := ⟨_, rfl⟩
  rw [← hudef] at hmean
  have hdu : w t' - w t = (t' - t) • u := by rw [hudef, smul_inv_smul₀ hh.ne']
  have hu : ‖u‖ ≤ Sw := by
    have h₁ := hw.dist_le_mul t' ht' t ht
    rw [dist_eq_norm, Real.dist_eq, abs_of_pos hh] at h₁
    rw [hudef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hh, inv_mul_le_iff₀ hh]
    linarith
  intro s hs
  have hps : w t + s • (w t' - w t) ∈ closedBall z₀ r :=
    (convex_closedBall z₀ r).add_smul_sub_mem hp₀ (hwB ht') hs
  have hpd : ‖w t + s • (w t' - w t) - w t‖ ≤ Sw * η := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖w t' - w t‖ ≤ 1 * ‖w t' - w t‖ := by gcongr; exact hs.2
      _ = ‖w t' - w t‖ := one_mul _
      _ ≤ Sw * η := hdist t' ht'
  refine ⟨hps, ?_, ?_⟩
  · have h₁ := hG.abs_apply_apply_sub_le hps hp₀ u u
    have h₂ : K * ‖w t + s • (w t' - w t) - w t‖ * ‖u‖ * ‖u‖ ≤ m / 4 := by
      calc K * ‖w t + s • (w t' - w t) - w t‖ * ‖u‖ * ‖u‖ ≤ K * (Sw * η) * Sw * Sw := by
            gcongr
        _ = K * Sw ^ 3 * η := by ring
        _ ≤ m / 4 := hη₁
    have h₃ : 0 < G (w t + s • (w t' - w t)) u u := by
      linarith [neg_abs_le (G (w t + s • (w t' - w t)) u u - G (w t) u u), hmean.1]
    rw [hdu] at h₃ ⊢
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_pos hh (mul_pos hh h₃)
  · have h₁ := hG.abs_apply_apply_sub_le hps hp₀ u e₀
    have h₂ : K * ‖w t + s • (w t' - w t) - w t‖ * ‖u‖ * ‖e₀‖ ≤ m' / 4 := by
      calc K * ‖w t + s • (w t' - w t) - w t‖ * ‖u‖ * ‖e₀‖ ≤ K * (Sw * η) * Sw * ‖e₀‖ := by
            gcongr
        _ = K * Sw ^ 2 * ‖e₀‖ * η := by ring
        _ ≤ m' / 4 := hη₂
    have h₃ : 0 < G (w t + s • (w t' - w t)) u e₀ := by
      linarith [neg_abs_le (G (w t + s • (w t' - w t)) u e₀ - G (w t) u e₀), hmean.2]
    rw [hdu] at h₃ ⊢
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_pos hh h₃

/-- **Relaxation of causal curves for a Lipschitz Lorentzian form** (Chruściel–Grant, Lemma 1.15;
Minguzzi, Theorem 2.6). Let `G` be a `K`-Lipschitz field of symmetric bilinear forms on the closed
ball `B(z₀, r)`, whose future sets `{μ ≤ G a a, 0 < G a e₀}` are convex, with `G e₀ e₀ ≥ c₀ > 0`,
and let `z : [0, 1] → B(z₀, r / 2)` be Lipschitz with `G ż ż ≥ 0` and `c ‖ż‖ ≤ G_{z₀} ż e₀` at
almost every time, where `K r ‖e₀‖ ≤ c / 2`. Then every transitive relation `R` that holds along
straight segments of `B(z₀, r)` with a `G`-timelike direction at each point relates `z 0` to
`z 1 + ε • e₀` for all small `ε > 0`. -/
lemma eventually_rel_add_smul_of_lipschitzOnWith {G : E → E →L[ℝ] E →L[ℝ] ℝ} {z₀ e₀ : E}
    {r c c₀ : ℝ} {K : ℝ≥0} (hc : 0 < c) (hc₀ : 0 < c₀) (hG : LipschitzOnWith K G (closedBall z₀ r))
    (hKr : K * r * ‖e₀‖ ≤ c / 2) (hsymm : ∀ p ∈ closedBall z₀ r, ∀ a b, G p a b = G p b a)
    (hconv : ∀ p ∈ closedBall z₀ r, ∀ μ, 0 ≤ μ → Convex ℝ {a | μ ≤ G p a a ∧ 0 < G p a e₀})
    (he₀ : ∀ p ∈ closedBall z₀ r, c₀ ≤ G p e₀ e₀) {z z' : ℝ → E} {S : ℝ≥0}
    (hz : LipschitzOnWith S z (Icc 0 1)) (hzB : MapsTo z (Icc 0 1) (ball z₀ (r / 2)))
    (hz' : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), HasDerivAt z (z' t) t ∧
      0 ≤ G (z t) (z' t) (z' t) ∧ c * ‖z' t‖ ≤ G z₀ (z' t) e₀)
    (R : E → E → Prop) (hR : ∀ a b d, R a b → R b d → R a d)
    (hseg : ∀ a b, (∀ s ∈ Icc (0 : ℝ) 1, a + s • (b - a) ∈ closedBall z₀ r ∧
      0 < G (a + s • (b - a)) (b - a) (b - a) ∧ 0 < G (a + s • (b - a)) (b - a) e₀) → R a b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), R (z 0) (z 1 + ε • e₀) := by
  have hr : 0 < r := by
    have := pos_of_mem_ball (hzB ⟨le_rfl, zero_le_one⟩)
    linarith
  have hA0 : 0 ≤ ‖e₀‖ := norm_nonneg _
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = K * ‖e₀‖ * S / c + 1 := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLdef]; positivity
  have hLc : K * ‖e₀‖ * S ≤ c * L := by
    have h : c * (K * ‖e₀‖ * S / c) = K * ‖e₀‖ * S := by field_simp
    rw [hLdef, mul_add, h, mul_one]
    linarith
  have hexpL : 0 < Real.exp L - 1 := by linarith [Real.add_one_lt_exp hL.ne']
  have hr' : (0 : ℝ) < r / (2 * (‖e₀‖ + 1)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hr'] with ε' hε'
  have hε'A : ε' * ‖e₀‖ < r / 2 := by
    have h := hε'.2
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith [hε'.1]
  -- The displacement `δ t = ε (exp (L t) - 1)`, with `δ 1 = ε'`.
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = ε' / (Real.exp L - 1) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact div_pos hε'.1 hexpL
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ → ℝ, δ = fun t ↦ ε * (Real.exp (L * t) - 1) := ⟨_, rfl⟩
  have hδ : ∀ t, δ t = ε * (Real.exp (L * t) - 1) := fun t ↦ congrFun hδdef t
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ → E, w = fun t ↦ z t + δ t • e₀ := ⟨_, rfl⟩
  have hwt : ∀ t, w t = z t + δ t • e₀ := fun t ↦ congrFun hwdef t
  have hδ0 : δ 0 = 0 := by rw [hδ]; simp
  have hδ1 : δ 1 = ε' := by rw [hδ, mul_one, hεdef, div_mul_cancel₀ _ hexpL.ne']
  have hδ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ δ t := fun t ht ↦ by
    rw [hδ]
    exact mul_nonneg hε.le (by linarith [Real.one_le_exp (mul_nonneg hL.le ht.1)])
  have hδ_le : ∀ t ∈ Icc (0 : ℝ) 1, δ t ≤ ε' := fun t ht ↦ by
    rw [← hδ1, hδ, hδ]
    exact mul_le_mul_of_nonneg_left (by gcongr; nlinarith [ht.2]) hε.le
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = ε * L * Real.exp L := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hDdef]; positivity
  have hδderiv : ∀ t, HasDerivAt δ (ε * (L * Real.exp (L * t))) t := fun t ↦ by
    rw [hδdef]
    exact ((((hasDerivAt_id' t).const_mul L).exp.sub_const 1).const_mul ε).congr_deriv (by ring)
  have hδ'_nonneg : ∀ t, 0 ≤ ε * (L * Real.exp (L * t)) := fun t ↦ by positivity
  have hδ'_le : ∀ t ∈ Icc (0 : ℝ) 1, ε * (L * Real.exp (L * t)) ≤ D := fun t ht ↦ by
    rw [hDdef, mul_assoc]
    gcongr
    nlinarith [ht.2]
  have hδ'_eq : ∀ t, ε * (L * Real.exp (L * t)) = L * (δ t + ε) := fun t ↦ by
    rw [hδ]
    ring
  have hδlip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |δ u - δ v| ≤ D * |u - v| := by
    intro u hu v hv
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hδderiv t).hasDerivWithinAt) (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hδ'_nonneg t)]
        exact hδ'_le t ht) hv hu
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h
  obtain ⟨Sw, hSw⟩ : ∃ Sw : ℝ≥0, (Sw : ℝ) = S + D * ‖e₀‖ :=
    ⟨⟨S + D * ‖e₀‖, by positivity⟩, rfl⟩
  have hw : LipschitzOnWith Sw w (Icc 0 1) := LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
    have h₁ := hz.dist_le_mul u hu v hv
    have h₂ := hδlip u hu v hv
    rw [dist_eq_norm, Real.dist_eq] at h₁ ⊢
    calc ‖w u - w v‖ = ‖(z u - z v) + (δ u - δ v) • e₀‖ := by
          rw [hwt, hwt, sub_smul]
          congr 1
          abel
      _ ≤ ‖z u - z v‖ + ‖(δ u - δ v) • e₀‖ := norm_add_le _ _
      _ = ‖z u - z v‖ + |δ u - δ v| * ‖e₀‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ S * |u - v| + D * |u - v| * ‖e₀‖ := by gcongr
      _ = Sw * |u - v| := by rw [hSw]; ring
  have hwB : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ closedBall z₀ r := fun t ht ↦ by
    have h₁ := hzB ht
    rw [mem_ball, dist_eq_norm] at h₁
    rw [mem_closedBall, dist_eq_norm]
    calc ‖w t - z₀‖ = ‖(z t - z₀) + δ t • e₀‖ := by rw [hwt]; congr 1; abel
      _ ≤ ‖z t - z₀‖ + ‖δ t • e₀‖ := norm_add_le _ _
      _ = ‖z t - z₀‖ + δ t * ‖e₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hδ_nonneg t ht)]
      _ ≤ r := by nlinarith [hδ_le t ht, hδ_nonneg t ht]
  -- The pointwise timelike margins of `ẇ = ż + δ̇ e₀`.
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = c₀ * (L * ε) ^ 2 := ⟨_, rfl⟩
  obtain ⟨m', hm'def⟩ : ∃ m' : ℝ, m' = c₀ * (L * ε) := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; positivity
  have hm' : 0 < m' := by rw [hm'def]; positivity
  obtain ⟨w', hw'⟩ : ∃ w' : ℝ → E, ∀ t, w' t = z' t + (ε * (L * Real.exp (L * t))) • e₀ :=
    ⟨_, fun _ ↦ rfl⟩
  have hpoint : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), HasDerivAt w (w' t) t ∧
      ‖w' t‖ ≤ Sw ∧ m ≤ G (w t) (w' t) (w' t) ∧ m' ≤ G (w t) (w' t) e₀ := by
    filter_upwards [hz', ordConnected_Icc.ae_restrict_mem_interior,
      ae_restrict_mem measurableSet_Icc] with t ⟨hzd, hzz, hzc⟩ hti htI
    rw [interior_Icc] at hti
    have hza : ‖z' t‖ ≤ S := hzd.le_of_lipschitzOn (Icc_mem_nhds hti.1 hti.2) hz
    have hd0 : 0 ≤ δ t := hδ_nonneg t htI
    obtain ⟨d', hd'⟩ : ∃ d' : ℝ, ε * (L * Real.exp (L * t)) = d' := ⟨_, rfl⟩
    have hd'0 : 0 ≤ d' := hd' ▸ hδ'_nonneg t
    have hdd : d' = L * (δ t + ε) := hd' ▸ hδ'_eq t
    have hd'1 : L * δ t ≤ d' := by rw [hdd]; nlinarith
    have hd'2 : L * ε ≤ d' := by rw [hdd]; nlinarith
    have hd'D : d' ≤ D := hd' ▸ hδ'_le t htI
    have hw't : w' t = z' t + d' • e₀ := by rw [hw', hd']
    have hwt' := hwB t htI
    have hzt : z t ∈ closedBall z₀ r := ball_subset_closedBall
      (ball_subset_ball (by linarith) (hzB htI))
    obtain ⟨hm₁, hm₂⟩ := le_apply_add_smul_of_lipschitzOnWith hG hKr hLc hwt' hzt (hwt t) hd0
      (hsymm _ hwt' e₀ (z' t)) (he₀ _ hwt') hc hc₀ hza hzz hzc hd'1 hd'2 (by positivity)
    refine ⟨by rw [hwdef, hw't, ← hd']; exact hzd.add ((hδderiv t).smul_const e₀), ?_,
      by rw [hw't, hmdef]; exact hm₁, by rw [hw't, hm'def]; exact hm₂⟩
    rw [hw't]
    calc ‖z' t + d' • e₀‖ ≤ ‖z' t‖ + ‖d' • e₀‖ := norm_add_le _ _
      _ = ‖z' t‖ + d' * ‖e₀‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd'0]
      _ ≤ S + D * ‖e₀‖ := by gcongr
      _ = Sw := hSw.symm
  -- The chord step: parameters closer than `η` are related by `R`.
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (m / (4 * (K * Sw ^ 3 + 1)))
      (m' / (4 * (K * Sw ^ 2 * ‖e₀‖ + 1))) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact lt_min (by positivity) (by positivity)
  have hη₁ : K * Sw ^ 3 * η ≤ m / 4 := by
    have h : η * (4 * (K * Sw ^ 3 + 1)) ≤ m :=
      (le_div_iff₀ (by positivity)).1 (hηdef ▸ min_le_left _ _)
    nlinarith [hη.le]
  have hη₂ : K * Sw ^ 2 * ‖e₀‖ * η ≤ m' / 4 := by
    have h : η * (4 * (K * Sw ^ 2 * ‖e₀‖ + 1)) ≤ m' :=
      (le_div_iff₀ (by positivity)).1 (hηdef ▸ min_le_right _ _)
    nlinarith [hη.le]
  have hchord : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t < t' → t' - t ≤ η →
      R (w t) (w t') := fun t ht t' ht' htt' hη' ↦ by
    have hsub : Icc t t' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht.1 ht'.2
    exact hseg _ _ (forall_mem_segment_of_ae_hasDerivAt hG hconv hm hm' hη₁ hη₂ htt' hη'
      (hw.mono hsub) (fun s hs ↦ hwB s (hsub hs))
        (ae_restrict_of_ae_restrict_of_subset hsub hpoint))
  -- The polygon: induction on the number of chords.
  have hchain : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ n * η → t = 0 ∨ R (w 0) (w t) := by
    intro n
    induction n with
    | zero =>
      intro t ht hle
      left
      simp only [Nat.cast_zero, zero_mul] at hle
      linarith [ht.1]
    | succ n ih =>
      intro t ht hle
      rcases le_or_gt t (n * η) with h | h
      · exact ih t ht h
      have hn : (0 : ℝ) ≤ n * η := by positivity
      have ht₁ : max 0 (t - η) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩
      have ht₁n : max 0 (t - η) ≤ n * η := max_le hn (by push_cast at hle; linarith)
      have ht₁t : max 0 (t - η) < t := max_lt (hn.trans_lt h) (by linarith)
      have hlt : t - max 0 (t - η) ≤ η := by linarith [le_max_right 0 (t - η)]
      have hR₁ := hchord _ ht₁ t ht ht₁t hlt
      right
      rcases ih _ ht₁ ht₁n with h0 | h1
      · rwa [h0] at hR₁
      · exact hR _ _ _ h1 hR₁
  have hN : (1 : ℝ) ≤ ⌈1 / η⌉₊ * η := by
    have h := Nat.le_ceil (1 / η)
    rwa [div_le_iff₀ hη] at h
  have hfin := (hchain _ 1 ⟨zero_le_one, le_rfl⟩ hN).resolve_left one_ne_zero
  rwa [hwt, hwt, hδ0, hδ1, zero_smul, add_zero] at hfin

end Relaxation

/-!
## C. Chart segments
-/

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **A timelike chart segment.** In the chart at `x`, if the straight segment from `a` to `b`
stays in the chart and its direction `b - a`, read at each of its points through the trivialization
of `TM` at `x`, is timelike there, then the segment is a timelike curve, and its ends are related by
`≪`. -/
lemma chronoLT_of_forall_mem_segment (C : ConeStructure I M) {x : M} {a b : E}
    (hab : ∀ s ∈ Icc (0 : ℝ) 1, a + s • (b - a) ∈ (extChartAt I x).target)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (trivializationAt E (TangentSpace I) x).symm
      ((extChartAt I x).symm (a + s • (b - a))) (b - a) ∈
        C.timelike.cone ((extChartAt I x).symm (a + s • (b - a)))) :
    C.ChronoLT ((extChartAt I x).symm a) ((extChartAt I x).symm b) := by
  have hz : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) 1 fun t : ℝ ↦ a + t • (b - a) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have hcont : ContMDiffOn 𝓘(ℝ) I 1 ((extChartAt I x).symm ∘ fun t : ℝ ↦ a + t • (b - a))
      (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm x).comp hz.contMDiffOn fun t ht ↦ hab t ht
  refine ⟨_, IsPiecewiseConeCurveOn.of_contMDiffOn ordConnected_Icc hcont le_rfl
    fun _ _ _ hsub t ht ↦ ?_, by simp, by simp⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := hsub ht
  have hx : (extChartAt I x).symm (a + t • (b - a)) ∈ (chartAt H x).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x).map_target (hab t ht')
  have hderiv : HasDerivWithinAt (fun t : ℝ ↦ a + t • (b - a)) (b - a) (Icc 0 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a |>.hasDerivWithinAt
  have hvel := velocityWithin_comp_mdifferentiableWithinAt (I := I) (φ := (extChartAt I x).symm)
    (γ := fun t : ℝ ↦ a + t • (b - a)) (mdifferentiableWithinAt_extChartAt_symm (hab t ht'))
    (hz.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt
    (fun t ht ↦ extChartAt_target_subset_range x (hab t ht)) (uniqueDiffOn_Icc zero_lt_one t ht')
  rw [velocityWithin_model_space, hderiv.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht')]
    at hvel
  have hsymmL := TangentBundle.symmL_trivializationAt (I := I) hx
  rw [(extChartAt I x).right_inv (hab t ht')] at hsymmL
  have hw : (velocityWithin I ((extChartAt I x).symm ∘ fun t : ℝ ↦ a + t • (b - a))
      (Icc 0 1) t).2 = (trivializationAt E (TangentSpace I) x).symm
        ((extChartAt I x).symm (a + t • (b - a))) (b - a) := by
    rw [hvel, ← hsymmL, ← (trivializationAt E (TangentSpace I) x).symmL_apply (R := ℝ) hx]
    rfl
  rw [hw]
  exact h t ht'

end Manifold.ConeStructure

/-!
## D. Curves read in a chart
-/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A curve locally Lipschitz in charts on `s` is locally Lipschitz on `s` when read in any one
chart whose source contains its image. -/
lemma IsLocallyLipschitzCurveOn.locallyLipschitzOn_extChartAt {γ : ℝ → M} {s : Set ℝ}
    (h : IsLocallyLipschitzCurveOn I γ s) {x : M} (hs : MapsTo γ s (chartAt H x).source) :
    LocallyLipschitzOn s (extChartAt I x ∘ γ) := by
  intro t ht
  obtain ⟨U, hU, K, -, hlip⟩ := h t ht
  have hsrc : γ t ∈ (extChartAt I x).source := by
    rw [extChartAt_source]
    exact hs ht
  obtain ⟨N, hN, A, hA⟩ := (contMDiffAt_id (I := I) (n := 1) (x := γ t)).exists_dist_extChartAt_le
    le_rfl (mem_extChartAt_source (γ t)) hsrc
  refine ⟨A * K, U ∩ γ ⁻¹' N, inter_mem hU ((h.continuousOn _ ht).preimage_mem_nhdsWithin hN),
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  calc dist (extChartAt I x (γ u)) (extChartAt I x (γ v))
      ≤ A * dist (extChartAt I (γ t) (γ u)) (extChartAt I (γ t) (γ v)) :=
        hA (γ u) hu.2 (γ v) hv.2
    _ ≤ A * (K * dist u v) := by
        gcongr
        exact hlip.dist_le_mul u hu.1 v hv.1
    _ = (A * K : ℝ≥0) * dist u v := by push_cast; ring

end Chart

/-!
## E. The metric
-/

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- At a point of the chart source, the metric components are the metric read in coordinates of
the tangent bundle at that point. -/
lemma metricInChart_extChartAt {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source) :
    metricInChart I x₀ (extChartAt I x₀ x) =
      ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
        (fun x ↦ TangentSpace I x →L[ℝ] ℝ) x₀ x x₀ x
        (pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x)) := by
  rw [metricInChart, (extChartAt I x₀).left_inv hx]

/-- **A metric whose components are continuous at the centre of every chart is continuous.** -/
lemma isContMDiffPseudoRiemannianBundle_zero_of_continuousWithinAt
    (hg : ∀ x : M, ContinuousWithinAt (metricInChart I x) (extChartAt I x).target
      (extChartAt I x x)) :
    IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) := by
  refine ⟨fun x ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x),
    contMDiff_zero_iff.2 (continuous_iff_continuousAt.2 fun x₀ ↦ ?_), fun x v w ↦
    (PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) (E := TangentSpace I x) v w).symm⟩
  have hc : ContinuousAt (metricInChart I x₀ ∘ extChartAt I x₀) x₀ :=
    ((hg x₀).comp (continuousAt_extChartAt x₀).continuousWithinAt
      fun y hy ↦ (extChartAt I x₀).map_source hy).continuousAt (extChartAt_source_mem_nhds x₀)
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuousAt_id, hc.congr_of_eventuallyEq ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
  exact (metricInChart_extChartAt hx).symm

/-!
## F. Lipschitz metrics are causally plain
-/

section Plain

variable [IsLorentzian I M] [BoundarylessManifold I M]

/-- **The local relaxation theorem** (Chruściel–Grant, Lemma 1.15; Minguzzi, Theorem 2.6). For a
metric Lipschitz near the centre of every chart, every point `x` has a neighbourhood in which each
causal curve from `x` ends in the closure of the chronological future of `x`. -/
lemma TimeOrientation.exists_nhds_mem_closure_chronoFuture (o : TimeOrientation I M)
    (hg : ∀ x : M, ∃ K, ∃ U ∈ 𝓝 (extChartAt I x x), LipschitzOnWith K (metricInChart I x) U)
    (x : M) :
    ∃ U ∈ 𝓝 x, ∀ γ : ℝ → M, o.coneStructure.IsCausalCurveOn γ (Icc 0 1) → γ 0 = x →
      MapsTo γ (Icc 0 1) U → γ 1 ∈ closure (o.coneStructure.chronoFuture {x}) := by
  have := isContMDiffPseudoRiemannianBundle_zero_of_continuousWithinAt (I := I) (M := M)
    fun y ↦ by
      obtain ⟨K, U, hU, hK⟩ := hg y
      exact (hK.continuousOn.continuousAt hU).continuousWithinAt
  have := finiteDimensional_of_isLorentzian (I := I) x
  have hxs : x ∈ (chartAt H x).source := mem_chart_source H x
  have hbase : ∀ {y : M}, y ∈ (chartAt H x).source →
      y ∈ (trivializationAt E (TangentSpace I) x).baseSet := fun {y} hy ↦ by simpa using hy
  have hsymmx : ∀ w : E, (trivializationAt E (TangentSpace I) x).symmL ℝ x w = w := fun w ↦ by
    rw [TangentBundle.symmL_trivializationAt_eq_core hxs]
    exact tangentCoordChange_self (I := I) (v := w) (mem_extChartAt_source x)
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E, e₀ ∈ o.timecone x := o.nonempty_timecone x
  have hq₀ : 0 < metricInChart I x (extChartAt I x x) e₀ e₀ := by
    rw [metricInChart_apply hxs, hsymmx]
    exact o.isTimelike_of_mem_timecone he₀
  have he₀C : e₀ ∈ o.coneStructure.timelike.cone x :=
    (Set.ext_iff.1 (o.timelike_coneStructure x) e₀).2 he₀
  obtain ⟨N, hN, εN, hεN, hgood⟩ := o.coneStructure.exists_nhds_symm_mem_timelike_cone he₀C
  have hty : ∀ y ∈ N, y ∈ (chartAt H x).source ∧
      (trivializationAt E (TangentSpace I) x).symmL ℝ y e₀ ∈ o.timecone y := fun y hy ↦ by
    obtain ⟨hys, hyt⟩ := hgood y hy e₀ (by rw [dist_self]; exact hεN)
    refine ⟨hys, ?_⟩
    rw [(trivializationAt E (TangentSpace I) x).symmL_apply (R := ℝ) (hbase hys),
      ← o.timelike_coneStructure]
    exact hyt
  have hlpos : ∀ v ∈ o.coneStructure.cone x,
      0 < (metricInChart I x (extChartAt I x x)).flip e₀ v := fun v hv ↦ by
    obtain ⟨v', hv'⟩ : ∃ v' : E, v' = v := ⟨v, rfl⟩
    rw [← hv', ContinuousLinearMap.flip_apply, metricInChart_apply hxs, hsymmx, hsymmx, hv']
    exact ((o.mem_coneStructure_cone_iff he₀).1 hv).2
  obtain ⟨c, hc, hcev⟩ := o.isClosedConeBundle_coneStructure.exists_eventually_mul_norm_le hlpos
  obtain ⟨K, U₁, hU₁, hK⟩ := hg x
  have htarget : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.1
      (ModelWithCorners.isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hU₁ htarget) (extChartAt_preimage_mem_nhds hN))
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (r₁ / 2) (min (c / (2 * (K * ‖e₀‖ + 1)))
      (metricInChart I x (extChartAt I x x) e₀ e₀ / (2 * (K * ‖e₀‖ ^ 2 + 1)))) := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hrdef]
    exact lt_min (half_pos hr₁) (lt_min (by positivity) (div_pos hq₀ (by positivity)))
  have hrr₁ : r < r₁ := by
    rw [hrdef]
    exact (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hrB : closedBall (extChartAt I x x) r ⊆
      U₁ ∩ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' N :=
    (closedBall_subset_ball hrr₁).trans hball
  have hKB : LipschitzOnWith K (metricInChart I x) (closedBall (extChartAt I x x) r) :=
    hK.mono fun q hq ↦ (hrB hq).1.1
  have hKr : K * r * ‖e₀‖ ≤ c / 2 := by
    have h₁ : r ≤ c / (2 * (K * ‖e₀‖ + 1)) := by
      rw [hrdef]
      exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    nlinarith [hr.le]
  have hee : ∀ p ∈ closedBall (extChartAt I x x) r,
      metricInChart I x (extChartAt I x x) e₀ e₀ / 2 ≤ metricInChart I x p e₀ e₀ := by
    intro p hp
    have h := hKB.abs_apply_apply_sub_le hp (mem_closedBall_self hr.le) e₀ e₀
    have h₁ : r ≤ metricInChart I x (extChartAt I x x) e₀ e₀ / (2 * (K * ‖e₀‖ ^ 2 + 1)) := by
      rw [hrdef]
      exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    have h₂ : ‖p - extChartAt I x x‖ ≤ r := by rw [← dist_eq_norm]; exact hp
    have h₃ : K * ‖p - extChartAt I x x‖ * ‖e₀‖ * ‖e₀‖ ≤
        metricInChart I x (extChartAt I x x) e₀ e₀ / 2 := by
      calc K * ‖p - extChartAt I x x‖ * ‖e₀‖ * ‖e₀‖ ≤ K * r * ‖e₀‖ * ‖e₀‖ := by gcongr
        _ ≤ (K * ‖e₀‖ ^ 2 + 1) * r := by nlinarith [hr.le]
        _ ≤ metricInChart I x (extChartAt I x x) e₀ e₀ / 2 := by linarith
    linarith [neg_abs_le (metricInChart I x p e₀ e₀ - metricInChart I x (extChartAt I x x) e₀ e₀)]
  have hconv : ∀ p ∈ closedBall (extChartAt I x x) r, ∀ μ, 0 ≤ μ →
      Convex ℝ {a : E | μ ≤ metricInChart I x p a a ∧ 0 < metricInChart I x p a e₀} := by
    intro p hp μ hμ
    obtain ⟨-, hyt⟩ := hty _ (hrB hp).2
    have h := (convex_setOf_le_pseudoInner_self (coindex_eq_one ((extChartAt I x).symm p))
      (o.isTimelike_of_mem_timecone hyt) hμ).linear_preimage
        ((trivializationAt E (TangentSpace I) x).symmL ℝ ((extChartAt I x).symm p)).toLinearMap
    convert h using 1
    ext a
    simp only [mem_ofPred_eq, mem_preimage, ContinuousLinearMap.coe_coe,
      metricInChart_apply_of_mem_target (hrB hp).1.2]
  have hseg : ∀ a b : E, (∀ s ∈ Icc (0 : ℝ) 1, a + s • (b - a) ∈ closedBall (extChartAt I x x) r ∧
      0 < metricInChart I x (a + s • (b - a)) (b - a) (b - a) ∧
        0 < metricInChart I x (a + s • (b - a)) (b - a) e₀) →
      o.coneStructure.ChronoLT ((extChartAt I x).symm a) ((extChartAt I x).symm b) := by
    intro a b hab
    refine o.coneStructure.chronoLT_of_forall_mem_segment (fun s hs ↦ (hrB (hab s hs).1).1.2)
      fun s hs ↦ ?_
    obtain ⟨hp, h₁, h₂⟩ := hab s hs
    obtain ⟨hys, hyt⟩ := hty _ (hrB hp).2
    rw [metricInChart_apply_of_mem_target (hrB hp).1.2] at h₁ h₂
    rw [← SetLike.mem_coe, o.timelike_coneStructure, o.timecone_eq_of_mem hyt, mem_ofPred_eq,
      ← (trivializationAt E (TangentSpace I) x).symmL_apply (R := ℝ) (hbase hys)]
    exact ⟨h₁, h₂⟩
  refine ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) (r / 2) ∩
      {y | ∀ v ∈ o.coneStructure.cone y,
        c * ‖(trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y v‖ ≤
          (metricInChart I x (extChartAt I x x)).flip e₀
            ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y v)},
    inter_mem (inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ (by positivity)))) hcev,
    fun γ hγ hγ0 hγU ↦ ?_⟩
  have hsrc : MapsTo γ (Icc 0 1) (chartAt H x).source := fun t ht ↦ by
    rw [← extChartAt_source (I := I)]
    exact (hγU ht).1.1
  obtain ⟨S, hS⟩ := (hγ.isLocallyLipschitzCurveOn.locallyLipschitzOn_extChartAt
    hsrc).exists_lipschitzOnWith_of_compact isCompact_Icc
  have hz' : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      HasDerivAt (extChartAt I x ∘ γ) ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt
        ℝ (γ t) (velocityWithin I γ (Icc 0 1) t).2) t ∧
      0 ≤ metricInChart I x ((extChartAt I x ∘ γ) t)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ (γ t)
          (velocityWithin I γ (Icc 0 1) t).2)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ (γ t)
          (velocityWithin I γ (Icc 0 1) t).2) ∧
      c * ‖(trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ (γ t)
          (velocityWithin I γ (Icc 0 1) t).2‖ ≤
        metricInChart I x (extChartAt I x x)
          ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ (γ t)
            (velocityWithin I γ (Icc 0 1) t).2) e₀ := by
    filter_upwards [hγ.ae_mem_cone, ordConnected_Icc.ae_restrict_mem_interior,
      ae_restrict_mem measurableSet_Icc] with t ⟨hmd, hv⟩ hti htI
    rw [interior_Icc] at hti
    refine ⟨(hmd.hasDerivWithinAt_extChartAt_of_mem zero_lt_one htI (hsrc htI)).hasDerivAt
      (Icc_mem_nhds hti.1 hti.2), ?_, le_of_le_of_eq ((hγU htI).2 _ hv)
        (ContinuousLinearMap.flip_apply _ _ _)⟩
    obtain ⟨t', -, ht'⟩ := (o.mem_coneStructure_cone).1 hv
    exact le_of_le_of_eq ht'.1.1 (inner_eq_metricInChart (hsrc htI) _ _)
  have hev := eventually_rel_add_smul_of_lipschitzOnWith hc (half_pos hq₀) hKB hKr
    (fun p hp a b ↦ metricInChart_comm (hrB hp).1.2 a b) hconv hee hS (fun t ht ↦ (hγU ht).1.2)
    hz' (fun a b ↦ o.coneStructure.ChronoLT ((extChartAt I x).symm a) ((extChartAt I x).symm b))
    (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂) hseg
  have h1s : γ 1 ∈ (extChartAt I x).source := (hγU ⟨zero_le_one, le_rfl⟩).1.1
  have hlim : Tendsto (fun ε : ℝ ↦ (extChartAt I x).symm (extChartAt I x (γ 1) + ε • e₀))
      (𝓝[>] 0) (𝓝 (γ 1)) := by
    have h₁ : Tendsto (fun ε : ℝ ↦ extChartAt I x (γ 1) + ε • e₀) (𝓝[>] 0)
        (𝓝 (extChartAt I x (γ 1))) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have h₂ := (continuousAt_extChartAt_symm'' ((extChartAt I x).map_source h1s)).tendsto.comp h₁
    rwa [(extChartAt I x).left_inv h1s] at h₂
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hev] with ε hε
  rw [Function.comp_apply, Function.comp_apply, hγ0, (extChartAt I x).left_inv
    (mem_extChartAt_source x)] at hε
  exact o.coneStructure.mem_chronoFuture_singleton.2 hε

/-- **Lipschitz metrics are causally plain** (Chruściel–Grant, Corollary 1.17 and Theorem 1.20
(ii); Minguzzi, Theorems 2.6 and 2.8): if in the chart at every point the metric components are
Lipschitz near the centre, the cone structure of every time orientation has no causal bubbles.
Then push-up, O'Neill's Lemma 14.6 and the horismos theorems of `Causality/PushUp.lean` hold. -/
lemma TimeOrientation.isCausallyPlain_coneStructure_of_locallyLipschitz
    (o : TimeOrientation I M)
    (hg : ∀ x : M, ∃ K, ∃ U ∈ 𝓝 (extChartAt I x x), LipschitzOnWith K (metricInChart I x) U) :
    o.coneStructure.IsCausallyPlain := by
  have hfut : ∀ o' : TimeOrientation I M, ∀ ⦃p q : M⦄, o'.coneStructure.CausalPrec p q →
      q ∈ closure (o'.coneStructure.chronoFuture {p}) := fun o' _ _ h ↦
    o'.coneStructure.mem_closure_chronoFuture_of_forall_nhds
      (fun x ↦ o'.exists_nhds_mem_closure_chronoFuture hg x) h
  refine ⟨fun p q h ↦ hfut o h, fun p q h ↦ ?_⟩
  have h' := hfut (-o) (p := q) (q := p) (by
    rw [coneStructure_neg, ConeStructure.reverse_causalPrec_iff]
    exact h)
  rwa [coneStructure_neg, ConeStructure.reverse_chronoFuture] at h'

/-- **`C¹` metrics are causally plain**: the components of a `C¹` metric on a `C²` manifold are
`C¹`, hence locally Lipschitz, in every chart. -/
lemma TimeOrientation.isCausallyPlain_coneStructure [IsManifold I 2 M]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (o : TimeOrientation I M) : o.coneStructure.IsCausallyPlain := by
  refine o.isCausallyPlain_coneStructure_of_locallyLipschitz fun x ↦ ?_
  have := finiteDimensional_of_isLorentzian (I := I) x
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  exact ((contDiffOn_metricInChart (n := 1) x).contDiffAt (mem_interior_iff_mem_nhds.1
    (ModelWithCorners.isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint))
    ).exists_lipschitzOnWith

end Plain

end PseudoRiemannian
