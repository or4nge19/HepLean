/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Causal
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.ChainRule
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Gradient
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LorentzianLength
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Minkowski

/-!
# Lorentzian length comparisons

On a manifold of coindex one, a function `f` with `1 ≤ ⟪grad f, grad f⟫` bounds the Lorentzian
length of every `C¹` curve along which it does not decrease: `L(γ; a, b) ≤ f (γ b) - f (γ a)`.

## i. Overview

Only differentiability along the open segment and continuity at its endpoints are asked of `f`,
so a radial function may be singular at the initial point.

In a Lorentz vector space a future causal curve is no longer than the straight segment between
its endpoints, whose length is `√⟪q - p, q - p⟫`, null displacements included. The same bound
holds through an isometric immersion into a Lorentz vector space that maps future causal vectors
to future causal vectors.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`.

## ii. Key results

* `PseudoRiemannian.lorentzianLength_le_sub_of_gradient`: a steep time function bounds the
  Lorentzian length.
* `PseudoRiemannian.lorentzianLength_le_sqrt_inner_sub`: the ambient proper time bounds the length
  of a `C¹` future causal curve.
* `PseudoRiemannian.lorentzianLength_lineMap`: the straight segment along `v` has length
  `√⟪v, v⟫`.
* `PseudoRiemannian.lorentzianLength_le_lineMap`: straight causal segments
  are the longest causal curves of a Lorentz vector space (the inequality of O'Neill's remark
  after Proposition 5.34).

## iii. Table of contents

- A. Lorentzian length comparisons

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 5 (Proposition 5.34 and the remark after it).
-/

/-!
## A. Lorentzian length comparisons
-/

open Set Function PseudoInnerProductSpace intervalIntegral
open scoped Manifold ContDiff Topology

public section

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- A steep time function bounds proper time: if `1 ≤ ⟪grad f, grad f⟫` and `df (γ') ≥ 0` at the
points of `γ` on `(a, b)`, all of coindex one, then `L(γ; a, b) ≤ f (γ b) - f (γ a)`. The gradient
condition is needed only on the open segment; continuity of `f ∘ γ` suffices at the endpoints. -/
lemma lorentzianLength_le_sub_of_gradient [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    {γ : ℝ → M} {a b : ℝ} {f : M → ℝ} (hab : a ≤ b)
    (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (hf : ContinuousOn (f ∘ γ) (Icc a b))
    (hfd : ∀ s ∈ Ioo a b, MDifferentiableAt I 𝓘(ℝ) f (γ s))
    (hidx : ∀ s ∈ Ioo a b, PseudoInnerProductSpace.coindex (TangentSpace I (γ s)) = 1)
    (hgrad : ∀ s ∈ Ioo a b, 1 ≤ pseudoInner ℝ (gradient I f (γ s)) (gradient I f (γ s)))
    (hdir : ∀ s ∈ Ioo a b, 0 ≤ mvfderiv I f (γ s) (velocity I γ s).2) :
    lorentzianLength I γ a b ≤ f (γ b) - f (γ a) := by
  refine integral_le_sub_of_hasDeriv_right_of_le hab hf
    (fun s hs ↦ (hasDerivAt_comp_velocity (hfd s hs)
      ((hγ s).mdifferentiableAt one_ne_zero)).hasDerivWithinAt)
    ((continuous_sqrt_inner_velocity hγ).continuousOn.integrableOn_Icc) ?_
  intro s hs
  have hg := hgrad s hs
  have hcs := inner_self_mul_inner_self_le (u := gradient I f (γ s)) (hidx s hs)
    (one_pos.trans_le hg) (velocity I γ s).2
  rw [inner_gradient_left f (γ s) (velocity I γ s).2] at hcs
  apply Real.sqrt_le_iff.mpr
  refine ⟨hdir s hs, ?_⟩
  by_cases hv : 0 ≤ pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2
  · calc
      _ = 1 * pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2 := by ring
      _ ≤ pseudoInner ℝ (gradient I f (γ s)) (gradient I f (γ s)) *
          pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2 :=
        mul_le_mul_of_nonneg_right hg hv
      _ ≤ _ := hcs
  · linarith [sq_nonneg (mvfderiv I f (γ s) (velocity I γ s).2)]

section VectorSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {T : Π x : M, TangentSpace I x} {t : W} {γ : ℝ → M} {a b : ℝ}

attribute [local instance] tangentPseudoInnerProductSpace

/-- The constant metric of `W` on its tangent spaces is the form of `W`. -/
lemma inner_tangentSpace_vectorSpace (x u v : W) :
    pseudoInner ℝ (E := TangentSpace 𝓘(ℝ, W) x) u v = pseudoInner ℝ u v :=
  rfl

lemma isFutureCausal_tangentSpace_iff (x u v : W) :
    @IsFutureCausal (TangentSpace 𝓘(ℝ, W) x) _ _ _ _ u v ↔ IsFutureCausal u v :=
  Iff.rfl

lemma isFutureTimelike_tangentSpace_iff (x u v : W) :
    @IsFutureTimelike (TangentSpace 𝓘(ℝ, W) x) _ _ _ _ u v ↔ IsFutureTimelike u v :=
  Iff.rfl

/-- The ambient proper time bounds the length: for an isometric immersion `ι` into a Lorentz
vector space whose differential maps future causal vectors (for `T`) to future causal vectors
(for `t`), a `C¹` curve with future causal velocity relative to a field `T` on `[a, b]` has
`L(γ; a, b) ≤ √⟪ι (γ b) - ι (γ a), ι (γ b) - ι (γ a)⟫`. Testing against timelike covectors also
covers null endpoint displacements. -/
lemma lorentzianLength_le_sqrt_inner_sub
    (hW : PseudoInnerProductSpace.coindex W = 1) (ht : IsTimelike t)
    {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯} (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (hT : ∀ x (v : TangentSpace I x), IsFutureCausal (T x) v →
      IsFutureCausal t (mvfderiv I ι x v))
    (hab : a < b) (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (hγT : ∀ s ∈ Icc a b, IsFutureCausal (T (γ s)) (velocity I γ s).2) :
    lorentzianLength I γ a b ≤
      √(pseudoInner ℝ (ι (γ b) - ι (γ a)) (ι (γ b) - ι (γ a))) := by
  let V : ℝ → W := fun s ↦ mvfderiv I ι (γ s) (velocity I γ s).2
  have hV (s : ℝ) (hs : s ∈ Icc a b) : IsFutureCausal t (V s) :=
    hT _ _ (hγT s hs)
  have hd (s : ℝ) : HasDerivAt (ι ∘ γ) (V s) s :=
    hasDerivAt_comp_velocity ((hι.contMDiffAt (γ s) (n := 1) (by simp)).mdifferentiableAt
      one_ne_zero) ((hγ s).mdifferentiableAt one_ne_zero)
  have hp (u : W) (s : ℝ) :
      HasDerivAt (fun s ↦ pseudoInner ℝ u (ι (γ s))) (pseudoInner ℝ u (V s)) s := by
    have hp' : HasDerivAt (fun s ↦ pseudoInnerSL (𝕜 := ℝ) u (ι (γ s)))
        (pseudoInner ℝ u (V s)) s := by
      have := (pseudoInnerSL (𝕜 := ℝ) u).hasFDerivAt.comp_hasDerivAt s (hd s)
      rwa [PseudoInnerProductSpace.pseudoInnerSL_apply] at this
    simpa only [PseudoInnerProductSpace.pseudoInnerSL_apply] using hp'
  have hab' : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hba : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hle (w : W) (hw : IsFutureCausal t w) :
      0 ≤ pseudoInner ℝ (ι (γ b) - ι (γ a)) w := by
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s _ ↦ (hp w s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hp w s).differentiableAt.differentiableWithinAt) (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hp w s).deriv, real_pseudoInner_comm]
        exact (hV s (Ioo_subset_Icc_self hs)).inner_nonneg hW ht hw) hab' hba hab.le
    rw [real_pseudoInner_comm, pseudoInner_sub_right]
    linarith
  have hlt : 0 < pseudoInner ℝ (ι (γ b) - ι (γ a)) t := by
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun s _ ↦ (hp t s).continuousAt.continuousWithinAt) (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hp t s).deriv, real_pseudoInner_comm]
        exact (hV s (Ioo_subset_Icc_self hs)).2) hab' hba hab
    rw [real_pseudoInner_comm, pseudoInner_sub_right]
    linarith
  have hΔ : IsFutureCausal t (ι (γ b) - ι (γ a)) :=
    ⟨⟨inner_self_nonneg_of_forall_inner_nonneg ht hle, fun h0 ↦ by
      rw [h0, pseudoInner_zero_left] at hlt
      exact lt_irrefl _ hlt⟩, hlt⟩
  apply hΔ.le_sqrt_inner_of_forall ht
  intro u hu
  have hc : Continuous (fun s ↦ √(pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2)) := by
    have hcomp := continuous_sqrt_inner_velocity (ι.contMDiff.comp hγ)
    convert hcomp using 1
    ext s
    exact (congrArg (fun r : ℝ ↦ √r)
      (hι.inner_mfderiv (γ s) (velocity I γ s).2 (velocity I γ s).2).symm).trans
      (congrArg (fun v : TangentSpace 𝓘(ℝ, W) (ι (γ s)) ↦ √(pseudoInner ℝ v v))
        (velocity_comp_left ((ι.contMDiff (γ s)).mdifferentiableAt one_ne_zero)
          ((hγ s).mdifferentiableAt one_ne_zero)).symm)
  have hi := integral_le_sub_of_hasDeriv_right_of_le hab.le
    (fun s _ ↦ (hp u s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hp u s).hasDerivWithinAt)
    ((hc.mul_const (√(pseudoInner ℝ u u))).continuousOn.integrableOn_Icc) (fun s hs ↦ ?_)
  · rw [integral_mul_const] at hi
    change (∫ s in a..b, √(pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2)) *
      √(pseudoInner ℝ u u) ≤ _
    refine hi.trans_eq ?_
    rw [real_pseudoInner_comm u (ι (γ b) - ι (γ a)), pseudoInner_sub_right]
  · have hc := (hV s (Ioo_subset_Icc_self hs)).sqrt_mul_sqrt_le_inner hW ht
      hu.isFutureCausal
    have he : pseudoInner ℝ (V s) (V s) =
        pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2 := hι.inner_mvfderiv _ _ _
    rw [he] at hc
    simpa only [real_pseudoInner_comm u (V s)] using hc

/-- A straight segment realizes the proper time of its displacement. This identity does
not require a signature or causality assumption. -/
lemma lorentzianLength_lineMap (p v : W) :
    lorentzianLength 𝓘(ℝ, W) (fun s : ℝ ↦ p + s • v) 0 1 = √(pseudoInner ℝ v v) := by
  rw [lorentzianLength_vectorSpace]
  have hd (s : ℝ) : deriv (fun s : ℝ ↦ p + s • v) s = v := by
    simpa using (((hasDerivAt_id s).smul_const v).const_add p).deriv
  simp only [hd]
  simp

/-- Straight causal segments maximize proper time in a Lorentz vector space, including
null separation. The comparison curve may have any increasing parameter interval. -/
lemma lorentzianLength_le_lineMap
    (hW : PseudoInnerProductSpace.coindex W = 1)
    (ht : IsTimelike t) {δ : ℝ → W} (hab : a < b) (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, W) 1 δ)
    (hδt : ∀ s ∈ Icc a b, IsFutureCausal t (velocity 𝓘(ℝ, W) δ s).2) :
    lorentzianLength 𝓘(ℝ, W) δ a b ≤
      lorentzianLength 𝓘(ℝ, W) (fun s : ℝ ↦ δ a + s • (δ b - δ a)) 0 1 := by
  rw [lorentzianLength_lineMap]
  have hι := isIsometricImmersion_continuousLinearMap (n := ∞) (W := W)
    (f := ContinuousLinearMap.id ℝ W) fun u v ↦ rfl
  refine lorentzianLength_le_sqrt_inner_sub (T := fun _ ↦ t) hW ht hι (fun x v hv ↦ ?_) hab hδ hδt
  have h' : IsFutureCausal t (mvfderiv 𝓘(ℝ, W) (ContinuousLinearMap.id ℝ W) x v) := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact (isFutureCausal_tangentSpace_iff x t v).mp hv
  exact h'

end VectorSpace

end PseudoRiemannian
