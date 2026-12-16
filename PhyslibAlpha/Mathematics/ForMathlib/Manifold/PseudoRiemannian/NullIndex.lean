/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.HodgeStar
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.IndexForm
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TrappedSurface

/-!
# The index form on weighted parallel fields along a normal geodesic

With negative unit screen vectors, each weighted parallel field contributes
`-∫ (f')² - ∫ f² ⟪R(E,T)T,E⟫` to the index.

## i. Overview

The sum of the tidal pairings is
`-Ric(T,T)`. The initial endpoint contributes `-f(0)² θ` to the sum.

## ii. Key results

* `CovariantDerivative.indexForm_smul_parallel` evaluates one parallel test field.
* `CovariantDerivative.sum_indexForm_smul_parallel_screen` computes the screen trace.
* `IsIsometricImmersion.exists_submanifoldIndexForm_pos_of_screen` extracts a transverse
  field of positive index from a strict violation of the weighted Ricci estimate.

## iii. Table of contents

- A. The index form on weighted parallel fields along a normal geodesic

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.HodgeStar`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.IndexForm`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TrappedSurface`
-/

/-!
## A. The index form on weighted parallel fields along a normal geodesic
-/

public section

open Bundle Set Filter Module MeasureTheory
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {s : Set ℝ} {a b : ℝ}

namespace PseudoInnerProductSpace

/-- An orthonormal basis for the negative of a negative definite real metric. -/
lemma exists_basis_pseudoInner_eq_neg_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (h : ∀ v : V, v ≠ 0 → pseudoInner ℝ v v < 0) :
    ∃ e : Basis (Fin (finrank ℝ V)) ℝ V,
      ∀ i j, pseudoInner ℝ (e i) (e j) = if i = j then -1 else 0 := by
  obtain ⟨e, he, hn⟩ := exists_basis_isOrthoᵢ_abs_eq_one (V := V)
  refine ⟨e, fun i j ↦ ?_⟩
  split_ifs with hij
  · subst j
    have hi := hn i
    rw [abs_of_neg (h _ (e.ne_zero i))] at hi
    exact neg_eq_iff_eq_neg.mp hi
  · exact he hij

/-- The screen of a non-null vector has codimension one. -/
lemma finrank_nullScreen_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {l : V} (hl : pseudoInner ℝ l l ≠ 0) :
    finrank ℝ (NullScreen l) = finrank ℝ V - 1 := by
  have hn : l ≠ 0 := by rintro rfl; exact hl (pseudoInner_zero_left _)
  have he : screenLine l = ⊥ := by
    refine eq_bot_iff.mpr fun w hw ↦ ?_
    have hw' : (w : V) ∈ Submodule.span ℝ {l} := hw
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hw'
    have hz : pseudoInner ℝ l (w : V) = 0 := mem_orthogonal_span_singleton.mp w.2
    rw [← hr, pseudoInner_smul_right] at hz
    rw [(mul_eq_zero.mp hz).resolve_right hl, zero_smul] at hr
    exact Subtype.ext hr.symm
  have h := LinearMap.BilinForm.finrank_orthogonal (toBilinForm_nondegenerate (E := V)) (ℝ ∙ l)
  rw [finrank_span_singleton hn] at h
  have hq : finrank ℝ (NullScreen l) + finrank ℝ (screenLine l) =
      finrank ℝ (orthogonalHyperplane l) := (screenLine l).finrank_quotient_add_finrank
  have hz : finrank ℝ (screenLine l) = 0 := by rw [he]; simp
  rw [hz, add_zero] at hq
  exact hq.trans h

end PseudoInnerProductSpace

namespace CovariantDerivative

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

variable {X : ∀ t, TangentSpace I (γ t)} {f : ℝ → ℝ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ (Icc 0 b) t)

/-- Evaluation of the index density on a scalar multiple of a parallel field. -/
lemma indexFormIntegrand_smul_parallel {t : ℝ} (ht : t ∈ s)
    (hu : UniqueDiffWithinAt ℝ s t) (hX : cov.IsParallelOn γ s X)
    (hf : DifferentiableWithinAt ℝ f s t) :
    cov.indexFormIntegrand γ s (fun u ↦ f u • X u) (fun u ↦ f u • X u) t =
      derivWithin f s t ^ 2 * pseudoInner ℝ (X t) (X t) -
        f t ^ 2 * pseudoInner ℝ (cov.curvatureTensor (γ t) (X t)
          (velocityWithin I γ s t).2 (velocityWithin I γ s t).2) (X t) := by
  simp only [indexFormIntegrand, cov.covDerivWithin_smul hu (hX.1 t ht) hf, hX.2 t ht,
    smul_zero, zero_add, map_smul, real_pseudoInner_smul_left,
    pseudoInner_smul_right]
  rw [sq, sq]
  simp only [mul_assoc]
  rfl

section Parallel

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- The diagonal curvature pairing with a parallel field is continuous along a geodesic. -/
lemma IsGeodesicOn.continuousOn_tidal_pairing (hg : cov.IsGeodesicOn γ s)
    (hX : cov.IsParallelOn γ s X) :
    ContinuousOn (fun t ↦ pseudoInner ℝ (cov.curvatureTensor (γ t) (X t)
      (velocityWithin I γ s t).2 (velocityWithin I γ s t).2) (X t)) s := by
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    .of_le (n := 1) zero_le_one
  have hT := hg.isParallelOn_velocityWithin.1.continuousOn
  exact cov.continuousOn_inner_curvatureTensor hX.1.continuousOn hT hT hX.1.continuousOn

/-- The index of a test field `f X` for `X` parallel of square `-1` along a geodesic. -/
lemma indexForm_smul_parallel (hb : 0 < b) (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (hX : cov.IsParallelOn γ (Icc 0 b) X)
    (hn : ∀ t ∈ Icc 0 b, pseudoInner ℝ (X t) (X t) = -1)
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) :
    cov.indexForm γ 0 b (fun t ↦ f t • X t) (fun t ↦ f t • X t) =
      -(∫ t in (0 : ℝ)..b, derivWithin f (Icc 0 b) t ^ 2) -
        ∫ t in (0 : ℝ)..b, f t ^ 2 *
          pseudoInner ℝ (cov.curvatureTensor (γ t) (X t) (T t) (T t)) (X t) := by
  have hu := uniqueDiffOn_Icc hb
  have hd := ((hf.continuousOn_derivWithin hu le_rfl).pow 2).neg
  have hc := (hf.continuousOn.pow 2).mul (hg.continuousOn_tidal_pairing hX)
  rw [indexForm, uIcc_of_le hb.le, ← intervalIntegral.integral_neg]
  refine Eq.trans ?_ (intervalIntegral.integral_sub
    (hd.intervalIntegrable_of_Icc hb.le) (hc.intervalIntegrable_of_Icc hb.le))
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hb.le] at ht
  rw [indexFormIntegrand_smul_parallel ht (hu t ht) hX (hf.differentiableOn one_ne_zero t ht),
    hn t ht, mul_neg_one]

end Parallel

variable [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- The sum of the index forms on a weighted parallel screen. No endpoint conditions or
orientation are required for the identity. -/
lemma sum_indexForm_smul_parallel_screen (hm : cov.IsPseudoMetricCompatible) (hb : 0 < b)
    (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (hd : finrank ℝ E = Fintype.card κ +
      if pseudoInner ℝ (T 0) (T 0) = 0 then 2 else 1)
    {Y : κ → ∀ t, TangentSpace I (γ t)} (hY : ∀ i, cov.IsParallelOn γ (Icc 0 b) (Y i))
    (he : ∀ i j, pseudoInner ℝ (Y i 0) (Y j 0) = if i = j then -1 else 0)
    (hp : ∀ i, pseudoInner ℝ (T 0) (Y i 0) = 0)
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) :
    (∑ i, cov.indexForm γ 0 b (fun t ↦ f t • Y i t) (fun t ↦ f t • Y i t)) =
      (∫ t in (0 : ℝ)..b, f t ^ 2 * cov.ricci (γ t) (T t) (T t)) -
        Fintype.card κ * ∫ t in (0 : ℝ)..b, derivWithin f (Icc 0 b) t ^ 2 := by
  have h0 := left_mem_Icc.mpr hb.le
  have hT := hg.isParallelOn_velocityWithin
  have hgram (t : ℝ) (ht : t ∈ Icc 0 b) (i j : κ) :
      pseudoInner ℝ (Y i t) (Y j t) = if i = j then -1 else 0 :=
    (hm.inner_eq_of_isParallelOn ordConnected_Icc (hY i) (hY j) h0 ht).trans (he i j)
  let L (i : κ) (t : ℝ) := f t ^ 2 *
    pseudoInner ℝ (cov.curvatureTensor (γ t) (Y i t) (T t) (T t)) (Y i t)
  have hL (i : κ) : IntervalIntegrable (L i) volume 0 b :=
    ((hf.continuousOn.pow 2).mul
      (hg.continuousOn_tidal_pairing (hY i))).intervalIntegrable_of_Icc hb.le
  have hsum : (∑ i, ∫ t in (0 : ℝ)..b, L i t) =
      -(∫ t in (0 : ℝ)..b, f t ^ 2 * cov.ricci (γ t) (T t) (T t)) := by
    rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hL i),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hb.le] at ht
    have ht0 : pseudoInner ℝ (T t) (T t) = pseudoInner ℝ (T 0) (T 0) :=
      hm.inner_eq_of_isParallelOn ordConnected_Icc hT hT h0 ht
    have hp' (i : κ) :=
      (hm.inner_eq_of_isParallelOn ordConnected_Icc hT (hY i) h0 ht).trans (hp i)
    simp only [L, ← Finset.mul_sum, ← mul_neg]
    split_ifs at hd with hnull
    · exact congrArg (f t ^ 2 * ·) (neg_eq_iff_eq_neg.mp
        (ricci_eq_neg_sum_screen hm (ht0.trans hnull) hd (hgram t ht) hp').symm)
    have hcard : Fintype.card κ = finrank ℝ (NullScreen (T t)) := by
      have hE : finrank ℝ (TangentSpace I (velocityWithin I γ (Icc 0 b) t).proj) =
          finrank ℝ E := rfl
      rw [finrank_nullScreen_of_ne_zero (ht0.trans_ne hnull), hE, hd, Nat.add_sub_cancel]
    have heq := ricci_eq_sum_screen hm hcard (ε := fun _ ↦ -1)
      (fun _ ↦ by norm_num) (hgram t ht) hp'
    simp only [div_neg, div_one, Finset.sum_neg_distrib] at heq
    exact congrArg (f t ^ 2 * ·) (neg_eq_iff_eq_neg.mp heq.symm)
  simp_rw [fun i ↦ indexForm_smul_parallel hb hg (hY i)
    (fun t ht ↦ (hgram t ht i i).trans (ite_eq_left rfl)) hf]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
  ring

/-- The screen trace for a null central velocity, including zero. -/
lemma sum_indexForm_smul_parallel (hm : cov.IsPseudoMetricCompatible) (hb : 0 < b)
    (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (hnull : pseudoInner ℝ (T 0) (T 0) = 0)
    (hd : finrank ℝ E = Fintype.card κ + 2)
    {Y : κ → ∀ t, TangentSpace I (γ t)} (hY : ∀ i, cov.IsParallelOn γ (Icc 0 b) (Y i))
    (he : ∀ i j, pseudoInner ℝ (Y i 0) (Y j 0) = if i = j then -1 else 0)
    (hp : ∀ i, pseudoInner ℝ (T 0) (Y i 0) = 0)
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) :
    (∑ i, cov.indexForm γ 0 b (fun t ↦ f t • Y i t) (fun t ↦ f t • Y i t)) =
      (∫ t in (0 : ℝ)..b, f t ^ 2 * cov.ricci (γ t) (T t) (T t)) -
        Fintype.card κ * ∫ t in (0 : ℝ)..b, derivWithin f (Icc 0 b) t ^ 2 :=
  sum_indexForm_smul_parallel_screen hm hb hg
    (by simpa only [ite_eq_left hnull] using hd) hY he hp hf

end CovariantDerivative

/-- A scalar multiple of a section along a curve has the common differentiability order
of its factors. -/
lemma ContMDiffWithinAt.smul_section_along [IsManifold I 1 M] {n : ℕ∞ω} {f : ℝ → ℝ}
    {X : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hf : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) n f s t)
    (hX : ContMDiffWithinAt 𝓘(ℝ) I.tangent n
      (fun u ↦ (⟨γ u, X u⟩ : TangentBundle I M)) s t) :
    ContMDiffWithinAt 𝓘(ℝ) I.tangent n
      (fun u ↦ (⟨γ u, f u • X u⟩ : TangentBundle I M)) s t := by
  rw [contMDiffWithinAt_totalSpace_iff] at hX ⊢
  let e := trivializationAt E (TangentSpace I : M → Type _) (γ t)
  have he : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
  refine ⟨hX.1, (hf.smul hX.2).congr_of_eventuallyEq ?_ ((e.linear ℝ he).2 _ _)⟩
  have hc : ContinuousWithinAt γ s t := hX.1.continuousWithinAt
  filter_upwards [hc.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds he)] with u hu
  exact (e.linear ℝ hu).2 _ _

namespace PseudoRiemannian

section Fibres

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] {p q : M}
  {v w : TangentSpace I p} {v' w' : TangentSpace I q}

/-- Simultaneous transport of the two arguments of a metric pairing along an equality of
tangent vectors in the total space. -/
lemma pseudoInner_eq_of_tangentBundle_eq
    (hv : (⟨p, v⟩ : TangentBundle I M) = ⟨q, v'⟩)
    (hw : (⟨p, w⟩ : TangentBundle I M) = ⟨q, w'⟩) :
    pseudoInner ℝ v w = pseudoInner ℝ v' w' := by
  have hpq : p = q := congrArg TotalSpace.proj hv
  subst q
  rw [TotalSpace.mk_inj.mp hv, TotalSpace.mk_inj.mp hw]

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- Fibrewise multiplication respects an endpoint equality in the tangent bundle. -/
lemma tangentBundle_smul_eq_of_eq (c : ℝ)
    (hv : (⟨p, v⟩ : TangentBundle I M) = ⟨q, v'⟩) :
    (⟨p, c • v⟩ : TangentBundle I M) = ⟨q, c • v'⟩ :=
  congrArg (fun z : TangentBundle I M ↦ (⟨z.proj, c • z.2⟩ : TangentBundle I M)) hv

end Fibres

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [∀ p : N, PseudoInnerProductSpace ℝ (TangentSpace J p)] {ι : N → M}

namespace IsIsometricImmersion

variable (h : IsIsometricImmersion J I 2 ι) {p : N} {k : TangentSpace I (ι p)}
  {f : ℝ → ℝ}

local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ (Icc 0 b) t)

/-- The full trace identity for the index form with a moving initial endpoint. The velocity
and the parallel fields have initial values specified in the total space of the tangent bundle.
The source basis has negative unit squares. -/
lemma sum_submanifoldIndexForm_smul_parallel_screen (hm : cov.IsPseudoMetricCompatible)
    (hb : 0 < b) (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (h0 : velocityWithin I γ (Icc 0 b) 0 = ⟨ι p, k⟩)
    (hp : ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderiv J I ι p u) = 0)
    (hd : finrank ℝ E = finrank ℝ F + if pseudoInner ℝ k k = 0 then 2 else 1)
    (e : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace J p))
    (he : ∀ i j, pseudoInner ℝ (e i) (e j) = if i = j then -1 else 0)
    {Y : Fin (finrank ℝ F) → ∀ t, TangentSpace I (γ t)}
    (hY : ∀ i, cov.IsParallelOn γ (Icc 0 b) (Y i))
    (hY0 : ∀ i, (⟨γ 0, Y i 0⟩ : TangentBundle I M) = ⟨ι p, mfderiv J I ι p (e i)⟩)
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) :
    (∑ i, h.submanifoldIndexForm cov p k γ 0 b (f 0 • e i) (f 0 • e i)
      (fun t ↦ f t • Y i t) (fun t ↦ f t • Y i t)) =
      (∫ t in (0 : ℝ)..b, f t ^ 2 * cov.ricci (γ t) (T t) (T t)) -
        finrank ℝ F * (∫ t in (0 : ℝ)..b, derivWithin f (Icc 0 b) t ^ 2) -
        f 0 ^ 2 * h.nullExpansion cov p k := by
  have hdim : finrank ℝ E = Fintype.card (Fin (finrank ℝ F)) +
      if pseudoInner ℝ (T 0) (T 0) = 0 then 2 else 1 := by
    have heq : pseudoInner ℝ (T 0) (T 0) = pseudoInner ℝ k k :=
      pseudoInner_eq_of_tangentBundle_eq h0 h0
    rwa [Fintype.card_fin, heq]
  have hgram (i j : Fin (finrank ℝ F)) :
      pseudoInner ℝ (Y i 0) (Y j 0) = if i = j then -1 else 0 :=
    (pseudoInner_eq_of_tangentBundle_eq (hY0 i) (hY0 j)).trans
      ((h.inner_mfderiv p (e i) (e j)).trans (he i j))
  have hs := sum_indexForm_smul_parallel_screen hm hb hg hdim hY hgram
    (fun i ↦ (pseudoInner_eq_of_tangentBundle_eq h0 (hY0 i)).trans (hp (e i))) hf
  simp only [submanifoldIndexForm, Finset.sum_sub_distrib, hs, Fintype.card_fin,
    h.nullExpansion_eq_sum cov e he k]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (h.secondFundamentalFormAt_apply cov k _ _).trans ?_
  rw [map_smul, map_smul, smul_apply]
  have hpair (w : TangentSpace I (ι p)) :
      pseudoInner ℝ (f 0 • f 0 • w) k = f 0 ^ 2 * pseudoInner ℝ w k := by
    rw [real_pseudoInner_smul_left, real_pseudoInner_smul_left, sq, mul_assoc]
  exact hpair (h.shapeTensor cov p (e i) (e i))

/-- The moving endpoint trace for a null normal in codimension two. -/
lemma sum_submanifoldIndexForm_smul_parallel (hm : cov.IsPseudoMetricCompatible)
    (hb : 0 < b) (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (h0 : velocityWithin I γ (Icc 0 b) 0 = ⟨ι p, k⟩)
    (hk : pseudoInner ℝ k k = 0)
    (hp : ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderiv J I ι p u) = 0)
    (hd : finrank ℝ E = finrank ℝ F + 2)
    (e : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace J p))
    (he : ∀ i j, pseudoInner ℝ (e i) (e j) = if i = j then -1 else 0)
    {Y : Fin (finrank ℝ F) → ∀ t, TangentSpace I (γ t)}
    (hY : ∀ i, cov.IsParallelOn γ (Icc 0 b) (Y i))
    (hY0 : ∀ i, (⟨γ 0, Y i 0⟩ : TangentBundle I M) = ⟨ι p, mfderiv J I ι p (e i)⟩)
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) :
    (∑ i, h.submanifoldIndexForm cov p k γ 0 b (f 0 • e i) (f 0 • e i)
      (fun t ↦ f t • Y i t) (fun t ↦ f t • Y i t)) =
      (∫ t in (0 : ℝ)..b, f t ^ 2 * cov.ricci (γ t) (T t) (T t)) -
        finrank ℝ F * (∫ t in (0 : ℝ)..b, derivWithin f (Icc 0 b) t ^ 2) -
        f 0 ^ 2 * h.nullExpansion cov p k :=
  sum_submanifoldIndexForm_smul_parallel_screen h hm hb hg h0 hp
    (by simpa only [ite_eq_left hk] using hd) e he hY hY0 hf

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [FiniteDimensional ℝ F] [IsManifold J 2 N]
  [∀ p : N, PseudoInnerProductSpace ℝ (TangentSpace J p)] in
/-- Parallel transport of the immersed basis, with the initial identification made in the
tangent bundle. -/
lemma exists_isParallelOn_mfderiv {κ : Type*} (hb : 0 < b)
    (hg : cov.IsGeodesicOn γ (Icc 0 b)) (h0 : γ 0 = ι p) (e : κ → TangentSpace J p) :
    ∃ Y : κ → ∀ t, TangentSpace I (γ t),
      (∀ i, cov.IsParallelOn γ (Icc 0 b) (Y i)) ∧
        ∀ i, (⟨γ 0, Y i 0⟩ : TangentBundle I M) = ⟨ι p, mfderiv J I ι p (e i)⟩ := by
  have : ContMDiffCovariantDerivative cov 0 :=
    cov.contMDiffCovariantDerivative_zero_of_one
  let v (i : κ) := cast (congrArg (TangentSpace I) h0.symm) (mfderiv J I ι p (e i))
  obtain ⟨Y, hY, hY0⟩ := cov.exists_isParallelOn_family ordConnected_Icc
    (hg.contMDiffOn_one (uniqueDiffOn_Icc hb)) (left_mem_Icc.mpr hb.le) v
  refine ⟨Y, hY, fun i ↦ ?_⟩
  rw [hY0]
  exact TotalSpace.mk_cast h0.symm _

/-- A violation of the weighted Ricci estimate produces a *single* positive-index transverse
field vanishing at the terminal endpoint. Its initial value is tangent to the immersion. -/
lemma exists_submanifoldIndexForm_pos_of_screen
    (hm : cov.IsPseudoMetricCompatible) (hb : 0 < b) (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (h0 : velocityWithin I γ (Icc 0 b) 0 = ⟨ι p, k⟩)
    (hp : ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderiv J I ι p u) = 0)
    (hd : finrank ℝ E = finrank ℝ F + if pseudoInner ℝ k k = 0 then 2 else 1)
    (hneg : ∀ u : TangentSpace J p, u ≠ 0 → pseudoInner ℝ u u < 0)
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (hfb : f b = 0)
    (hlt : f 0 ^ 2 * h.nullExpansion cov p k +
      finrank ℝ F * (∫ t in (0 : ℝ)..b, derivWithin f (Icc 0 b) t ^ 2) <
        ∫ t in (0 : ℝ)..b, f t ^ 2 * cov.ricci (γ t) (T t) (T t)) :
    ∃ (V : ∀ t, TangentSpace I (γ t)) (u : TangentSpace J p),
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (Icc 0 b) ∧
      (⟨γ 0, V 0⟩ : TangentBundle I M) = ⟨ι p, mfderiv J I ι p u⟩ ∧ V b = 0 ∧
      (∀ t ∈ Icc 0 b, pseudoInner ℝ (V t) (T t) = 0) ∧
      0 < h.submanifoldIndexForm cov p k γ 0 b u u V V := by
  obtain ⟨e, he⟩ := exists_basis_pseudoInner_eq_neg_one hneg
  obtain ⟨Y, hY, hY0⟩ := exists_isParallelOn_mfderiv hb hg
    (ι := ι) (p := p) (congrArg TotalSpace.proj h0) e
  have hsum := h.sum_submanifoldIndexForm_smul_parallel_screen hm hb hg h0 hp hd
    e he hY hY0 hf
  have hpos := sub_pos.mpr (lt_sub_iff_add_lt.mpr hlt)
  rw [← hsum] at hpos
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (f := fun _ ↦ (0 : ℝ))
    (s := Finset.univ) (g := fun i ↦ h.submanifoldIndexForm cov p k γ 0 b
      (f 0 • e i) (f 0 • e i) (fun t ↦ f t • Y i t) (fun t ↦ f t • Y i t))
    (by simpa only [Finset.sum_const_zero] using! hpos)
  refine ⟨fun t ↦ f t • Y i t, f 0 • e i, ?_, ?_, by simp only [hfb, zero_smul], ?_, hi⟩
  · have : ContMDiffCovariantDerivative cov 0 :=
      cov.contMDiffCovariantDerivative_zero_of_one
    have hγ := hg.contMDiffOn_one (uniqueDiffOn_Icc hb)
    have : IsManifold I (↑(0 : ℕ∞) + (1 : ℕ∞ω)) M := by simp; infer_instance
    have : ContMDiffVectorBundle (↑(0 : ℕ∞) + (1 : ℕ∞ω)) E (TangentSpace I : M → Type _) I := by
      simp only [WithTop.coe_zero, zero_add]
      infer_instance
    have hX := (hY i).contMDiffOn (r := 0) ordConnected_Icc (by simpa using hγ)
    simp at hX
    intro t ht
    have hc : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) 1 f (Icc 0 b) t :=
      contMDiffWithinAt_iff_contDiffWithinAt.mpr (hf t ht)
    exact hc.smul_section_along (hX t ht)
  · rw [map_smul]
    exact tangentBundle_smul_eq_of_eq (f 0) (hY0 i)
  · intro t ht
    have hy := (hm.inner_eq_of_isParallelOn ordConnected_Icc hg.isParallelOn_velocityWithin
      (hY i) (left_mem_Icc.mpr hb.le) ht).trans
        ((pseudoInner_eq_of_tangentBundle_eq h0 (hY0 i)).trans (hp (e i)))
    let v : TangentSpace I (γ t) := T t
    suffices pseudoInner ℝ (f t • Y i t) v = 0 from this
    have hh : pseudoInner ℝ v (Y i t) = 0 := hy
    rw [real_pseudoInner_smul_left, real_pseudoInner_comm, hh, mul_zero]

/-- A violation of the weighted Ricci estimate along a null normal gives positive index. -/
lemma exists_submanifoldIndexForm_pos_of_integral_ricci_gt
    (hm : cov.IsPseudoMetricCompatible) (hb : 0 < b) (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (h0 : velocityWithin I γ (Icc 0 b) 0 = ⟨ι p, k⟩)
    (hk : pseudoInner ℝ k k = 0)
    (hp : ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderiv J I ι p u) = 0)
    (hd : finrank ℝ E = finrank ℝ F + 2)
    (hneg : ∀ u : TangentSpace J p, u ≠ 0 → pseudoInner ℝ u u < 0)
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (hfb : f b = 0)
    (hlt : f 0 ^ 2 * h.nullExpansion cov p k +
      finrank ℝ F * (∫ t in (0 : ℝ)..b, derivWithin f (Icc 0 b) t ^ 2) <
        ∫ t in (0 : ℝ)..b, f t ^ 2 * cov.ricci (γ t) (T t) (T t)) :
    ∃ (V : ∀ t, TangentSpace I (γ t)) (u : TangentSpace J p),
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (Icc 0 b) ∧
      (⟨γ 0, V 0⟩ : TangentBundle I M) = ⟨ι p, mfderiv J I ι p u⟩ ∧ V b = 0 ∧
      (∀ t ∈ Icc 0 b, pseudoInner ℝ (V t) (T t) = 0) ∧
      0 < h.submanifoldIndexForm cov p k γ 0 b u u V V :=
  exists_submanifoldIndexForm_pos_of_screen h hm hb hg h0 hp
    (by simpa only [ite_eq_left hk] using hd) hneg hf hfb hlt

end IsIsometricImmersion

end PseudoRiemannian

namespace PseudoRiemannian

/-- The Dirichlet integral of the affine test function with values `1` and `0` at the ends. -/
lemma integral_sq_derivWithin_one_sub_div (hb : 0 < b) :
    (∫ t in (0 : ℝ)..b, derivWithin (fun x ↦ 1 - x / b) (Icc 0 b) t ^ 2) = 1 / b := by
  calc
    _ = ∫ _ in (0 : ℝ)..b, (-(1 / b)) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hb.le] at ht
      rw [derivWithin_const_sub, derivWithin_div_const,
        derivWithin_id' t (Icc 0 b) (uniqueDiffOn_Icc hb t ht)]
    _ = _ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp

/-- Under nonnegative Ricci curvature on the open segment, the linear test violates the
weighted estimate strictly beyond the comparison time. Endpoints do not enter the sign test. -/
lemma linear_test_lt_of_affine_time_gt {R : ℝ → ℝ} {θ d : ℝ}
    (hb : 0 < b) (hθ : θ < 0) (hR : ∀ t ∈ Ioo 0 b, 0 ≤ R t) (ht : -d / θ < b) :
    (1 - 0 / b) ^ 2 * θ +
      d * (∫ t in (0 : ℝ)..b, derivWithin (fun x ↦ 1 - x / b) (Icc 0 b) t ^ 2) <
        ∫ t in (0 : ℝ)..b, (1 - t / b) ^ 2 * R t := by
  have hn : 0 ≤ ∫ t in (0 : ℝ)..b, (1 - t / b) ^ 2 * R t := by
    rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun t h ↦ mul_nonneg (sq_nonneg _) (hR t h)
  rw [zero_div, sub_zero, one_pow, one_mul, integral_sq_derivWithin_one_sub_div hb,
    ← mul_div_assoc, mul_one]
  refine lt_of_lt_of_le ?_ hn
  rw [div_lt_iff_of_neg hθ] at ht
  have hd : d / b < -θ := (div_lt_iff₀ hb).mpr (by linarith)
  linarith

end PseudoRiemannian
