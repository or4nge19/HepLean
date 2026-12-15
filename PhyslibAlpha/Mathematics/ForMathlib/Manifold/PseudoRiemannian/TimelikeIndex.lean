/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullIndex

/-!
# Index comparison for a non-null normal

On a non-null generator the intrinsic screen is the whole perpendicular
hyperplane.

## i. Overview

The index trace thus uses one fewer direction than the ambient
dimension. No normalization of the initial velocity enters the trace.

## ii. Key results

* `sum_indexForm_smul_parallel_of_nonnull`
* `sum_submanifoldIndexForm_smul_parallel_of_nonnull`
* `exists_submanifoldIndexForm_pos_of_nonnull`

## iii. Table of contents

- A. Index comparison for a non-null normal

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullIndex`
-/

/-!
## A. Index comparison for a non-null normal
-/

public section

open Bundle Set Filter Module MeasureTheory
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {s : Set ℝ} {a b : ℝ}

namespace CovariantDerivative

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

variable {X : ∀ t, TangentSpace I (γ t)} {f : ℝ → ℝ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ (Icc 0 b) t)

variable [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- Trace of the index form in a parallel negative orthonormal frame transverse
to a non-null geodesic. -/
lemma sum_indexForm_smul_parallel_of_nonnull (hm : cov.IsPseudoMetricCompatible) (hb : 0 < b)
    (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (hne : pseudoInner ℝ (T 0) (T 0) ≠ 0)
    (hd : finrank ℝ E = Fintype.card κ + 1)
    {Y : κ → ∀ t, TangentSpace I (γ t)} (hY : ∀ i, cov.IsParallelOn γ (Icc 0 b) (Y i))
    (he : ∀ i j, pseudoInner ℝ (Y i 0) (Y j 0) = if i = j then -1 else 0)
    (hp : ∀ i, pseudoInner ℝ (T 0) (Y i 0) = 0)
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) :
    (∑ i, cov.indexForm γ 0 b (fun t ↦ f t • Y i t) (fun t ↦ f t • Y i t)) =
      (∫ t in (0 : ℝ)..b, f t ^ 2 * cov.ricci (γ t) (T t) (T t)) -
        Fintype.card κ * ∫ t in (0 : ℝ)..b, derivWithin f (Icc 0 b) t ^ 2 :=
  sum_indexForm_smul_parallel_screen hm hb hg
    (by simpa only [ite_eq_right hne] using hd) hY he hp hf

end CovariantDerivative

namespace PseudoRiemannian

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
lemma sum_submanifoldIndexForm_smul_parallel_of_nonnull (hm : cov.IsPseudoMetricCompatible)
    (hb : 0 < b) (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (h0 : velocityWithin I γ (Icc 0 b) 0 = ⟨ι p, k⟩)
    (hk : pseudoInner ℝ k k ≠ 0)
    (hp : ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderiv J I ι p u) = 0)
    (hd : finrank ℝ E = finrank ℝ F + 1)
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
    (by simpa only [ite_eq_right hk] using hd) e he hY hY0 hf

/-- A violation of the weighted Ricci estimate produces a *single* positive-index transverse
field vanishing at the terminal endpoint. Its initial value is tangent to the immersion. -/
lemma exists_submanifoldIndexForm_pos_of_nonnull
    (hm : cov.IsPseudoMetricCompatible) (hb : 0 < b) (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (h0 : velocityWithin I γ (Icc 0 b) 0 = ⟨ι p, k⟩)
    (hk : pseudoInner ℝ k k ≠ 0)
    (hp : ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderiv J I ι p u) = 0)
    (hd : finrank ℝ E = finrank ℝ F + 1)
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
    (by simpa only [ite_eq_right hk] using hd) hneg hf hfb hlt

end IsIsometricImmersion

end PseudoRiemannian
