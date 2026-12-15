/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Extend
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.MetricSpace.Ultra.Completion

/-!
# `t`-orthogonal families and Schauder bases of ultrametric normed spaces

A family `e : ι → X` in a normed space over a normed field is _`t`-orthogonal_ when every finite
linear combination dominates each of its terms up to the factor `t`:
`t * (‖l i‖ * ‖e i‖) ≤ ‖∑ j, l j • e j‖`.

## i. Overview

For `t = 1` this is orthogonality in van Rooij's sense.

The file proves the non-archimedean Gram–Schmidt theorem: an ultrametric normed space with a
countable set of dense span, over a complete field, has, for every `0 < t < 1`, a
`t`-orthogonal family with dense span, and hence an unconditional Schauder basis whose
coordinates obey `‖coord i y‖ * ‖e i‖ ≤ t⁻¹ * ‖y‖`. The space itself is not assumed complete,
nor finite-dimensional, and the field is not assumed ultrametric (it is, as soon as `X ≠ 0`).

* `TOrthogonal`: the `t`-orthogonality predicate, with its coefficient functionals
  `TOrthogonal.spanCoord` on the span and `TOrthogonal.coord` on the whole space.
* `TOrthogonal.toUnconditionalSchauderBasis`: a `t`-orthogonal family of nonzero vectors with
  dense span, as an unconditional Schauder basis with coordinate bound `t⁻¹`.

## ii. Key results

* `exists_riesz_coset`: Riesz's lemma with the witness kept inside a prescribed coset `x + D`;
  Mathlib's `riesz_lemma` gives the same bound for a point chosen by its proof.
* `tOrthogonal_of_riesz`: a sequence obtained by successive Riesz steps over an increasing chain
  of subspaces is `t`-orthogonal for `t` below all partial products of the rates, in an
  ultrametric space.
* `exists_unconditionalSchauderBasis_of_countable_dense_span`,
  `exists_unconditionalSchauderBasis_of_separableSpace`: **non-archimedean Gram–Schmidt**.
* `not_nonempty_unconditionalSchauderBasis_nat_of_finiteDimensional`: in finite dimension there is
  no `ℕ`-indexed basis, which is why Gram–Schmidt indexes its basis by a subset of `ℕ`.
* `UniformSpace.Completion.isEmpty_unconditionalSchauderBasis_of_not_completeSpace`: over an
  incomplete ultrametric field, the completion of `𝕜` has a one-point set of dense span and no
  Schauder basis, so Gram–Schmidt needs a complete field.

## iii. Table of contents

- A. `t`-orthogonal families and Schauder bases of ultrametric normed spaces
- B. Riesz chains
- C. The greedy Gram–Schmidt recursion
- D. Non-archimedean Gram–Schmidt
- E. Sharpness

## iv. References

* A. C. M. van Rooij, *Non-Archimedean Functional Analysis*, Dekker 1978.
-/

/-!
## A. `t`-orthogonal families and Schauder bases of ultrametric normed spaces
-/

@[expose] public section

open Filter Topology

section Riesz

variable {𝕜 : Type*} [NormedField 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Riesz's lemma inside a coset.** For a closed subspace `D`, a point `x ∉ D` and `s < 1`
there is a `d ∈ D` such that `x - d` is at distance at least `s * ‖x - d‖` from `D`.
`riesz_lemma` gives the same bound for a point chosen by its proof; here the point is prescribed
modulo `D`, which is what a greedy orthogonalisation needs. -/
lemma exists_riesz_coset {D : Submodule 𝕜 X} (hD : IsClosed (D : Set X)) {x : X} (hx : x ∉ D)
    {s : ℝ} (hs : s < 1) : ∃ d ∈ D, x - d ∉ D ∧ ∀ y ∈ D, s * ‖x - d‖ ≤ ‖x - d - y‖ := by
  have hne : (D : Set X).Nonempty := ⟨0, D.zero_mem⟩
  have hδ : 0 < Metric.infDist x (D : Set X) :=
    lt_of_le_of_ne Metric.infDist_nonneg fun h ↦ hx ((hD.mem_iff_infDist_zero hne).2 h.symm)
  rcases le_or_gt s 0 with hs0 | hs0
  · exact ⟨0, D.zero_mem, by simpa using hx, fun y _ ↦
      (mul_nonpos_of_nonpos_of_nonneg hs0 (norm_nonneg _)).trans (norm_nonneg _)⟩
  · set δ := Metric.infDist x (D : Set X)
    have hlt : δ < δ / s := by rw [lt_div_iff₀ hs0]; nlinarith
    obtain ⟨d, hd, hdlt⟩ := (Metric.infDist_lt_iff hne).1 hlt
    refine ⟨d, hd, fun hmem ↦ hx (by simpa using D.add_mem hmem hd), fun y hy ↦ ?_⟩
    have h1 : δ ≤ ‖x - d - y‖ := by
      have h2 := Metric.infDist_le_dist_of_mem (x := x) (D.add_mem hd hy)
      rw [dist_eq_norm] at h2
      simpa [sub_sub] using h2
    have h3 : ‖x - d‖ < δ / s := by rwa [dist_eq_norm] at hdlt
    calc s * ‖x - d‖ ≤ s * (δ / s) := by gcongr
      _ = δ := by field_simp
      _ ≤ ‖x - d - y‖ := h1

end Riesz

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {ι : Type*}

variable (𝕜) in
/-- A family `e : ι → X` is `t`-orthogonal when every finite linear combination dominates each of
its terms up to the factor `t`. For `t = 1` this is van Rooij's orthogonality. -/
def TOrthogonal (t : ℝ) (e : ι → X) : Prop :=
  ∀ (l : ι →₀ 𝕜) (i : ι), t * (‖l i‖ * ‖e i‖) ≤ ‖Finsupp.linearCombination 𝕜 e l‖

/-- The continuous linear inclusion of a dense subspace has dense range. -/
lemma Submodule.denseRange_subtypeL {S : Submodule 𝕜 X} (hd : Dense (S : Set X)) :
    DenseRange S.subtypeL := by
  simpa [DenseRange, Submodule.coe_subtypeL, Subtype.range_coe] using hd

namespace TOrthogonal

variable {t : ℝ} {e : ι → X}

/-- A `t`-orthogonal family of nonzero vectors is linearly independent. -/
lemma linearIndependent (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0) :
    LinearIndependent 𝕜 e := by
  rw [linearIndependent_iff]
  intro l hl
  ext i
  have h1 := h l i
  rw [hl, norm_zero] at h1
  have h2 : ‖l i‖ * ‖e i‖ ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) ht
  have h3 : 0 < ‖e i‖ := norm_pos_iff.2 (he i)
  have h4 : ‖l i‖ ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) h3
  simpa using le_antisymm h4 (norm_nonneg _)

/-- The restriction of a `t`-orthogonal family along an injection is `t`-orthogonal. -/
lemma comp_injective (h : TOrthogonal 𝕜 t e) {κ : Type*} {f : κ → ι}
    (hf : Function.Injective f) : TOrthogonal 𝕜 t (e ∘ f) := by
  intro l j
  have h1 := h (l.mapDomain f) (f j)
  rwa [Finsupp.mapDomain_apply_of_injective hf, Finsupp.linearCombination_mapDomain] at h1

/-- `t`-orthogonality bounds the coefficients of a vector of the span by its norm. -/
lemma norm_repr_le (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0) (i : ι)
    (y : Submodule.span 𝕜 (Set.range e)) :
    ‖(h.linearIndependent ht he).repr y i‖ ≤ (t * ‖e i‖)⁻¹ * ‖y‖ := by
  have hrepr := (h.linearIndependent ht he).linearCombination_repr y
  have key := h ((h.linearIndependent ht he).repr y) i
  rw [hrepr] at key
  have hei : 0 < ‖e i‖ := norm_pos_iff.2 (he i)
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc ‖(h.linearIndependent ht he).repr y i‖ * (t * ‖e i‖)
      = t * (‖(h.linearIndependent ht he).repr y i‖ * ‖e i‖) := by ring
    _ ≤ ‖(y : X)‖ := key
    _ = ‖y‖ := rfl

/-- The `i`-th coefficient functional on the span of a `t`-orthogonal family, of norm at most
`(t * ‖e i‖)⁻¹`. The field is not assumed complete here. -/
noncomputable def spanCoord (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0) (i : ι) :
    Submodule.span 𝕜 (Set.range e) →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous ((Finsupp.lapply i).comp (h.linearIndependent ht he).repr)
    (t * ‖e i‖)⁻¹ fun y ↦ h.norm_repr_le ht he i y

lemma spanCoord_apply (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0) (i : ι)
    (y : Submodule.span 𝕜 (Set.range e)) :
    h.spanCoord ht he i y = (h.linearIndependent ht he).repr y i := rfl

lemma norm_spanCoord_le (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0) (i : ι) :
    ‖h.spanCoord ht he i‖ ≤ (t * ‖e i‖)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

variable [CompleteSpace 𝕜]

/-- The `i`-th coefficient functional of a `t`-orthogonal family on the whole space, the
continuous extension of `spanCoord` across the closure of the span. Its value off that closure
is arbitrary, so every lemma about it asks for a dense span. -/
noncomputable def coord (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0) (i : ι) :
    X →L[𝕜] 𝕜 :=
  (h.spanCoord ht he i).extend (Submodule.span 𝕜 (Set.range e)).subtypeL

lemma coord_coe (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) (i : ι)
    (y : Submodule.span 𝕜 (Set.range e)) :
    h.coord ht he i (y : X) = (h.linearIndependent ht he).repr y i :=
  ContinuousLinearMap.extend_eq (h.spanCoord ht he i) (Submodule.denseRange_subtypeL hd)
    isUniformEmbedding_subtype_val.isUniformInducing y

lemma norm_coord_le (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) (i : ι) :
    ‖h.coord ht he i‖ ≤ (t * ‖e i‖)⁻¹ :=
  (ContinuousLinearMap.opNorm_extend_le (f := h.spanCoord ht he i)
      (e := (Submodule.span 𝕜 (Set.range e)).subtypeL) (N := 1) (Submodule.denseRange_subtypeL hd)
      fun x ↦ by simp).trans (by simpa using h.norm_spanCoord_le ht he i)

@[simp]
lemma coord_apply_self (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) (i : ι) :
    h.coord ht he i (e i) = 1 := by
  have hmem : e i ∈ Submodule.span 𝕜 (Set.range e) := Submodule.subset_span ⟨i, rfl⟩
  rw [show e i = ((⟨e i, hmem⟩ : Submodule.span 𝕜 (Set.range e)) : X) from rfl,
    h.coord_coe ht he hd, (h.linearIndependent ht he).repr_eq_single i ⟨e i, hmem⟩ rfl]
  simp

lemma coord_apply_of_ne (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) {i j : ι} (hij : i ≠ j) :
    h.coord ht he i (e j) = 0 := by
  have hmem : e j ∈ Submodule.span 𝕜 (Set.range e) := Submodule.subset_span ⟨j, rfl⟩
  rw [show e j = ((⟨e j, hmem⟩ : Submodule.span 𝕜 (Set.range e)) : X) from rfl,
    h.coord_coe ht he hd, (h.linearIndependent ht he).repr_eq_single j ⟨e j, hmem⟩ rfl]
  simp [Ne.symm hij]

/-- The uniform bound `‖coord i y‖ * ‖e i‖ ≤ t⁻¹ * ‖y‖`: the constant does not depend on `i`,
although the norm of `coord i` alone does. -/
lemma norm_coord_mul_norm_le (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) (i : ι) (y : X) :
    ‖h.coord ht he i y‖ * ‖e i‖ ≤ t⁻¹ * ‖y‖ := by
  have hei : 0 < ‖e i‖ := norm_pos_iff.2 (he i)
  have h1 : ‖h.coord ht he i y‖ ≤ (t * ‖e i‖)⁻¹ * ‖y‖ :=
    ((h.coord ht he i).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (h.norm_coord_le ht he hd i) (norm_nonneg y))
  calc ‖h.coord ht he i y‖ * ‖e i‖ ≤ ((t * ‖e i‖)⁻¹ * ‖y‖) * ‖e i‖ := by gcongr
    _ = t⁻¹ * ‖y‖ := by field_simp

/-- The expansion of a vector in a `t`-orthogonal family with dense span converges to it,
unconditionally. `X` is not assumed complete: the partial sums are compared with `y`
directly, and the comparison is where `IsUltrametricDist X` is used. -/
lemma hasSum_coord [IsUltrametricDist X] (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (ht1 : t ≤ 1)
    (he : ∀ i, e i ≠ 0) (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) (y : X) :
    HasSum (fun i ↦ h.coord ht he i y • e i) y := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, hzmem, hz⟩ : ∃ z ∈ (Submodule.span 𝕜 (Set.range e) : Set X), ‖y - z‖ < t * ε := by
    obtain ⟨z, hzmem, hz⟩ := Metric.mem_closure_iff.1 (hd.closure_eq ▸ Set.mem_univ y)
      (t * ε) (by positivity)
    exact ⟨z, hzmem, by rwa [dist_eq_norm] at hz⟩
  set z' : Submodule.span 𝕜 (Set.range e) := ⟨z, hzmem⟩
  set l := (h.linearIndependent ht he).repr z'
  refine ⟨l.support, fun B hB ↦ ?_⟩
  have h1 : z = ∑ i ∈ l.support, l i • e i := by
    have h2 := (h.linearIndependent ht he).linearCombination_repr z'
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h2
    exact h2.symm
  have hzsum : z = ∑ i ∈ B, h.coord ht he i z • e i :=
    calc z = ∑ i ∈ l.support, l i • e i := h1
      _ = ∑ i ∈ B, l i • e i := Finset.sum_subset hB fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.1 hi, zero_smul]
      _ = ∑ i ∈ B, h.coord ht he i z • e i := Finset.sum_congr rfl fun i _ ↦ by
          rw [show z = (z' : X) from rfl, h.coord_coe ht he hd i]
  have hdiff : ∑ i ∈ B, h.coord ht he i y • e i - y
      = ∑ i ∈ B, h.coord ht he i (y - z) • e i - (y - z) := by
    simp only [map_sub, sub_smul, Finset.sum_sub_distrib]
    rw [← hzsum]
    abel
  have hb : ‖∑ i ∈ B, h.coord ht he i (y - z) • e i‖ ≤ t⁻¹ * ‖y - z‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ ↦ by
      rw [norm_smul]
      exact h.norm_coord_mul_norm_le ht he hd i _
  have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht1
  rw [dist_eq_norm, hdiff]
  calc ‖∑ i ∈ B, h.coord ht he i (y - z) • e i - (y - z)‖
      ≤ max ‖∑ i ∈ B, h.coord ht he i (y - z) • e i‖ ‖y - z‖ := by
        have h3 := IsUltrametricDist.norm_add_le_max
          (∑ i ∈ B, h.coord ht he i (y - z) • e i) (-(y - z))
        rwa [norm_neg, ← sub_eq_add_neg] at h3
    _ ≤ t⁻¹ * ‖y - z‖ := max_le hb (le_mul_of_one_le_left (norm_nonneg _) hinv)
    _ < t⁻¹ * (t * ε) := by gcongr
    _ = ε := by field_simp

/-- A `t`-orthogonal family of nonzero vectors with dense span in an ultrametric normed space
over a complete field is an unconditional Schauder basis. -/
noncomputable def toUnconditionalSchauderBasis [IsUltrametricDist X] (h : TOrthogonal 𝕜 t e)
    (ht : 0 < t) (ht1 : t ≤ 1) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) :
    UnconditionalSchauderBasis ι 𝕜 X where
  basis := e
  coord := h.coord ht he
  ortho i j := by
    rcases eq_or_ne i j with rfl | hij
    · simp [h.coord_apply_self ht he hd]
    · simp [h.coord_apply_of_ne ht he hd hij, Ne.symm hij]
  expansion y := h.hasSum_coord ht ht1 he hd y

@[simp]
lemma coe_toUnconditionalSchauderBasis [IsUltrametricDist X] (h : TOrthogonal 𝕜 t e)
    (ht : 0 < t) (ht1 : t ≤ 1) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) :
    ⇑(h.toUnconditionalSchauderBasis ht ht1 he hd) = e := rfl

@[simp]
lemma toUnconditionalSchauderBasis_coord [IsUltrametricDist X] (h : TOrthogonal 𝕜 t e)
    (ht : 0 < t) (ht1 : t ≤ 1) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) :
    (h.toUnconditionalSchauderBasis ht ht1 he hd).coord = h.coord ht he := rfl

/-- The basis constant of a `t`-orthogonal basis is `t⁻¹`. -/
lemma norm_coord_toUnconditionalSchauderBasis_mul_norm_le [IsUltrametricDist X]
    (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (ht1 : t ≤ 1) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) (i : ι) (y : X) :
    ‖(h.toUnconditionalSchauderBasis ht ht1 he hd).coord i y‖ *
        ‖h.toUnconditionalSchauderBasis ht ht1 he hd i‖ ≤ t⁻¹ * ‖y‖ :=
  h.norm_coord_mul_norm_le ht he hd i y

end TOrthogonal

/-!
## B. Riesz chains

A sequence built by successive Riesz steps over an increasing chain of subspaces is
`t`-orthogonal as soon as the ambient norm is ultrametric.
-/

/-- A Riesz chain is uniformly `t`-orthogonal. If `e n` is `s n`-far from a subspace `D n`
containing `e 0, …, e (n-1)`, then `e` is `t`-orthogonal for every `t` below all the partial
products of the rates. Without `IsUltrametricDist X` this is false
(see `tests/Counterexamples/Ultrametric.lean`). -/
lemma tOrthogonal_of_riesz [IsUltrametricDist X] {e : ℕ → X} {D : ℕ → Submodule 𝕜 X}
    {s : ℕ → ℝ} (hs₀ : ∀ n, 0 < s n) (hs₁ : ∀ n, s n ≤ 1)
    (hmem : ∀ m n : ℕ, m < n → e m ∈ D n)
    (hR : ∀ n, ∀ y ∈ D n, s n * ‖e n‖ ≤ ‖e n - y‖)
    {t : ℝ} (hT : ∀ n, t ≤ ∏ m ∈ Finset.range n, s m) : TOrthogonal 𝕜 t e := by
  have main : ∀ n : ℕ, ∀ l : ℕ →₀ 𝕜, (∀ i, n ≤ i → l i = 0) → ∀ i : ℕ,
      (∏ m ∈ Finset.range n, s m) * (‖l i‖ * ‖e i‖)
        ≤ ‖Finsupp.linearCombination 𝕜 e l‖ := by
    intro n
    induction n with
    | zero =>
      intro l hl i
      have hz : l = 0 := by ext j; exact hl j (Nat.zero_le j)
      simp [hz]
    | succ n ih =>
      intro l hl i
      have hsne : s n ≠ 0 := (hs₀ n).ne'
      set Q := ∏ m ∈ Finset.range n, s m
      have hQpos : 0 < Q := Finset.prod_pos fun m _ ↦ hs₀ m
      have hQle : Q ≤ 1 := Finset.prod_le_one₀ (fun m _ ↦ (hs₀ m).le) fun m _ ↦ hs₁ m
      have hprod : (∏ m ∈ Finset.range (n + 1), s m) = Q * s n := Finset.prod_range_succ _ _
      set l' := l.erase n with hl'
      have hl'zero : ∀ j, n ≤ j → l' j = 0 := by
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · simp [hl']
        · rw [hl', Finsupp.erase_ne (by omega : j ≠ n)]
          exact hl j (by omega)
      set v := Finsupp.linearCombination 𝕜 e l with hv
      set v' := Finsupp.linearCombination 𝕜 e l' with hv'
      have hvv : v = v' + l n • e n := by
        conv_lhs => rw [hv, ← Finsupp.erase_add_single n l]
        rw [map_add, Finsupp.linearCombination_single]
      have hv'mem : v' ∈ D n := by
        rw [hv', Finsupp.linearCombination_apply, Finsupp.sum]
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (hmem j n ?_)
        by_contra hcon
        exact (Finsupp.mem_support_iff.1 hj) (hl'zero j (Nat.le_of_not_lt hcon))
      have htop : s n * (‖l n‖ * ‖e n‖) ≤ ‖v‖ := by
        rcases eq_or_ne (l n) 0 with h0 | h0
        · rw [h0]; simp
        · have hy : (-(l n)⁻¹) • v' ∈ D n := Submodule.smul_mem _ _ hv'mem
          have hfac : v = l n • (e n - (-(l n)⁻¹) • v') := by
            rw [hvv, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ h0, neg_smul, one_smul,
              sub_neg_eq_add, add_comm]
          rw [hfac, norm_smul]
          calc s n * (‖l n‖ * ‖e n‖) = ‖l n‖ * (s n * ‖e n‖) := by ring
            _ ≤ ‖l n‖ * ‖e n - (-(l n)⁻¹) • v'‖ := by gcongr; exact hR n _ hy
      have hinv : 1 ≤ (s n)⁻¹ := by
        have hp := hs₀ n
        have hc : s n * (s n)⁻¹ = 1 := mul_inv_cancel₀ hsne
        nlinarith [inv_pos.2 hp, hs₁ n]
      rcases lt_trichotomy i n with hi | hi | hi
      · have hvle : ‖v'‖ ≤ (s n)⁻¹ * ‖v‖ := by
          have heq : v' = v + -(l n • e n) := by rw [hvv]; abel
          have hult : ‖v'‖ ≤ max ‖v‖ ‖l n • e n‖ := by
            have h4 := IsUltrametricDist.norm_add_le_max v (-(l n • e n))
            rwa [norm_neg, ← heq] at h4
          have hb : ‖l n • e n‖ ≤ (s n)⁻¹ * ‖v‖ := by
            rw [norm_smul, le_inv_mul_iff₀ (hs₀ n)]
            exact htop
          have hb2 : ‖v‖ ≤ (s n)⁻¹ * ‖v‖ := le_mul_of_one_le_left (norm_nonneg v) hinv
          exact hult.trans (max_le hb2 hb)
        have hli : l' i = l i := by rw [hl', Finsupp.erase_ne (by omega : i ≠ n)]
        have hIH := ih l' hl'zero i
        rw [hli] at hIH
        rw [hprod]
        calc Q * s n * (‖l i‖ * ‖e i‖) = s n * (Q * (‖l i‖ * ‖e i‖)) := by ring
          _ ≤ s n * ‖v'‖ := by gcongr; exact (hs₀ n).le
          _ ≤ s n * ((s n)⁻¹ * ‖v‖) := by gcongr; exact (hs₀ n).le
          _ = ‖v‖ := by field_simp
      · rw [hprod, hi]
        have hnn : 0 ≤ s n * (‖l n‖ * ‖e n‖) :=
          mul_nonneg (hs₀ n).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        calc Q * s n * (‖l n‖ * ‖e n‖) = Q * (s n * (‖l n‖ * ‖e n‖)) := by ring
          _ ≤ 1 * (s n * (‖l n‖ * ‖e n‖)) := mul_le_mul_of_nonneg_right hQle hnn
          _ = s n * (‖l n‖ * ‖e n‖) := one_mul _
          _ ≤ ‖v‖ := htop
      · rw [hl i (by omega)]; simp
  intro l i
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range l.support
  have hl : ∀ j, n ≤ j → l j = 0 := by
    intro j hj
    by_contra hcon
    have hmemj := hn (Finsupp.mem_support_iff.2 hcon)
    rw [Finset.mem_range] at hmemj
    omega
  exact (mul_le_mul_of_nonneg_right (hT n) (by positivity)).trans (main n l hl i)

/-!
## C. The greedy Gram–Schmidt recursion

Nothing in this section is ultrametric: it produces a Riesz chain, and `tOrthogonal_of_riesz`
turns it into a `t`-orthogonal family. The rates are chosen so that their partial products stay
above `t`.
-/

namespace RieszChain

variable (𝕜) in
/-- A Riesz step chooses a vector outside `D` at distance at least `s * ‖v‖` from `D`.
Adjoining the vector brings `xs n` into the span. -/
def IsStep (xs : ℕ → X) (s : ℝ) (n : ℕ) (D : Submodule 𝕜 X) (v : X) : Prop :=
  v ∉ D ∧ (∀ y ∈ D, s * ‖v‖ ≤ ‖v - y‖) ∧
    xs n ∈ D ⊔ Submodule.span 𝕜 {v}

/-- A closed proper subspace admits a Riesz step at any rate below one. -/
lemma exists_isStep {D : Submodule 𝕜 X} (hD : IsClosed (D : Set X)) (hDt : D ≠ ⊤)
    {s : ℝ} (hs : s < 1) (xs : ℕ → X) (n : ℕ) : ∃ v, IsStep 𝕜 xs s n D v := by
  by_cases hxn : xs n ∈ D
  · obtain ⟨x, hx⟩ := SetLike.exists_notMem_of_ne_top D hDt
    obtain ⟨d, _, hne, hR⟩ := exists_riesz_coset hD hx hs
    exact ⟨x - d, hne, hR, Submodule.mem_sup_left hxn⟩
  · obtain ⟨d, hd, hne, hR⟩ := exists_riesz_coset hD hxn hs
    refine ⟨xs n - d, hne, hR, ?_⟩
    have hmem : d + (xs n - d) ∈ D ⊔ Submodule.span 𝕜 {xs n - d} :=
      Submodule.add_mem_sup hd (Submodule.mem_span_singleton_self _)
    simpa using hmem

/-- For any sequence of successive one-vector extensions starting at zero, absorbing the
current input at each step suffices for the input span to lie in the output span. -/
lemma span_le_of_succ {xs v : ℕ → X} {D : ℕ → Submodule 𝕜 X} (h₀ : D 0 = ⊥)
    (hs : ∀ n, D (n + 1) = D n ⊔ Submodule.span 𝕜 {v n}) (hx : ∀ n, xs n ∈ D (n + 1)) :
    Submodule.span 𝕜 (Set.range xs) ≤ Submodule.span 𝕜 (Set.range v) := by
  have hD (n : ℕ) : D n ≤ Submodule.span 𝕜 (Set.range v) := by
    induction n with
    | zero => rw [h₀]; exact bot_le
    | succ n ih =>
      rw [hs]
      exact sup_le ih (Submodule.span_le.2
        (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨n, rfl⟩)))
  rw [Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  exact hD (n + 1) (hx n)

namespace Construction

/-- For `t < 1` these levels decrease from one towards `t`. Their successive ratios give
the rates used by the recursion. -/
noncomputable def level (t : ℝ) (n : ℕ) : ℝ := t + (1 - t) / (n + 1)

/-- The Riesz rate at step `n`. -/
noncomputable def rate (t : ℝ) (n : ℕ) : ℝ := level t (n + 1) / level t n

/-- The initial level is one. -/
@[simp] lemma level_zero (t : ℝ) : level t 0 = 1 := by simp [level]

/-- Every finite level is strictly above the target `t` when `t < 1`. -/
lemma lt_level {t : ℝ} (ht1 : t < 1) (n : ℕ) : t < level t n := by
  have h : 0 < (1 - t) / ((n : ℝ) + 1) := div_pos (by linarith) (by positivity)
  simp only [level]; linarith

/-- Every finite level for a nonnegative target is positive. -/
lemma level_pos {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 < level t n := by
  rw [level]
  field_simp
  nlinarith [mul_nonneg ht (Nat.cast_nonneg (α := ℝ) n)]

/-- The levels decrease strictly when `t < 1`. -/
lemma level_succ_lt {t : ℝ} (ht1 : t < 1) (n : ℕ) :
    level t (n + 1) < level t n := by
  have h : (1 - t) / (((n + 1 : ℕ) : ℝ) + 1) < (1 - t) / ((n : ℝ) + 1) := by
    apply div_lt_div_of_pos_left (by linarith) (by positivity)
    push_cast; linarith
  simp only [level]; linarith

/-- Positive levels give positive rates, also for target zero. -/
lemma rate_pos {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 < rate t n :=
  div_pos (level_pos ht _) (level_pos ht _)

/-- Each Riesz step uses a rate strictly below one for `0 ≤ t < 1`. -/
lemma rate_lt_one {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    rate t n < 1 :=
  (div_lt_one (level_pos ht n)).2 (level_succ_lt ht1 n)

/-- The product telescopes whenever each denominator used is nonzero. -/
lemma prod_rate {t : ℝ} (n : ℕ) (h : ∀ i < n, level t i ≠ 0) :
    ∏ m ∈ Finset.range n, rate t m = level t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun i hi ↦ h i (by omega)), rate,
      mul_div_cancel₀ _ (h n (by omega))]

/-- The target bounds every partial product of rates from below. -/
lemma le_prod_rate {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    t ≤ ∏ m ∈ Finset.range n, rate t m := by
  rw [prod_rate n (fun i _ ↦ (level_pos ht i).ne')]
  exact (lt_level ht1 n).le

/-- Every proper subspace can be enlarged to contain the current input. The enlarging
vector can also satisfy the Riesz bound whenever a step at the prescribed rate exists. -/
lemma exists_vector (xs : ℕ → X) (s : ℝ) (n : ℕ) {D : Submodule 𝕜 X} (hD : D ≠ ⊤) :
    ∃ v, v ∉ D ∧ xs n ∈ D ⊔ Submodule.span 𝕜 {v} ∧
      ((∃ w, IsStep 𝕜 xs s n D w) → IsStep 𝕜 xs s n D v) := by
  by_cases h : ∃ w, IsStep 𝕜 xs s n D w
  · obtain ⟨v, hv⟩ := h
    exact ⟨v, hv.1, hv.2.2, fun _ ↦ hv⟩
  by_cases hx : xs n ∈ D
  · obtain ⟨v, hv⟩ := SetLike.exists_notMem_of_ne_top D hD
    exact ⟨v, hv, Submodule.mem_sup_left hx, fun hw ↦ (h hw).elim⟩
  exact ⟨xs n, hx, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
    fun hw ↦ (h hw).elim⟩

variable (𝕜) in
open Classical in
/-- Enlarge a proper subspace to contain `xs n`, attaining the requested Riesz bound whenever
possible. At the whole space the chain stabilises and the vector is zero. -/
noncomputable def chooseVector (xs : ℕ → X) (s : ℝ) (n : ℕ) (D : Submodule 𝕜 X) : X :=
  if h : D = ⊤ then 0 else (exists_vector (fun _ ↦ xs n) s n h).choose

variable (𝕜) in
/-- The selector returns zero on the whole space and otherwise absorbs the current input
with a Riesz step whenever one exists. -/
lemma chooseVector_spec (xs : ℕ → X) (s : ℝ) (n : ℕ) (D : Submodule 𝕜 X) :
    let v := chooseVector 𝕜 xs s n D
    (D = ⊤ → v = 0) ∧ (D ≠ ⊤ → v ∉ D ∧ xs n ∈ D ⊔ Submodule.span 𝕜 {v} ∧
      ((∃ w, IsStep 𝕜 xs s n D w) → IsStep 𝕜 xs s n D v)) := by
  dsimp only [chooseVector]
  constructor
  · intro h
    rw [dite_eq_left h]
  · intro h
    rw [dite_eq_right h]
    exact (exists_vector (fun _ ↦ xs n) s n h).choose_spec

variable (𝕜) in
/-- The increasing chain of finitely generated subspaces. -/
noncomputable def subspace (xs : ℕ → X) (s : ℕ → ℝ) : ℕ → Submodule 𝕜 X
  | 0 => ⊥
  | n + 1 => subspace xs s n ⊔ Submodule.span 𝕜 {chooseVector 𝕜 xs (s n) n (subspace xs s n)}

variable (𝕜) in
/-- The Gram–Schmidt sequence. -/
noncomputable def vector (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) : X :=
  chooseVector 𝕜 xs (s n) n (subspace 𝕜 xs s n)

variable (𝕜) in
/-- The initial subspace is zero. -/
@[simp] lemma subspace_zero (xs : ℕ → X) (s : ℕ → ℝ) : subspace 𝕜 xs s 0 = ⊥ := rfl

variable (𝕜) in
/-- Only the first `n` inputs and rates affect the subspace at stage `n`. -/
lemma subspace_congr {xs ys : ℕ → X} {s r : ℕ → ℝ} {n : ℕ}
    (hx : ∀ i < n, xs i = ys i) (hs : ∀ i < n, s i = r i) :
    subspace 𝕜 xs s n = subspace 𝕜 ys r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [subspace, subspace, ih (fun i hi ↦ hx i (by omega)) (fun i hi ↦ hs i (by omega)),
      hs n (by omega)]
    simp only [chooseVector, hx n (by omega)]

variable (𝕜) in
/-- The vector selected at stage `n` depends only on the data through that stage. -/
lemma vector_congr {xs ys : ℕ → X} {s r : ℕ → ℝ} {n : ℕ}
    (hx : ∀ i ≤ n, xs i = ys i) (hs : ∀ i ≤ n, s i = r i) :
    vector 𝕜 xs s n = vector 𝕜 ys r n := by
  rw [vector, vector, subspace_congr 𝕜 (fun i hi ↦ hx i hi.le) (fun i hi ↦ hs i hi.le),
    hs n le_rfl]
  simp only [chooseVector, hx n le_rfl]

variable (𝕜) in
/-- The next subspace is obtained by adjoining the chosen vector. -/
lemma subspace_succ (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) :
    subspace 𝕜 xs s (n + 1) = subspace 𝕜 xs s n ⊔ Submodule.span 𝕜 {vector 𝕜 xs s n} := rfl

variable (𝕜) in
/-- The successive subspaces form an increasing sequence. -/
lemma monotone_subspace (xs : ℕ → X) (s : ℕ → ℝ) : Monotone (subspace 𝕜 xs s) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [subspace_succ]
  exact le_sup_left

variable (𝕜) in
/-- The subspace at every finite stage is finitely generated. -/
lemma fg_subspace (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) : (subspace 𝕜 xs s n).FG := by
  induction n with
  | zero => exact Submodule.fg_bot
  | succ n ih => exact ih.sup (Submodule.fg_span_singleton _)

variable (𝕜) in
/-- The vector chosen at step `n` belongs to the next subspace. -/
lemma vector_mem_succ (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) :
    vector 𝕜 xs s n ∈ subspace 𝕜 xs s (n + 1) := by
  rw [subspace_succ]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

variable (𝕜) in
/-- Every subspace contains all vectors chosen at earlier steps. -/
lemma vector_mem_of_lt (xs : ℕ → X) (s : ℕ → ℝ) {m n : ℕ} (h : m < n) :
    vector 𝕜 xs s m ∈ subspace 𝕜 xs s n :=
  monotone_subspace 𝕜 xs s h (vector_mem_succ 𝕜 xs s m)

variable (𝕜) in
/-- The subspace at every finite stage is finite-dimensional. -/
lemma finiteDimensional_subspace (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) :
    FiniteDimensional 𝕜 (subspace 𝕜 xs s n) :=
  (Submodule.fg_iff_finiteDimensional _).1 (fg_subspace 𝕜 xs s n)

variable (𝕜) in
/-- Over a complete field, every subspace in the chain is closed. -/
lemma isClosed_subspace [CompleteSpace 𝕜] (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) :
    IsClosed ((subspace 𝕜 xs s n : Submodule 𝕜 X) : Set X) :=
  have := finiteDimensional_subspace 𝕜 xs s n
  Submodule.isClosed_of_finiteDimensional _

variable (𝕜) in
/-- In infinite dimension the chain never reaches the whole space. -/
lemma subspace_ne_top (hX : ¬ FiniteDimensional 𝕜 X) (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) :
    subspace 𝕜 xs s n ≠ ⊤ := by
  intro hcon
  have hfd := finiteDimensional_subspace 𝕜 xs s n
  rw [hcon] at hfd
  exact hX (Module.Finite.equiv Submodule.topEquiv)

variable (𝕜) in
/-- Until the subspace fills the space, the chosen vector satisfies the step conditions. -/
lemma isStep_vector [CompleteSpace 𝕜] (xs : ℕ → X) {s : ℕ → ℝ}
    (n : ℕ) (hs₁ : s n < 1) (hn : subspace 𝕜 xs s n ≠ ⊤) :
    IsStep 𝕜 xs (s n) n (subspace 𝕜 xs s n) (vector 𝕜 xs s n) := by
  have hex := exists_isStep (isClosed_subspace 𝕜 xs s n) hn hs₁ xs n
  exact ((chooseVector_spec 𝕜 xs (s n) n _).2 hn).2.2 hex

variable (𝕜) in
/-- Once the chain has reached `⊤` the recursion returns zero. -/
lemma vector_eq_zero_of_top (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ)
    (hn : subspace 𝕜 xs s n = ⊤) : vector 𝕜 xs s n = 0 := by
  exact (chooseVector_spec 𝕜 xs (s n) n _).1 hn

variable (𝕜) in
/-- The vector chosen at a proper subspace is nonzero, regardless of the rate. -/
lemma vector_ne_zero (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ)
    (hn : subspace 𝕜 xs s n ≠ ⊤) : vector 𝕜 xs s n ≠ 0 := by
  intro h
  apply ((chooseVector_spec 𝕜 xs (s n) n _).2 hn).1
  rw [← vector, h]
  exact Submodule.zero_mem _

variable (𝕜) in
/-- The Riesz inequality holds at every step, trivially so after stabilisation. -/
lemma vector_riesz [CompleteSpace 𝕜] (xs : ℕ → X) {s : ℕ → ℝ} (n : ℕ)
    (hs₁ : s n < 1) : ∀ y ∈ subspace 𝕜 xs s n, s n * ‖vector 𝕜 xs s n‖ ≤ ‖vector 𝕜 xs s n - y‖ := by
  intro y hy
  by_cases hn : subspace 𝕜 xs s n = ⊤
  · rw [vector_eq_zero_of_top 𝕜 xs s n hn]; simp
  · exact (isStep_vector 𝕜 xs n hs₁ hn).2.1 y hy

variable (𝕜) in
/-- After `n` steps the subspace contains the first `n` input vectors. -/
lemma input_mem_subspace (xs : ℕ → X) (s : ℕ → ℝ) (n m : ℕ) (hm : m < n) :
    xs m ∈ subspace 𝕜 xs s n := by
  apply monotone_subspace 𝕜 xs s (Nat.succ_le_of_lt hm)
  rw [subspace_succ]
  by_cases h : subspace 𝕜 xs s m = ⊤
  · exact Submodule.mem_sup_left (h ▸ Submodule.mem_top)
  exact ((chooseVector_spec 𝕜 xs (s m) m _).2 h).2.1

variable (𝕜) in
/-- Every subspace in the chain lies in the span of the chosen vectors. -/
lemma subspace_le_span (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) :
    subspace 𝕜 xs s n ≤ Submodule.span 𝕜 (Set.range (vector 𝕜 xs s)) := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [subspace_succ]
    exact sup_le ih (Submodule.span_le.2
      (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨n, rfl⟩)))

variable (𝕜) in
/-- The chosen vectors have dense span whenever the input sequence does. -/
lemma dense_span_vector (xs : ℕ → X) (s : ℕ → ℝ)
    (hxs : Dense (Submodule.span 𝕜 (Set.range xs) : Set X)) :
    Dense (Submodule.span 𝕜 (Set.range (vector 𝕜 xs s)) : Set X) := by
  exact hxs.mono (span_le_of_succ (subspace_zero 𝕜 xs s) (subspace_succ 𝕜 xs s)
    (fun n ↦ input_mem_subspace 𝕜 xs s _ n (Nat.lt_succ_self n)))

end Construction

end RieszChain

/-!
## D. Non-archimedean Gram–Schmidt
-/

section CountableType

/-- A countable set with dense span can be enumerated, after adding `0`. -/
lemma exists_seq_dense_span {S : Set X} (hS : S.Countable)
    (hd : Dense (Submodule.span 𝕜 S : Set X)) :
    ∃ xs : ℕ → X, Dense (Submodule.span 𝕜 (Set.range xs) : Set X) := by
  obtain ⟨xs, hxs⟩ := (hS.insert 0).exists_eq_range (Set.insert_nonempty 0 S)
  refine ⟨xs, hd.mono ?_⟩
  rw [← hxs]
  exact Submodule.span_mono (Set.subset_insert 0 S)

/-- Discarding the zero vectors of a family does not change its span. -/
lemma span_range_restrict_ne_zero (e : ℕ → X) :
    Submodule.span 𝕜 (Set.range fun i : {n : ℕ // e n ≠ 0} ↦ e i) =
      Submodule.span 𝕜 (Set.range e) := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro _ ⟨n, rfl⟩
    by_cases hn : e n = 0
    · rw [hn]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩

variable [CompleteSpace 𝕜] [IsUltrametricDist X]

open RieszChain.Construction in
/-- Non-archimedean Gram–Schmidt. In an ultrametric normed space with a countable set of
dense span, over a complete field, every `0 < t < 1` is achieved by a `t`-orthogonal sequence
with dense span. The sequence has a zero term only when `X` is finite-dimensional. -/
lemma exists_tOrthogonal_of_countable_dense_span {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {S : Set X}
    (hS : S.Countable) (hd : Dense (Submodule.span 𝕜 S : Set X)) :
    ∃ e : ℕ → X, TOrthogonal 𝕜 t e ∧ Dense (Submodule.span 𝕜 (Set.range e) : Set X) ∧
      (¬ FiniteDimensional 𝕜 X → ∀ n, e n ≠ 0) := by
  obtain ⟨xs, hxs⟩ := exists_seq_dense_span hS hd
  have hs₀ := rate_pos ht.le
  have hs₁ := rate_lt_one ht.le ht1
  refine ⟨vector 𝕜 xs (rate t), ?_, dense_span_vector 𝕜 xs (rate t) hxs, fun hfd n ↦ ?_⟩
  · exact tOrthogonal_of_riesz (D := subspace 𝕜 xs (rate t)) hs₀ (fun n ↦ (hs₁ n).le)
      (fun m n hmn ↦ vector_mem_of_lt 𝕜 xs _ hmn)
      (fun n ↦ vector_riesz 𝕜 xs n (hs₁ n))
      (le_prod_rate ht.le ht1)
  · exact vector_ne_zero 𝕜 xs (rate t) n (subspace_ne_top 𝕜 hfd xs _ n)

/-- Gram–Schmidt, as a basis. An ultrametric normed space with a countable set of dense span,
over a complete field, has for every `0 < t < 1` an unconditional Schauder basis indexed by a
subset of `ℕ` whose coordinates obey `‖coord i y‖ * ‖b i‖ ≤ t⁻¹ * ‖y‖`. `X` is not assumed
complete, and `𝕜` is not assumed ultrametric — it is, as soon as `X ≠ 0`. -/
lemma exists_unconditionalSchauderBasis_of_countable_dense_span {t : ℝ} (ht : 0 < t)
    (ht1 : t < 1) {S : Set X} (hS : S.Countable) (hd : Dense (Submodule.span 𝕜 S : Set X)) :
    ∃ (I : Set ℕ) (b : UnconditionalSchauderBasis I 𝕜 X),
      TOrthogonal 𝕜 t b ∧ ∀ (i : I) (y : X), ‖b.coord i y‖ * ‖b i‖ ≤ t⁻¹ * ‖y‖ := by
  obtain ⟨e, he, hdense, -⟩ := exists_tOrthogonal_of_countable_dense_span (𝕜 := 𝕜) ht ht1 hS hd
  have he' : TOrthogonal 𝕜 t fun i : {n : ℕ // e n ≠ 0} ↦ e i :=
    he.comp_injective Subtype.val_injective
  have hd' : Dense (Submodule.span 𝕜 (Set.range fun i : {n : ℕ // e n ≠ 0} ↦ e i) : Set X) := by
    rw [span_range_restrict_ne_zero]
    exact hdense
  exact ⟨{n : ℕ | e n ≠ 0}, he'.toUnconditionalSchauderBasis ht ht1.le (fun i ↦ i.2) hd', he',
    he'.norm_coord_toUnconditionalSchauderBasis_mul_norm_le ht ht1.le (fun i ↦ i.2) hd'⟩

/-- The `ℕ`-indexed form, with the hypothesis it needs: `X` infinite-dimensional
(`not_nonempty_unconditionalSchauderBasis_nat_of_finiteDimensional`). -/
lemma exists_unconditionalSchauderBasis_nat_of_countable_dense_span {t : ℝ} (ht : 0 < t)
    (ht1 : t < 1) {S : Set X} (hS : S.Countable) (hd : Dense (Submodule.span 𝕜 S : Set X))
    (hfd : ¬ FiniteDimensional 𝕜 X) :
    ∃ b : UnconditionalSchauderBasis ℕ 𝕜 X,
      TOrthogonal 𝕜 t b ∧ ∀ (i : ℕ) (y : X), ‖b.coord i y‖ * ‖b i‖ ≤ t⁻¹ * ‖y‖ := by
  obtain ⟨e, he, hdense, hne⟩ := exists_tOrthogonal_of_countable_dense_span (𝕜 := 𝕜) ht ht1 hS hd
  exact ⟨he.toUnconditionalSchauderBasis ht ht1.le (hne hfd) hdense, he,
    he.norm_coord_toUnconditionalSchauderBasis_mul_norm_le ht ht1.le (hne hfd) hdense⟩

/-- A separable ultrametric normed space over a complete field has, for every `0 < t < 1`, an
unconditional Schauder basis with coordinate bound `t⁻¹`. -/
lemma exists_unconditionalSchauderBasis_of_separableSpace [TopologicalSpace.SeparableSpace X]
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∃ (I : Set ℕ) (b : UnconditionalSchauderBasis I 𝕜 X),
      TOrthogonal 𝕜 t b ∧ ∀ (i : I) (y : X), ‖b.coord i y‖ * ‖b i‖ ≤ t⁻¹ * ‖y‖ := by
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense X
  exact exists_unconditionalSchauderBasis_of_countable_dense_span ht ht1 hS
    (hd.mono Submodule.subset_span)

end CountableType

/-!
## E. Sharpness

Finite dimension and incomplete scalar fields give two obstructions.
-/

section Sharp

/-- The `ℕ`-indexed conclusion is false in finite dimension, which is why Gram–Schmidt
indexes its basis by a subset of `ℕ`: the basis vectors are linearly independent. -/
lemma not_nonempty_unconditionalSchauderBasis_nat_of_finiteDimensional
    [FiniteDimensional 𝕜 X] : ¬ Nonempty (UnconditionalSchauderBasis ℕ 𝕜 X) := by
  rintro ⟨b⟩
  have hfin := b.linearIndependent.finite
  exact not_finite ℕ

namespace UniformSpace.Completion

/-- Over an incomplete normed field the completion has no nonzero continuous functional: a
functional is multiplication by its value at `1`, and an invertible value makes the coercion
surjective. -/
lemma eq_zero_of_not_completeSpace (h𝕜 : ¬ CompleteSpace 𝕜) (c : Completion 𝕜 →L[𝕜] 𝕜) :
    c = 0 := by
  set k : 𝕜 := c ((1 : 𝕜) : Completion 𝕜) with hk
  have hψ : ∀ x : Completion 𝕜, ((c x : 𝕜) : Completion 𝕜) = k • x := by
    intro x
    refine Completion.induction_on x
      (isClosed_eq ((Completion.continuous_coe 𝕜).comp c.continuous) (continuous_const_smul k))
      fun a ↦ ?_
    have ha : ((a : 𝕜) : Completion 𝕜) = a • ((1 : 𝕜) : Completion 𝕜) := by
      rw [← Completion.coe_smul, smul_eq_mul, mul_one]
    have hca : c ((a : 𝕜) : Completion 𝕜) = a * k := by rw [ha, map_smul, smul_eq_mul]
    rw [hca, ← Completion.coe_smul, smul_eq_mul, mul_comm]
  by_cases hk0 : k = 0
  · ext x
    have hx := hψ x
    rw [hk0, zero_smul] at hx
    exact Completion.coe_injective 𝕜 (hx.trans Completion.coe_zero.symm)
  · refine absurd ?_ h𝕜
    have hsurj : Function.Surjective ((↑) : 𝕜 → Completion 𝕜) := fun x ↦ ⟨k⁻¹ * c x, by
      rw [← smul_eq_mul, Completion.coe_smul, hψ x, smul_smul, inv_mul_cancel₀ hk0, one_smul]⟩
    exact ((Completion.isUniformInducing_coe 𝕜).completeSpace_congr hsurj).2 inferInstance

/-- Hence it has no Schauder basis at all, for any index set and any summation filter. -/
lemma isEmpty_generalSchauderBasis_of_not_completeSpace {β : Type*} {L : SummationFilter β}
    [L.NeBot] (h𝕜 : ¬ CompleteSpace 𝕜) :
    IsEmpty (GeneralSchauderBasis β 𝕜 (Completion 𝕜) L) := by
  refine ⟨fun b ↦ ?_⟩
  have h0 : (fun i ↦ b.coord i ((1 : 𝕜) : Completion 𝕜) • b i) = fun _ ↦ 0 := by
    funext i
    rw [eq_zero_of_not_completeSpace h𝕜 (b.coord i)]
    simp
  have h1 := b.expansion ((1 : 𝕜) : Completion 𝕜)
  rw [h0] at h1
  have h2 : ((1 : 𝕜) : Completion 𝕜) = 0 := h1.unique hasSum_zero
  exact one_ne_zero (Completion.coe_injective 𝕜 (h2.trans Completion.coe_zero.symm))

/-- `CompleteSpace 𝕜` cannot be dropped from Gram–Schmidt. Over an incomplete ultrametric
field, the completion of `𝕜` is an ultrametric Banach space with a one-point set of dense span
— every hypothesis of `exists_unconditionalSchauderBasis_of_countable_dense_span` except
completeness of the field — and it has no unconditional Schauder basis whatsoever. -/
lemma isEmpty_unconditionalSchauderBasis_of_not_completeSpace [IsUltrametricDist 𝕜]
    (h𝕜 : ¬ CompleteSpace 𝕜) :
    IsUltrametricDist (Completion 𝕜) ∧ CompleteSpace (Completion 𝕜) ∧
      (∃ S : Set (Completion 𝕜), S.Countable ∧
        Dense (Submodule.span 𝕜 S : Set (Completion 𝕜))) ∧
      ∀ β : Type, IsEmpty (UnconditionalSchauderBasis β 𝕜 (Completion 𝕜)) := by
  refine ⟨inferInstance, inferInstance, ⟨{((1 : 𝕜) : Completion 𝕜)}, Set.countable_singleton _,
    (Completion.denseRange_coe (α := 𝕜)).mono ?_⟩,
    fun β ↦ isEmpty_generalSchauderBasis_of_not_completeSpace h𝕜⟩
  rintro _ ⟨a, rfl⟩
  have ha : ((a : 𝕜) : Completion 𝕜) = a • ((1 : 𝕜) : Completion 𝕜) := by
    rw [← Completion.coe_smul, smul_eq_mul, mul_one]
  rw [ha]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end UniformSpace.Completion

end Sharp
