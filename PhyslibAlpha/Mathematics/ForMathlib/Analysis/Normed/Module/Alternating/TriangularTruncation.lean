/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Omega
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Bases
public import PhyslibAlpha.Mathematics.ForMathlib.Data.Fin.Tuple.Sort
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# Triangular truncation: a section of the alternatization that divides nothing

Let `F` carry an unconditional Schauder basis `b` indexed by a linearly ordered `β` whose
coordinates are bounded, `‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖`, and let the target `G` be a complete
ultrametric normed space.

## i. Overview

For a finite linearly ordered slot type `ι` the _triangular
truncation_ of a continuous multilinear map `μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G`
keeps only the strictly increasing basis tuples of its expansion,

`triangularTruncation b hC μ y = ∑' i : {i : ι → β // StrictMono i},
  (∏ k, b.coord (i k) (y k)) • μ (b ∘ i)`.

The sum converges because its terms tend to `0` along the cofinite filter and `G` is complete
ultrametric, and the strong triangle inequality bounds it by the supremum of the terms, so the
truncation is a continuous linear operator of norm at most `C ^ card ι`.

Alternatizing the truncation of a continuous alternating map returns that map. The undivided
alternatization `∑ σ, sign σ • μ ∘ σ` sends an alternating `w` to `(card ι)! • w`, so the usual
section divides by `(card ι)!`; the truncation keeps one tuple per orbit instead and divides
nothing, hence works in any characteristic.

* `GeneralSchauderBasis.triangularTruncation`: the truncation, as a continuous linear operator on
  continuous multilinear maps.

**Implementation notes**

The truncation needs linear orders on `β` and `ι`; the `C^m` statements order neither, since none
enters their conclusions. Bourbaki assumes characteristic `0` or finite rank for the alternating
maps to form a sub-bundle of the multilinear maps (*Variétés* 7.8.1); no characteristic, dimension
or rank hypothesis enters here.

## ii. Key results

* `GeneralSchauderBasis.norm_triangularTruncation_le`: the truncation has norm at most
  `C ^ card ι`.
* `GeneralSchauderBasis.alternatization_triangularTruncation`: alternatizing the truncation of an
  alternating map returns it.
* `GeneralSchauderBasis.exists_section_alternatization`: the alternatization on `F` has a
  continuous linear section.
* `GeneralSchauderBasis.closedComplemented_range_toContinuousMultilinearMapCLM`: the alternating
  maps are closed complemented in the multilinear maps when the source carries the basis.
* `ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_of_unconditionalBasis_target`,
  `ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_of_unconditionalBasis_source`:
  alternating precomposition is `C^m` for every `m`, `ω` included, as soon as either space
  carries such a basis.
* `GeneralSchauderBasis.triangularTruncation_ne_self_of_factorial_eq_zero`: when `(card ι)!`
  vanishes in `𝕜`, the truncation moves every nonzero alternating map.

## iii. Table of contents

- A. Triangular truncation

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 7.8.1.
-/

/-!
## A. Triangular truncation
-/

@[expose] public section

open Filter Topology NNReal
open scoped ContDiff

namespace GeneralSchauderBasis

section Term

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {β : Type*} {L : SummationFilter β}
  {ι : Type*} [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  (b : GeneralSchauderBasis β 𝕜 F L)

/-- The term of the triangular truncation at a tuple `i` of basis indices: the value of `μ` on
the basis tuple `b ∘ i`, weighted by the product of the matching coordinates. -/
noncomputable def triangularTerm (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) (i : ι → β) :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G :=
  ((ContinuousMultilinearMap.mkPiAlgebra 𝕜 ι 𝕜).compContinuousLinearMap
    fun k ↦ b.coord (i k)).smulRight (μ (⇑b ∘ i))

/-- The value of a term: the product of the coordinates scales the value on the basis tuple. -/
lemma triangularTerm_apply (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) (i : ι → β)
    (y : ι → F) : b.triangularTerm μ i y = (∏ k, b.coord (i k) (y k)) • μ (⇑b ∘ i) := by
  simp [triangularTerm, ContinuousMultilinearMap.smulRight_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

/-- The product of basis coordinates is the Kronecker delta on tuples. -/
lemma prod_coord_basis [DecidableEq (ι → β)] (i j : ι → β) :
    ∏ k, b.coord (i k) (b (j k)) = if i = j then 1 else 0 := by
  split
  · subst j
    simp
  rename_i h
  obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
    by_contra! hc
    exact h (funext hc)
  exact Finset.prod_eq_zero (Finset.mem_univ k) (b.coord_apply_of_ne hk)

/-- The terms are additive in the multilinear map. -/
lemma triangularTerm_add (μ ν : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) (i : ι → β)
    (y : ι → F) :
    b.triangularTerm (μ + ν) i y = b.triangularTerm μ i y + b.triangularTerm ν i y := by
  simp [triangularTerm_apply, smul_add]

/-- The terms are homogeneous in the multilinear map. -/
lemma triangularTerm_smul (a : 𝕜) (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
    (i : ι → β) (y : ι → F) :
    b.triangularTerm (a • μ) i y = a • b.triangularTerm μ i y := by
  simp [triangularTerm_apply, smul_comm _ a]

/-- The term at `i` is bounded by `‖μ‖` times the product of the coordinate norms. -/
lemma norm_triangularTerm_apply_le (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
    (i : ι → β) (y : ι → F) :
    ‖b.triangularTerm μ i y‖ ≤ ‖μ‖ * ∏ k, ‖b.coord (i k) (y k)‖ * ‖b (i k)‖ := by
  rw [triangularTerm_apply, norm_smul, norm_prod, Finset.prod_mul_distrib]
  calc (∏ k, ‖b.coord (i k) (y k)‖) * ‖μ (⇑b ∘ i)‖
      ≤ (∏ k, ‖b.coord (i k) (y k)‖) * (‖μ‖ * ∏ k, ‖b (i k)‖) := by
        gcongr
        exact μ.le_opNorm _
    _ = ‖μ‖ * ((∏ k, ‖b.coord (i k) (y k)‖) * ∏ k, ‖b (i k)‖) := by ring

/-- Under a bound on the coordinates the terms are bounded uniformly in `i`, with the constant
`C ^ card ι`. -/
lemma norm_triangularTerm_apply_le_of_bound {C : ℝ≥0}
    (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖)
    (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) (i : ι → β) (y : ι → F) :
    ‖b.triangularTerm μ i y‖ ≤ ‖μ‖ * C ^ Fintype.card ι * ∏ k, ‖y k‖ := by
  calc ‖b.triangularTerm μ i y‖
      ≤ ‖μ‖ * ∏ k, ‖b.coord (i k) (y k)‖ * ‖b (i k)‖ := b.norm_triangularTerm_apply_le μ i y
    _ ≤ ‖μ‖ * ∏ k, (C : ℝ) * ‖y k‖ :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun _ _ ↦ hC _ _) (norm_nonneg _)
    _ = ‖μ‖ * C ^ Fintype.card ι * ∏ k, ‖y k‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]

end Term

section Truncation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {β : Type*} [LinearOrder β]
  {ι : Type*} [Fintype ι] [LinearOrder ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {C : ℝ≥0} (b : UnconditionalSchauderBasis β 𝕜 F)

omit [LinearOrder β] in
/-- The coordinates of an unconditional Schauder basis decay: the summability of the expansion
is the statement that `‖b.coord i y‖ * ‖b i‖` tends to `0` along the cofinite filter. -/
lemma tendsto_cofinite_norm_coord_mul_norm (y : F) :
    Tendsto (fun i ↦ ‖b.coord i y‖ * ‖b i‖) cofinite (𝓝 0) := by
  have h := (b.expansion y).summable.tendsto_cofinite_zero
  simpa [norm_smul] using tendsto_zero_iff_norm_tendsto_zero.1 h

/-- The terms of the triangular truncation tend to `0` along the cofinite filter on strictly
increasing tuples: one factor of each product decays and the others stay bounded. -/
lemma tendsto_cofinite_triangularTerm (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖)
    (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) (y : ι → F) :
    Tendsto (fun i : {i : ι → β // StrictMono i} ↦ b.triangularTerm μ i y) cofinite (𝓝 0) := by
  set a : ι → β → ℝ := fun k j ↦ ‖b.coord j (y k)‖ * ‖b j‖ with ha
  have ha0 : ∀ k j, 0 ≤ a k j := fun k j ↦ by positivity
  have haC : ∀ k j, a k j ≤ C * ‖y k‖ := fun k j ↦ hC _ _
  have hg : Tendsto (fun i : ι → β ↦ ∏ k, a k (i k)) cofinite (𝓝 0) := by
    refine tendsto_order.2 ⟨fun ε hε ↦ Eventually.of_forall fun i ↦
      lt_of_lt_of_le hε (Finset.prod_nonneg fun k _ ↦ ha0 _ _), fun ε hε ↦ ?_⟩
    rw [Filter.eventually_cofinite]
    set B : ι → ℝ := fun k ↦ ∏ l ∈ Finset.univ.erase k, (C : ℝ) * ‖y l‖ with hB
    have hfin : ∀ k, {j | ε ≤ a k j * B k}.Finite := by
      intro k
      have h := (b.tendsto_cofinite_norm_coord_mul_norm (y k)).mul_const (B k)
      rw [zero_mul] at h
      have h2 := (tendsto_order.1 h).2 ε hε
      rw [Filter.eventually_cofinite] at h2
      simpa [not_lt] using h2
    refine (Set.Finite.pi (t := fun k ↦ {j | ε ≤ a k j * B k}) hfin).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hi
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
    intro k
    refine hi.trans ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ a l (i l)) (Finset.mem_univ k)]
    gcongr
    exact Finset.prod_le_prod₀ (fun l _ ↦ ha0 _ _) fun l _ ↦ haC _ _
  have hg' : Tendsto (fun i : {i : ι → β // StrictMono i} ↦ ‖μ‖ * ∏ k, a k (i.1 k))
      cofinite (𝓝 0) := by
    simpa using (hg.comp Subtype.val_injective.tendsto_cofinite).const_mul ‖μ‖
  exact tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ b.norm_triangularTerm_apply_le μ i.1 y) hg'

variable [IsUltrametricDist G] [CompleteSpace G]

/-- The truncated family is summable: its terms vanish cofinitely and `G` is complete
ultrametric. -/
lemma summable_triangularTerm (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖)
    (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) (y : ι → F) :
    Summable fun i : {i : ι → β // StrictMono i} ↦ b.triangularTerm μ i y :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (b.tendsto_cofinite_triangularTerm hC μ y)

omit [CompleteSpace G] in
/-- The strong triangle inequality bounds the truncated sum by the supremum of its terms. -/
lemma norm_tsum_triangularTerm_le (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖)
    (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) (y : ι → F) :
    ‖∑' i : {i : ι → β // StrictMono i}, b.triangularTerm μ i y‖
      ≤ ‖μ‖ * C ^ Fintype.card ι * ∏ k, ‖y k‖ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
    fun i ↦ b.norm_triangularTerm_apply_le_of_bound hC μ i.1 y

/-- The triangular truncation as a multilinear map; the truncated sums are linear in each slot
because the terms are and the sums converge. -/
noncomputable def triangularTruncationMultilinear
    (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖)
    (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) :
    MultilinearMap (RingHom.id 𝕜) (fun _ : ι ↦ F) G where
  toFun y := ∑' i : {i : ι → β // StrictMono i}, b.triangularTerm μ i y
  map_update_add' y k x x' := by
    simp only [ContinuousMultilinearMap.map_update_add]
    exact (b.summable_triangularTerm hC μ _).tsum_add (b.summable_triangularTerm hC μ _)
  map_update_smul' y k a x := by
    simp only [ContinuousMultilinearMap.map_update_smul]
    exact (b.summable_triangularTerm hC μ _).tsum_const_smul a

/-- The triangular truncation of a single continuous multilinear map. -/
noncomputable def triangularTruncationAux
    (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖)
    (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G :=
  (b.triangularTruncationMultilinear hC μ).mkContinuous _ (b.norm_tsum_triangularTerm_le hC μ)

/-- The triangular truncation: the continuous linear operator on continuous `ι`-linear maps
`F → G` that keeps the strictly increasing basis tuples of the expansion. -/
noncomputable def triangularTruncation (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖) :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G :=
  LinearMap.mkContinuous
    { toFun := b.triangularTruncationAux hC
      map_add' := fun μ ν ↦ by
        ext y
        show ∑' i : {i : ι → β // StrictMono i}, b.triangularTerm (μ + ν) i y = _
        simp only [triangularTerm_add]
        exact (b.summable_triangularTerm hC μ y).tsum_add (b.summable_triangularTerm hC ν y)
      map_smul' := fun a μ ↦ by
        ext y
        show ∑' i : {i : ι → β // StrictMono i}, b.triangularTerm (a • μ) i y = _
        simp only [triangularTerm_smul]
        exact (b.summable_triangularTerm hC μ y).tsum_const_smul a }
    ((C : ℝ) ^ Fintype.card ι) fun μ ↦
      ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun y ↦ by
        calc ‖b.triangularTruncationAux hC μ y‖ ≤ ‖μ‖ * C ^ Fintype.card ι * ∏ k, ‖y k‖ :=
              b.norm_tsum_triangularTerm_le hC μ y
          _ = (C : ℝ) ^ Fintype.card ι * ‖μ‖ * ∏ k, ‖y k‖ := by ring

/-- The truncation, evaluated: the sum over the strictly increasing tuples. -/
lemma triangularTruncation_apply (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖)
    (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) (y : ι → F) :
    b.triangularTruncation hC μ y
      = ∑' i : {i : ι → β // StrictMono i}, b.triangularTerm μ i y := rfl

/-- The triangular truncation has norm at most `C ^ card ι`. -/
lemma norm_triangularTruncation_le (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖) :
    ‖(b.triangularTruncation hC : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)‖ ≤ (C : ℝ) ^ Fintype.card ι :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- On a strictly increasing basis tuple the truncation keeps the value of `μ`. -/
lemma triangularTruncation_apply_basis_of_strictMono
    (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖)
    (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) {i : ι → β} (hi : StrictMono i) :
    b.triangularTruncation hC μ (⇑b ∘ i) = μ (⇑b ∘ i) := by
  classical
  rw [triangularTruncation_apply, tsum_eq_single ⟨i, hi⟩ fun k hk ↦ ?_]
  · rw [triangularTerm_apply]
    simp only [Function.comp_apply]
    rw [b.prod_coord_basis, ite_eq_left rfl, one_smul]
  · rw [triangularTerm_apply]
    simp only [Function.comp_apply]
    rw [b.prod_coord_basis, ite_eq_right fun h ↦ hk (Subtype.ext h), zero_smul]

/-- On any other basis tuple the truncation vanishes. -/
lemma triangularTruncation_apply_basis_of_not_strictMono
    (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖)
    (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) {i : ι → β} (hi : ¬StrictMono i) :
    b.triangularTruncation hC μ (⇑b ∘ i) = 0 := by
  classical
  rw [triangularTruncation_apply]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  have hk : (k : ι → β) ≠ i := fun h ↦ hi (h ▸ k.2)
  rw [triangularTerm_apply]
  simp only [Function.comp_apply]
  rw [b.prod_coord_basis, ite_eq_right hk, zero_smul]

variable [DecidableEq ι]

/-- The key identity: alternatizing the truncation of an alternating map returns it. The
undivided alternatization `∑ σ, sign σ • μ ∘ σ` is used; nothing is divided by `(card ι)!`, so
the identity holds in every characteristic. On a basis tuple all but one permutation give a
tuple that is not strictly increasing, and the surviving one is undone by the alternation of
`w`. -/
lemma alternatization_triangularTruncation (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖)
    (w : F [⋀^ι]→L[𝕜] G) :
    ContinuousMultilinearMap.alternatization
      (b.triangularTruncation hC w.toContinuousMultilinearMap) = w := by
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  refine ContinuousMultilinearMap.ext_on (fun _ ↦ b.dense_span_range) fun v hv ↦ ?_
  choose j hj using fun k ↦ hv k (Set.mem_univ k)
  have hv' : v = ⇑b ∘ j := funext fun k ↦ (hj k).symm
  subst hv'
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
    ContinuousMultilinearMap.alternatization_apply_apply]
  have hmono : ∀ σ : Equiv.Perm ι, StrictMono (j ∘ ⇑σ) →
      b.triangularTruncation hC w.toContinuousMultilinearMap ((⇑b ∘ j) ∘ ⇑σ)
        = w ((⇑b ∘ j) ∘ ⇑σ) := fun σ hσ ↦
    b.triangularTruncation_apply_basis_of_strictMono hC _ hσ
  have hzero : ∀ σ : Equiv.Perm ι, ¬StrictMono (j ∘ ⇑σ) →
      b.triangularTruncation hC w.toContinuousMultilinearMap ((⇑b ∘ j) ∘ ⇑σ) = 0 := fun σ hσ ↦
    b.triangularTruncation_apply_basis_of_not_strictMono hC _ hσ
  by_cases hinj : Function.Injective j
  · obtain ⟨τ, hτ⟩ := Tuple.exists_perm_strictMono_comp hinj
    rw [Finset.sum_eq_single τ]
    · have hp : w ((⇑b ∘ j) ∘ ⇑τ) = Equiv.Perm.sign τ • w (⇑b ∘ j) := by
        simpa using w.toAlternatingMap.map_perm (⇑b ∘ j) τ
      rw [hmono τ hτ, hp, smul_smul, Int.units_mul_self, one_smul]
    · exact fun σ _ hστ ↦ by
        rw [hzero σ fun hσ ↦ hστ (Tuple.eq_of_strictMono_comp hinj hσ hτ), smul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ τ) h
  · rw [ContinuousAlternatingMap.map_eq_zero_of_not_injective w (⇑b ∘ j) fun h ↦ hinj h.of_comp]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [hzero σ fun hσ ↦ hinj fun x x' hxx' ↦ ?_, smul_zero]
    have h := hσ.injective (a₁ := σ.symm x) (a₂ := σ.symm x') (by simpa using hxx')
    simpa using h

/-- The alternatization on `F` has a continuous linear section, the triangular truncation of
the underlying multilinear map. No characteristic, dimension or completeness hypothesis on `F`
is used, and nothing is divided. -/
lemma exists_section_alternatization (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖) :
    ∃ s : (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G,
      ∀ w : F [⋀^ι]→L[𝕜] G, ContinuousMultilinearMap.alternatization (s w) = w :=
  ⟨b.triangularTruncation hC ∘L ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜,
    b.alternatization_triangularTruncation hC⟩

/-- The alternating maps are closed complemented in the multilinear maps when the source
carries the basis: `alternatization ∘ triangularTruncation` is a continuous linear left inverse
of the inclusion. This is the fibrewise content of the sub-bundle claim of Bourbaki, *Variétés*
7.8.1, there made in characteristic `0` or finite rank. -/
lemma closedComplemented_range_toContinuousMultilinearMapCLM
    (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖) :
    Submodule.ClosedComplemented
      (ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜 :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G).range :=
  (ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜).closedComplemented_range_of_leftInverse
    (ContinuousMultilinearMap.alternatizationCLM 𝕜 ι F G ∘L b.triangularTruncation hC)
    fun w ↦ by simpa using b.alternatization_triangularTruncation hC w

/-- The truncation does real work exactly where division is unavailable. When `(card ι)!`
vanishes in `𝕜` the alternating maps lie in the kernel of the alternatization, so the truncation
cannot be the identity on any nonzero alternating map. -/
lemma triangularTruncation_ne_self_of_factorial_eq_zero
    (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖)
    (h : ((Fintype.card ι).factorial : 𝕜) = 0) {w : F [⋀^ι]→L[𝕜] G} (hw : w ≠ 0) :
    b.triangularTruncation hC w.toContinuousMultilinearMap ≠ w.toContinuousMultilinearMap := by
  intro heq
  refine hw ?_
  have h1 := b.alternatization_triangularTruncation hC w
  rw [heq, ← ContinuousMultilinearMap.alternatizationCLM_apply,
    ContinuousMultilinearMap.alternatizationCLM_toContinuousMultilinearMap_eq_zero
      (by simpa using h)] at h1
  exact h1.symm

end Truncation

end GeneralSchauderBasis

namespace ContinuousAlternatingMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {β : Type*}
  {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [IsUltrametricDist G] [CompleteSpace G]
  {C : ℝ≥0} {m : ℕ∞ω}

/-- Target side. A bounded unconditional basis of `F` makes alternating precomposition `C^m`
for every `m`, `ω` included, and for every source `E`: the truncation is a section of the
alternatization on `F`. Neither index type is ordered here: the truncation needs an order on
both, but which one is immaterial, so the conclusion has none. -/
lemma contDiff_compContinuousLinearMapCLM_of_unconditionalBasis_target
    (b : UnconditionalSchauderBasis β 𝕜 F) (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖) :
    ContDiff 𝕜 m fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT (α := β)
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Equiv.injective _)
  let _ := Classical.decEq ι
  exact contDiff_compContinuousLinearMapCLM_of_section
    (b.triangularTruncation hC ∘L toContinuousMultilinearMapCLM 𝕜)
    (b.alternatization_triangularTruncation hC)

/-- Source side. A bounded unconditional basis of `E` makes alternating precomposition `C^m`
for every `m`, `ω` included, and for every target `F`: the alternating maps on `E` are
complemented in the multilinear maps. -/
lemma contDiff_compContinuousLinearMapCLM_of_unconditionalBasis_source
    (b : UnconditionalSchauderBasis β 𝕜 E) (hC : ∀ i y, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖) :
    ContDiff 𝕜 m fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT (α := β)
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Equiv.injective _)
  let _ := Classical.decEq ι
  exact contDiff_compContinuousLinearMapCLM_of_closedComplemented
    (b.closedComplemented_range_toContinuousMultilinearMapCLM hC)

end ContinuousAlternatingMap
