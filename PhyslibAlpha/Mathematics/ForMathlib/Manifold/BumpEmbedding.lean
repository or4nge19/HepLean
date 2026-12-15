/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.BumpFunction

/-!
# Bump coverings embed a manifold in `ℓ^∞`

A bump covering `fs` of a set `s` of a `C¹` manifold with corners `M`, together with real weights
`w`, defines `fs.lpEmbedding w : M → ℓ^∞(ι, E × ℝ)`, whose `i`-th coordinate at `x` is
`w i • ((fs i x / r) • (φ x - φ (fs.c i)), fs i x)`, where `φ` is the extended chart at the centre
`fs.c i` and `r` the outer radius of the bump `fs i`. On a Hausdorff manifold each coordinate is
`C¹` and near each point only finitely many are nonzero, so for all weights the map is locally
Lipschitz in charts. Near a point of `s` some bump is identically one and its coordinate is an
affine image of the chart at its centre, so for nonzero weights the map is injective on `s` and,
near each point of `s`, antilipschitz in charts. When the weights have finite sublevel sets, the
norm of the image bounds the weight of a bump equal to one at the point, so the map defined by a
bump covering of `M` is proper. Such weights exist on a `σ`-compact manifold, and every compact set
has a finite bump covering without `σ`-compactness.

## i. Overview

The map stands in for a complete Riemannian metric (Nomizu–Ozeki) where only a proper reference
metric, locally bi-Lipschitz to the charts, is needed: arc-length reparametrizations and
Arzelà–Ascoli arguments for curves. It beats Mathlib's `exists_embedding_euclidean_of_compact`
(compact `C^∞` manifolds) on regularity and compactness: `C¹` manifolds, local bounds without
compactness, properness on `σ`-compact manifolds; the price is an infinite-dimensional target and
Lipschitz control in place of an immersion.

* `SmoothBumpCovering.lpEmbedding`: the map `M → ℓ^∞(ι, E × ℝ)` defined by a bump covering and
  weights.

**Implementation notes**

Mathlib's regularity lemmas for bump functions assume `IsManifold I ∞ M`. Here only
`IsManifold I 1 M` is assumed: `SmoothBumpFunction.contMDiff_smul_of_le` is the proof of Mathlib's
`SmoothBumpFunction.contMDiff_smul` with the regularity exposed, through
`SmoothBumpFunction.contMDiff_of_le`. The coordinates follow those of Mathlib's
`SmoothBumpCovering.embeddingPiTangent`, rescaled by the outer radius and recentred, so that a
bump equal to one sees the chart at its centre up to a homothety.

## ii. Key results

* `ContMDiffAt.exists_dist_extChartAt_le`: a map `C¹` at a point is Lipschitz near it, read in any
  extended charts whose domains contain the point and its image.
* `SmoothBumpFunction.contMDiff_smul_of_le`: on a `C^n` manifold, `n ≤ ∞`, a bump times a map `C^n`
  on the source of its chart is `C^n`.
* `SmoothBumpCovering.contMDiff_lpEmbedding_apply`: each coordinate of the embedding is `C¹`.
* `SmoothBumpCovering.exists_dist_lpEmbedding_le`, `SmoothBumpCovering.continuous_lpEmbedding`: for
  all weights, the embedding is locally Lipschitz in charts, hence continuous.
* `SmoothBumpCovering.exists_dist_extChartAt_le`, `SmoothBumpCovering.injOn_lpEmbedding`: for
  nonzero weights, it is locally antilipschitz in charts near, and injective on, the covered set.
* `SmoothBumpCovering.isCompact_inter_preimage_closedBall`,
  `SmoothBumpCovering.isCompact_preimage_closedBall`, `SmoothBumpCovering.isProperMap_lpEmbedding`:
  for weights with finite sublevel sets, the embedding is proper on a closed covered set.
* `SmoothBumpCovering.exists_weight`: on a `σ`-compact manifold such weights exist.
* `SmoothBumpCovering.exists_of_isCompact`, `SmoothBumpCovering.exists_isSubordinate_of_isCompact`:
  a compact set has a finite bump covering, subordinate to any neighbourhoods on a Hausdorff
  manifold.

## iii. Table of contents

- A. Bump coverings embed a manifold in `ℓ^∞`

## iv. References

* K. Nomizu and H. Ozeki, *The existence of complete Riemannian metrics*, Proc. Amer. Math. Soc.
  12 (1961), 889–891.
-/

/-!
## A. Bump coverings embed a manifold in `ℓ^∞`
-/

@[expose] public section

open Set Filter Function Metric
open scoped Topology Manifold NNReal

section Lipschitz

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {n : ℕ∞ω}

/-- A map `C¹` at `y` is Lipschitz near `y` when read from the extended chart at any `x` whose
domain contains `y` into the extended chart at any `z` whose domain contains `f y`. -/
lemma ContMDiffAt.exists_dist_extChartAt_le [IsManifold I' 1 M'] {f : M → M'} {x y : M}
    {z : M'} (hf : ContMDiffAt I I' n f y) (hn : 1 ≤ n) (hy : y ∈ (extChartAt I x).source)
    (hz : f y ∈ (extChartAt I' z).source) :
    ∃ N ∈ 𝓝 y, ∃ A : ℝ≥0, ∀ p ∈ N, ∀ q ∈ N,
      dist (extChartAt I' z (f p)) (extChartAt I' z (f q)) ≤
        A * dist (extChartAt I x p) (extChartAt I x q) := by
  rw [extChartAt_source] at hz
  obtain ⟨A, t, ht, hA⟩ := ((contMDiffAt_iff_of_mem_source (x := x)
    (by rwa [← extChartAt_source (I := I)]) hz).1 (hf.of_le hn)).2.exists_lipschitzOnWith
    I.convex_range
  refine ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' t,
    inter_mem (extChartAt_source_mem_nhds' hy) (by rwa [← mem_map, map_extChartAt_nhds' hy]),
    A, fun p hp q hq ↦ ?_⟩
  simpa only [comp_apply, (extChartAt I x).left_inv hp.1, (extChartAt I x).left_inv hq.1] using
    hA.dist_le_mul (extChartAt I x p) hp.2 (extChartAt I x q) hq.2

/-- A map into a normed space `C¹` at `y` is Lipschitz near `y` when read from the extended chart
at any `x` whose domain contains `y`. -/
lemma ContMDiffAt.exists_dist_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {x y : M} (hf : ContMDiffAt I 𝓘(ℝ, F) n f y) (hn : 1 ≤ n)
    (hy : y ∈ (extChartAt I x).source) :
    ∃ N ∈ 𝓝 y, ∃ A : ℝ≥0, ∀ p ∈ N, ∀ q ∈ N,
      dist (f p) (f q) ≤ A * dist (extChartAt I x p) (extChartAt I x q) := by
  obtain ⟨N, hN, A, hA⟩ := hf.exists_dist_extChartAt_le hn hy (mem_extChartAt_source (f y))
  refine ⟨N, hN, A, fun p hp q hq ↦ ?_⟩
  have h := hA p hp q hq
  rwa [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, id_eq] at h

end Lipschitz

section Bump

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ∞ω} [IsManifold I n M] {c : M}

/-- On a `C^n` manifold, `n ≤ ∞`, a bump function times a map `C^n` on the source of its chart is
`C^n`. -/
lemma SmoothBumpFunction.contMDiff_smul_of_le (f : SmoothBumpFunction I c) (hn : n ≤ ∞)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : M → G}
    (hg : ContMDiffOn I 𝓘(ℝ, G) n g (chartAt H c).source) :
    ContMDiff I 𝓘(ℝ, G) n fun x ↦ f x • g x := by
  refine contMDiff_of_tsupport fun x hx ↦ ?_
  have hxc : x ∈ (chartAt H c).source :=
    f.tsupport_subset_chartAt_source (tsupport_smul_subset_left _ _ hx)
  exact (f.contMDiff_of_le hn x).smul
    ((hg x hxc).contMDiffAt ((chartAt H c).open_source.mem_nhds hxc))

end Bump

namespace SmoothBumpCovering

open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Compact

/-- Given a bump function at every point, finitely many of them, centred in a compact set `K`, form
a bump covering of `K`. -/
lemma exists_finset_of_isCompact (b : ∀ x, SmoothBumpFunction I x) {K : Set M}
    (hK : IsCompact K) :
    ∃ (t : Finset M) (fs : SmoothBumpCovering t I M K), ∀ i, fs.c i = i ∧ ⇑(fs i) = ⇑(b i) := by
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x ↦ {y | ⇑(b x) =ᶠ[𝓝 y] 1})
    fun x _ ↦ (b x).eventuallyEq_one.eventuallyEq_nhds
  refine ⟨t, ⟨Subtype.val, fun i ↦ b i, fun i ↦ htK i i.2, locallyFinite_of_finite _,
    fun x hx ↦ ?_⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hKt hx)
  exact ⟨⟨i, hi⟩, hxi⟩

/-- A compact set has a finite bump covering, with no `σ`-compactness assumption. -/
lemma exists_of_isCompact {K : Set M} (hK : IsCompact K) :
    ∃ t : Finset M, Nonempty (SmoothBumpCovering t I M K) :=
  (exists_finset_of_isCompact (fun _ ↦ Classical.arbitrary _) hK).imp fun _ ⟨fs, _⟩ ↦ ⟨fs⟩

/-- On a Hausdorff manifold, a compact set has a finite bump covering subordinate to any choice of
neighbourhoods of its points, with no `σ`-compactness assumption. -/
lemma exists_isSubordinate_of_isCompact [T2Space M] {K : Set M} (hK : IsCompact K)
    {U : M → Set M} (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ (t : Finset M) (fs : SmoothBumpCovering t I M K), fs.IsSubordinate U := by
  have hb : ∀ x, ∃ f : SmoothBumpFunction I x, x ∈ K → tsupport f ⊆ U x := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (hU x hx)
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨Classical.arbitrary _, fun h ↦ absurd h hx⟩
  choose b hb using hb
  obtain ⟨t, fs, hfs⟩ := exists_finset_of_isCompact b hK
  refine ⟨t, fs, fun i ↦ ?_⟩
  have hi := fs.c_mem' i
  rw [(hfs i).1] at hi
  rw [(hfs i).2, (hfs i).1]
  exact hb i hi

end Compact

variable {ι : Type*}

section Embedding

variable {s : Set M} (fs : SmoothBumpCovering ι I M s) (w : ι → ℝ)

/-- The map `M → ℓ^∞(ι, E × ℝ)` defined by a bump covering `fs` and weights `w`: its `i`-th
coordinate is `w i • ((fs i x / r) • (φ x - φ (fs.c i)), fs i x)`, where `φ` is the extended chart
at `fs.c i` and `r` the outer radius of `fs i`. -/
noncomputable def lpEmbedding (x : M) : lp (fun _ : ι ↦ E × ℝ) ∞ :=
  ⟨fun i ↦ w i • ((fs i x / (fs i).rOut) •
      (extChartAt I (fs.c i) x - extChartAt I (fs.c i) (fs.c i)), fs i x), by
    refine (memℓp_zero (E := fun _ : ι ↦ E × ℝ) ?_).of_exponent_ge (p := ∞) zero_le
    refine (fs.point_finite x).subset fun i hi h ↦ hi ?_
    rw [h, zero_div, zero_smul, Prod.mk_zero_zero, smul_zero]⟩

/-- The coordinates of the embedding. -/
@[simp]
lemma lpEmbedding_apply (x : M) (i : ι) :
    fs.lpEmbedding w x i = w i • ((fs i x / (fs i).rOut) •
      (extChartAt I (fs.c i) x - extChartAt I (fs.c i) (fs.c i)), fs i x) :=
  rfl

/-- Off the support of the bump `fs i`, the `i`-th coordinate vanishes. -/
lemma lpEmbedding_apply_of_eq_zero {x : M} {i : ι} (h : fs i x = 0) :
    fs.lpEmbedding w x i = 0 := by
  rw [lpEmbedding_apply, h, zero_div, zero_smul, Prod.mk_zero_zero, smul_zero]

/-- Where the bump `fs i` is one, the `i`-th coordinate is an affine image of the chart at its
centre. -/
lemma lpEmbedding_apply_of_eq_one {x : M} {i : ι} (h : fs i x = 1) :
    fs.lpEmbedding w x i =
      w i • ((fs i).rOut⁻¹ • (extChartAt I (fs.c i) x - extChartAt I (fs.c i) (fs.c i)), 1) := by
  rw [lpEmbedding_apply, h, one_div]

/-- Each coordinate of the embedding is its bump times a map defined on the source of the chart at
its centre. -/
lemma lpEmbedding_apply_eq_smul (x : M) (i : ι) :
    fs.lpEmbedding w x i = fs i x • w i •
      ((fs i).rOut⁻¹ • (extChartAt I (fs.c i) x - extChartAt I (fs.c i) (fs.c i)), (1 : ℝ)) := by
  rw [lpEmbedding_apply, smul_comm (fs i x), Prod.smul_mk (fs i x), smul_smul, ← div_eq_mul_inv,
    smul_eq_mul, mul_one]

/-- The norm of the embedding bounds every weighted bump. -/
lemma abs_mul_le_norm_lpEmbedding (x : M) (i : ι) : |w i| * fs i x ≤ ‖fs.lpEmbedding w x‖ :=
  calc |w i| * fs i x = ‖(fs.lpEmbedding w x i).2‖ := by
        rw [lpEmbedding_apply, Prod.smul_snd, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (fs i).nonneg]
    _ ≤ ‖fs.lpEmbedding w x i‖ := norm_snd_le _
    _ ≤ ‖fs.lpEmbedding w x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ i

/-- A coordinate with nonzero weight whose bump is one at `x` separates `x` from every other
point. -/
lemma eq_of_lpEmbedding_apply_eq {i : ι} (hi : w i ≠ 0) {x y : M} (hx : fs i x = 1)
    (h : fs.lpEmbedding w x i = fs.lpEmbedding w y i) : x = y := by
  rw [lpEmbedding_apply, lpEmbedding_apply, smul_right_inj hi, Prod.mk.injEq, hx] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [← h₂, smul_right_inj (one_div_pos.2 (fs i).rOut_pos).ne', sub_left_inj] at h₁
  exact (extChartAt I (fs.c i)).injOn (fs.mem_extChartAt_source_of_eq_one hx)
    (fs.mem_extChartAt_source_of_eq_one h₂.symm) h₁

/-- For nonzero weights, the embedding separates each point of the covered set from every point. -/
lemma eq_of_lpEmbedding_eq (hw : ∀ i, w i ≠ 0) {x y : M} (hx : x ∈ s)
    (h : fs.lpEmbedding w x = fs.lpEmbedding w y) : x = y :=
  fs.eq_of_lpEmbedding_apply_eq w (hw _) (fs.apply_ind x hx) (by rw [h])

/-- For nonzero weights, the embedding is injective on the covered set. -/
lemma injOn_lpEmbedding (hw : ∀ i, w i ≠ 0) : InjOn (fs.lpEmbedding w) s :=
  fun _ hx _ _ h ↦ fs.eq_of_lpEmbedding_eq w hw hx h

/-- On a `σ`-compact manifold the index type of a bump covering is countable, so it carries
weights at least one with finite sublevel sets. -/
lemma exists_weight [SigmaCompactSpace M] (fs : SmoothBumpCovering ι I M s) :
    ∃ w : ι → ℝ, (∀ i, 1 ≤ w i) ∧ ∀ R : ℝ, {i | |w i| ≤ R}.Finite := by
  have : Countable ι := countable_univ_iff.1
    (fs.locallyFinite.countable_univ fun i ↦ (fs i).nonempty_support)
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  refine ⟨fun i ↦ e i + 1, fun i ↦ le_add_of_nonneg_left (Nat.cast_nonneg _), fun R ↦
    ((finite_Iic ⌊R⌋₊).preimage he.injOn).subset fun i hi ↦ ?_⟩
  exact Nat.le_floor ((le_add_of_nonneg_right zero_le_one).trans ((le_abs_self _).trans hi))

section IsManifold

variable [IsManifold I 1 M]

/-- For nonzero weights, near each point `x` of the covered set, the chart at `x` is Lipschitz with
respect to the embedding. -/
lemma exists_dist_extChartAt_le (hw : ∀ i, w i ≠ 0) {x : M} (hx : x ∈ s) :
    ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (extChartAt I x y) (extChartAt I x z) ≤
        A * dist (fs.lpEmbedding w y) (fs.lpEmbedding w z) := by
  obtain ⟨j, hj⟩ := fs.eventuallyEq_one' x hx
  have hr := (fs j).rOut_pos
  have hwj := abs_pos.2 (hw j)
  obtain ⟨N, hN, L, hL⟩ := (contMDiffAt_extChartAt (I := I) (x := x) (n := 1)).exists_dist_le
    le_rfl (fs.mem_extChartAt_source_of_eq_one hj.eq_of_nhds)
  refine ⟨N ∩ {y | fs j y = 1}, inter_mem hN hj,
    L * ((fs j).rOut / |w j|).toNNReal, fun y hy z hz ↦ (hL y hy.1 z hz.1).trans ?_⟩
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (div_nonneg hr.le (abs_nonneg _)), mul_assoc]
  gcongr
  have key : |w j| * (fs j).rOut⁻¹ *
      dist (extChartAt I (fs.c j) y) (extChartAt I (fs.c j) z) ≤
        dist (fs.lpEmbedding w y) (fs.lpEmbedding w z) :=
    calc _ = ‖(fs.lpEmbedding w y j).1 - (fs.lpEmbedding w z j).1‖ := by
          rw [fs.lpEmbedding_apply_of_eq_one w hy.2, fs.lpEmbedding_apply_of_eq_one w hz.2,
            Prod.smul_fst, Prod.smul_fst, ← smul_sub, ← smul_sub, sub_sub_sub_cancel_right,
            norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
            dist_eq_norm, mul_assoc]
      _ ≤ _ := by
          have h := lp.norm_apply_le_norm ENNReal.top_ne_zero
            (fs.lpEmbedding w y - fs.lpEmbedding w z) j
          rw [lp.coeFn_sub, Pi.sub_apply] at h
          rw [dist_eq_norm (fs.lpEmbedding w y), ← Prod.fst_sub]
          exact (norm_fst_le _).trans h
  calc dist (extChartAt I (fs.c j) y) (extChartAt I (fs.c j) z)
      = (fs j).rOut / |w j| * (|w j| * (fs j).rOut⁻¹ *
          dist (extChartAt I (fs.c j) y) (extChartAt I (fs.c j) z)) := by
        rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hwj.ne', mul_inv_cancel₀ hr.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left key (div_nonneg hr.le (abs_nonneg _))

section T2Space

variable [T2Space M]

/-- Each coordinate of the embedding is `C¹`. -/
lemma contMDiff_lpEmbedding_apply (i : ι) :
    ContMDiff I 𝓘(ℝ, E × ℝ) 1 fun x ↦ fs.lpEmbedding w x i := by
  refine ((fs i).contMDiff_smul_of_le (n := 1) ENat.LEInfty.out fun y hy ↦
    ContDiff.comp_contMDiffWithinAt (g := fun e : E ↦
      w i • ((fs i).rOut⁻¹ • (e - extChartAt I (fs.c i) (fs.c i)), (1 : ℝ))) (by fun_prop)
      (contMDiffOn_extChartAt y hy)).congr fun x ↦ ?_
  exact fs.lpEmbedding_apply_eq_smul w x i

/-- For all weights, near each point `x` the embedding is Lipschitz with respect to the chart at
`x`. -/
lemma exists_dist_lpEmbedding_le (x : M) :
    ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (fs.lpEmbedding w y) (fs.lpEmbedding w z) ≤
        A * dist (extChartAt I x y) (extChartAt I x z) := by
  obtain ⟨t, ht, hfin⟩ := fs.locallyFinite x
  have h : ∀ i, ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (fs.lpEmbedding w y i) (fs.lpEmbedding w z i) ≤
        A * dist (extChartAt I x y) (extChartAt I x z) := fun i ↦
    (fs.contMDiff_lpEmbedding_apply w i x).exists_dist_le le_rfl (mem_extChartAt_source x)
  choose N hN A hA using h
  refine ⟨t ∩ ⋂ i ∈ {i | (support (fs i) ∩ t).Nonempty}, N i,
    inter_mem ht ((biInter_mem hfin).2 fun i _ ↦ hN i), hfin.toFinset.sup A,
    fun y hy z hz ↦ ?_⟩
  rw [dist_eq_norm (fs.lpEmbedding w y)]
  refine lp.norm_le_of_forall_le (by positivity) fun i ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, ← dist_eq_norm]
  by_cases hi : (support (fs i) ∩ t).Nonempty
  · exact (hA i y (mem_iInter₂.1 hy.2 i hi) z (mem_iInter₂.1 hz.2 i hi)).trans
      (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.2 (Finset.le_sup (hfin.mem_toFinset.2 hi))) dist_nonneg)
  · rw [fs.lpEmbedding_apply_of_eq_zero w (notMem_support.1 fun h ↦ hi ⟨y, h, hy.1⟩),
      fs.lpEmbedding_apply_of_eq_zero w (notMem_support.1 fun h ↦ hi ⟨z, h, hz.1⟩), dist_self]
    positivity

/-- For all weights, the embedding is continuous. -/
lemma continuous_lpEmbedding : Continuous (fs.lpEmbedding w) :=
  continuous_iff_continuousAt.2 fun x ↦ by
    obtain ⟨N, hN, A, hA⟩ := fs.exists_dist_lpEmbedding_le w x
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
      dist_nonneg) (eventually_of_mem hN fun y hy ↦ hA y hy x (mem_of_mem_nhds hN)) ?_)
    simpa only [dist_self, mul_zero] using
      ((continuousAt_extChartAt (I := I) x).tendsto.dist
        (tendsto_const_nhds (x := extChartAt I x x))).const_mul (A : ℝ)

/-- For weights with finite sublevel sets, the points of a closed covered set mapped into a closed
ball form a compact set. -/
lemma isCompact_inter_preimage_closedBall (hs : IsClosed s)
    (hw : ∀ R : ℝ, {i | |w i| ≤ R}.Finite) (y : lp (fun _ : ι ↦ E × ℝ) ∞) (R : ℝ) :
    IsCompact (s ∩ fs.lpEmbedding w ⁻¹' closedBall y R) := by
  refine ((hw (‖y‖ + R)).isCompact_biUnion fun i _ ↦ (fs i).hasCompactSupport.isCompact)
    |>.of_isClosed_subset (hs.inter (isClosed_closedBall.preimage (fs.continuous_lpEmbedding w)))
    fun x hx ↦ mem_iUnion₂.2 ⟨fs.ind x hx.1, ?_, subset_tsupport _ (fs.mem_support_ind x hx.1)⟩
  have h := fs.abs_mul_le_norm_lpEmbedding w x (fs.ind x hx.1)
  rw [fs.apply_ind x hx.1, mul_one] at h
  exact h.trans (norm_le_of_mem_closedBall (mem_preimage.1 hx.2))

end T2Space

end IsManifold

end Embedding

section Univ

variable (fs : SmoothBumpCovering ι I M) (w : ι → ℝ)

/-- For nonzero weights, the embedding defined by a bump covering of `M` is injective. -/
lemma injective_lpEmbedding (hw : ∀ i, w i ≠ 0) : Injective (fs.lpEmbedding w) :=
  injOn_univ.1 (fs.injOn_lpEmbedding w hw)

variable [IsManifold I 1 M] [T2Space M]

/-- For weights with finite sublevel sets, the preimage of a closed ball under the embedding
defined by a bump covering of `M` is compact. -/
lemma isCompact_preimage_closedBall (hw : ∀ R : ℝ, {i | |w i| ≤ R}.Finite)
    (y : lp (fun _ : ι ↦ E × ℝ) ∞) (R : ℝ) :
    IsCompact (fs.lpEmbedding w ⁻¹' closedBall y R) := by
  simpa only [univ_inter] using fs.isCompact_inter_preimage_closedBall w isClosed_univ hw y R

/-- For weights with finite sublevel sets, the embedding defined by a bump covering of `M` is a
proper map. -/
lemma isProperMap_lpEmbedding (hw : ∀ R : ℝ, {i | |w i| ≤ R}.Finite) :
    IsProperMap (fs.lpEmbedding w) :=
  isProperMap_iff_isCompact_preimage.2 ⟨fs.continuous_lpEmbedding w, fun _ hK ↦
    (hK.isBounded.subset_closedBall 0).elim fun R hR ↦
      (fs.isCompact_preimage_closedBall w hw 0 R).of_isClosed_subset
        (hK.isClosed.preimage (fs.continuous_lpEmbedding w)) (preimage_mono hR)⟩

end Univ

end SmoothBumpCovering
