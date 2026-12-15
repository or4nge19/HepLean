/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Metrizable
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.SpecificFunctions
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Cauchy
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.InextendibleLimit
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.Ladder

/-!
# Cauchy hypersurfaces give global hyperbolicity

A closed cone structure on a paracompact Hausdorff manifold modelled on a finite-dimensional
space is globally hyperbolic (Minguzzi's Definition 2.20 (β): causal, with compact causal emeralds
`J⁺(K₁) ∩ J⁻(K₂)`) as soon as no future inextendible causal ray and past inextendible causal ray
have every point of the first related to every point of the second by the closure of `J`. The
proof applies the limit curve theorem (Minguzzi, Theorem 2.14) once, to causal curves through a
sequence of the emerald whose endpoints converge to distinct points; when the endpoints converge
to one point, the sequence converges to it by strong causality. Neither time functions, nor
timelike vectors, nor causal plainness enter, and closedness of `J` is not assumed: it follows.

## i. Overview

A Cauchy hypersurface excludes such pairs: under causal plainness the rays end in its
chronological future and past (crossing,
`ConeStructure.IsCauchyHypersurface.eventually_mem_chronoFuture`),
and a relation between them would join two of its points chronologically by push-up. Without
plainness the strict causal criterion does the same through acausality.

**Implementation notes**

A compact set lies in a clopen σ-compact union of components. Applying this to a convergent
sequence of starting points and its limit keeps each entire path in one such open submanifold.
The closed inclusion preserves inextendibility. No enumeration of all components is needed.
In the σ-compact case paracompactness follows from
`Manifold.locallyCompact_of_finiteDimensional` and `paracompact_of_locallyCompact_sigmaCompact`.

The limit curve theorem asks for distinct limit endpoints; the diagonal case is strong causality,
which causal simplicity gives on a locally compact manifold
(`ConeStructure.IsCausallySimple.isStronglyCausalOn`).

Causal plainness, or the strict criterion, cannot be dropped: the plane with Minkowski's cones
widened on `t = 0` to admit the spatial direction `x' > 0` and on `t = 1` to admit `x' < 0` is
proper, its time slices are Cauchy hypersurfaces, and a diamond is unbounded. Closedness of
the cones cannot be dropped either: Minkowski's open cone satisfies the strict criterion and has
a noncompact emerald (`Counterexample.CauchyHyperbolic`).

## ii. Key results

* `ConeStructure.isCausal_of_no_inextendible_pair`: a causal loop repeated is an
  inextendible pair, so excluding them gives causality; no regularity is used.
* `ConeStructure.IsGloballyHyperbolic.forall_exists_notMem_closure`: the converse on any
  Hausdorff manifold, without any regularity of the cones.
* `ConeStructure.exists_tendsto_isCausalPath_of_no_inextendible_pair`: convergence of
  reparametrized paths in the compact-open topology.
* `ConeStructure.exists_tendsto_of_no_inextendible_pair`: causal paths with endpoints
  converging to distinct points converge at any marked parameters, up to a subsequence, to a
  point of the limit diamond; `ConeStructure.exists_tendsto_of_causalLE_of_no_inextendible_pair`:
  the same for sequences between converging sequences, on the diagonal too.
* `ConeStructure.isCausallySimple_of_no_inextendible_pair`: `J` is then closed.
* `ConeStructure.isGloballyHyperbolic_of_no_inextendible_pair`: **no inextendible pair
  gives global hyperbolicity.**
* `ConeStructure.isGloballyHyperbolic_iff_forall_exists_notMem_closure` gives the equivalence
  for a Baire model and σ-compact connected components.
* `ConeStructure.IsCauchyHypersurface.exists_notMem_closure_causalLE`,
  `ConeStructure.exists_notMem_closure_causalLE_of_forall_existsUnique`: Cauchy hypersurfaces, and
  sets meeting the strict causal criterion, exclude inextendible pairs.
* `ConeStructure.IsCauchyHypersurface.isGloballyHyperbolic_of_nonempty`,
  `ConeStructure.IsCauchyHypersurface.isGloballyHyperbolic`: **a Cauchy hypersurface of a closed
  causally plain cone structure gives global hyperbolicity** (O'Neill, Corollary 14.39).
* `ConeStructure.isGloballyHyperbolic_of_forall_existsUnique`,
  `ConeStructure.IsAcausal.isGloballyHyperbolic`: the same for the strict causal criterion,
  without plainness (Minguzzi, Theorem 2.43, second part).

O'Neill's Corollary 14.39 is stated for smooth spacetimes, through Cauchy developments and piecewise
smooth causal curves; here the cone structure is closed and causally plain with nonempty
chronological pasts and futures, on a manifold with corners, and causal curves are locally
Lipschitz (their comparison with O'Neill's is not proved here). Minguzzi's Theorem 2.43 asks an
acausal topological hypersurface `S` with `D(S) = M`; the strict criterion here asks no hypersurface
structure, and nonempty chronological pasts and futures instead.

## iii. Table of contents

- A. Cauchy hypersurfaces give global hyperbolicity
- B. Causal loops
- C. Inextendibility in a globally hyperbolic cone structure
- D. Limits of marked causal paths
- E. Cauchy hypersurfaces separate inextendible rays
- F. Global hyperbolicity from a Cauchy hypersurface

## iv. References

* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) 1930001, arXiv:1709.06494: Theorem 2.14, pp. 28–29; Definition 2.20, p. 47;
  Definition 2.21 and Theorem 2.43, pp. 52–55.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Definition 14.28, p. 415; Corollary 14.39, p. 422.
-/

/-!
## A. Cauchy hypersurfaces give global hyperbolicity
-/

@[expose] public section

open Set Filter
open scoped Topology Manifold

/-- A periodic map taking two values has no limit at `+∞` on `[t₀, ∞)`. -/
lemma Function.Periodic.isFutureInextendibleOn {M : Type*} [TopologicalSpace M] [T1Space M]
    {δ : ℝ → M} {c : ℝ} (hδ : Function.Periodic δ c) (hc₀ : c ≠ 0) {a b : ℝ} (hab : δ a ≠ δ b)
    (t₀ : ℝ) : IsFutureInextendibleOn δ (Ici t₀) := by
  wlog hc : 0 < c generalizing c
  · exact this hδ.neg (neg_ne_zero.2 hc₀) (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hc) hc₀))
  have key : ∀ x p, Tendsto (fun t : Ici t₀ ↦ δ t) atTop (𝓝 p) → δ x = p := by
    intro x p hp
    obtain ⟨N, hN⟩ := exists_nat_ge ((t₀ - x) / c)
    have hmem : ∀ n : ℕ, x + ((N + n : ℕ) : ℝ) * c ∈ Ici t₀ := fun n ↦ by
      have h := (div_le_iff₀ hc).1 hN
      have hn : (N : ℝ) * c ≤ ((N + n : ℕ) : ℝ) * c := by
        gcongr
        exact_mod_cast Nat.le_add_right N n
      exact mem_Ici.2 (by linarith)
    have hu : Tendsto (fun n : ℕ ↦ x + ((N + n : ℕ) : ℝ) * c) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (((tendsto_natCast_atTop_atTop).comp
        (tendsto_add_atTop_nat N)).atTop_mul_const hc |>.congr fun n ↦ by simp [add_comm])
    have hu' : Tendsto (fun n : ℕ ↦ (⟨_, hmem n⟩ : Ici t₀)) atTop atTop :=
      tendsto_atTop.2 fun b ↦ (tendsto_atTop.1 hu b).mono fun _ hn ↦ hn
    exact tendsto_const_nhds_iff.1 ((hp.comp hu').congr fun n ↦ (hδ.nat_mul (N + n)) x)
  exact fun p _ hp ↦ hab ((key a p hp).trans (key b p hp).symm)

/-- A periodic map taking two values has no limit at `-∞` on `(-∞, t₀]`. -/
lemma Function.Periodic.isPastInextendibleOn {M : Type*} [TopologicalSpace M] [T1Space M]
    {δ : ℝ → M} {c : ℝ} (hδ : Function.Periodic δ c) (hc : c ≠ 0) {a b : ℝ} (hab : δ a ≠ δ b)
    (t₀ : ℝ) : IsPastInextendibleOn δ (Iic t₀) := by
  have h := (Function.Periodic.isFutureInextendibleOn (δ := fun t ↦ δ (-t)) (c := c)
    (fun t ↦ by simpa only [neg_add, ← sub_eq_add_neg] using hδ.sub_eq (-t)) hc (a := -a) (b := -b)
    (by simpa using hab) (-t₀))
  have e : Neg.neg ⁻¹' Ici (-t₀) = Iic t₀ := by ext; simp
  rw [← e]
  simpa using isPastInextendibleIn_comp_neg_iff.2 h

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {C : ConeStructure I M}
  {γ : ℝ → M} {p q z : M} {S : Set M}

/-- In a causal cone structure acausality is Mathlib's antichain condition for `J`: the clause of
`ConeStructure.IsAcausal` on causal loops through the set is then automatic. -/
lemma IsCausal.isAcausal_iff_isAntichain (hC : C.IsCausal) :
    C.IsAcausal S ↔ IsAntichain C.CausalLE S :=
  (_root_.Manifold.ConeStructure.isAcausal_iff_isAntichain C).trans
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun p _ ↦ hC p⟩⟩

/-!
## B. Causal loops
-/

/-- A causal loop on `[0, 1]` repeated with period one is a causal curve on `ℝ`. -/
lemma IsCausalCurveOn.comp_fract (hγ : C.IsCausalCurveOn γ (Icc 0 1)) (h : γ 0 = γ 1) :
    C.IsCausalCurveOn (fun t ↦ γ (Int.fract t)) univ := by
  have hk : ∀ k : ℤ, C.IsCausalCurveOn (fun t ↦ γ (Int.fract t)) (Icc (k : ℝ) (k + 1)) := by
    intro k
    have e : (fun t : ℝ ↦ 1 * t + -k) ⁻¹' Icc 0 1 = Icc (k : ℝ) (k + 1) := by
      ext t
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have c := hγ.comp_mul_add_of_pos one_pos (-k)
    rw [e] at c
    refine c.congr fun t ht ↦ ?_
    rcases ht.2.eq_or_lt with rfl | hlt
    · have e₁ : (1 : ℝ) * (k + 1) + -k = 1 := by ring
      simp only [Int.fract_add_one, Int.fract_intCast, e₁, h]
    · rw [← Int.self_sub_floor, Int.floor_eq_iff.2 ⟨ht.1, hlt⟩]
      simp only [one_mul, sub_eq_add_neg]
  have hN : ∀ (k : ℤ) (n : ℕ),
      C.IsCausalCurveOn (fun t ↦ γ (Int.fract t)) (Icc (k : ℝ) (k + n)) := by
    intro k n
    induction n with
    | zero => exact (hk k).mono (Icc_subset_Icc le_rfl (by simp)) ordConnected_Icc
    | succ n ih =>
      have h' := hk (k + n)
      push_cast at h' ⊢
      exact ih.union_Icc (by rwa [add_assoc] at h')
  refine isCausalCurveOn_of_forall_Icc ordConnected_univ fun a b _ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (b - ⌊a⌋)
  exact (hN ⌊a⌋ n).mono (Icc_subset_Icc (Int.floor_le a) (by linarith)) ordConnected_Icc

/-- **A causal loop repeated** is a causal curve on `ℝ` through its point, of period one, without
past or future endpoint, each of whose points is causally before each other one. -/
lemma CausalPrec.exists_periodic (h : C.CausalPrec p p) :
    ∃ δ : ℝ → M, Function.Periodic δ 1 ∧ C.IsCausalCurveOn δ univ ∧ δ 0 = p ∧
      (∀ t₀, IsFutureInextendibleOn δ (Ici t₀)) ∧ (∀ t₀, IsPastInextendibleOn δ (Iic t₀)) ∧
      ∀ a b, C.CausalLE (δ a) (δ b) := by
  have := I.t1Space M
  obtain ⟨γ, hγ, h0, h1⟩ := h
  have hper : Function.Periodic (fun t ↦ γ (Int.fract t)) 1 := fun t ↦ by
    simp only [Int.fract_add_one]
  have hcaus := hγ.comp_fract (h0.trans h1.symm)
  obtain ⟨t₁, ht₁, hne⟩ := hγ.exists_ne zero_lt_one
  have hlt : t₁ < 1 := ht₁.2.lt_of_ne fun h' ↦ hne (by rw [h', h1, h0])
  have hne' : γ (Int.fract t₁) ≠ γ (Int.fract 0) := by
    rwa [Int.fract_eq_self.2 ⟨ht₁.1, hlt⟩, Int.fract_zero]
  refine ⟨_, hper, hcaus, by simp [h0], fun t₀ ↦ hper.isFutureInextendibleOn one_ne_zero hne' t₀,
    fun t₀ ↦ hper.isPastInextendibleOn one_ne_zero hne' t₀, fun a b ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (a - b)
  have hb := (hper.nat_mul n) b
  simp only [mul_one] at hb
  rw [← hb]
  exact hcaus.causalLE_of_le (mem_univ _) (mem_univ _) (by linarith)

/-- **No inextendible pair gives causality.** If no future inextendible causal ray and past
inextendible causal ray have every point of the first related to every point of the second by the
closure of `J`, there is no closed causal curve: repeated, it would be such a pair. -/
lemma isCausal_of_no_inextendible_pair
    (h : ∀ α β : ℝ → M, C.IsCausalCurveOn α (Ici 0) → IsFutureInextendibleOn α (Ici 0) →
      C.IsCausalCurveOn β (Iic 0) → IsPastInextendibleOn β (Iic 0) →
      ∃ a ∈ Ici (0 : ℝ), ∃ b ∈ Iic (0 : ℝ), (α a, β b) ∉ closure {z : M × M | C.CausalLE z.1 z.2}) :
    C.IsCausal := fun p hp ↦ by
  obtain ⟨δ, -, hδ, -, hf, hpast, hJ⟩ := hp.exists_periodic
  obtain ⟨a, -, b, -, hab⟩ := h δ δ (hδ.mono (subset_univ _) ordConnected_Ici) (hf 0)
    (hδ.mono (subset_univ _) ordConnected_Iic) (hpast 0)
  exact hab (subset_closure (hJ a b))

/-!
## C. Inextendibility in a globally hyperbolic cone structure
-/

/-- A causal curve with a cluster point of strong causality at its future end converges
to that point. Between two visits to a small neighbourhood it stays in a prescribed one. -/
lemma IsStronglyCausalAt.tendsto_of_mapClusterPt {s : Set ℝ} (h : C.IsStronglyCausalAt p)
    (hγ : C.IsCausalCurveOn γ s) (hp : MapClusterPt p atTop (fun t : s ↦ γ t)) :
    Tendsto (fun t : s ↦ γ t) atTop (𝓝 p) := by
  refine (𝓝 p).basis_sets.tendsto_right_iff.2 fun U hU ↦ ?_
  obtain ⟨V, hV, -, hsub⟩ := isStronglyCausalAt_iff_causalLE.1 h U hU
  have hf := mapClusterPt_iff_frequently.1 hp V hV
  obtain ⟨a, ha⟩ := hf.exists
  filter_upwards [eventually_ge_atTop a] with t ht
  obtain ⟨b, hb, htb⟩ := (hf.and_eventually (eventually_ge_atTop t)).exists
  exact hsub _ ha _ _ hb (hγ.causalLE_of_le a.2 t.2 ht) (hγ.causalLE_of_le t.2 b.2 htb)

/-- A future inextendible causal curve eventually leaves each compact subset of a
strongly causal region. -/
lemma IsStronglyCausalOn.eventually_notMem_of_isFutureInextendibleOn
    (h : C.IsStronglyCausalOn S) (hS : IsCompact S) {s : Set ℝ}
    (hγ : C.IsCausalCurveOn γ s) (hi : IsFutureInextendibleOn γ s) :
    ∀ᶠ t : s in atTop, γ t ∉ S := by
  by_contra! hf
  obtain ⟨x, hx, hcl⟩ := hS.exists_mapClusterPt_of_frequently hf
  exact hi x trivial ((h x hx).tendsto_of_mapClusterPt hγ hcl)

/-- In a Hausdorff globally hyperbolic manifold the future end of a future inextendible
causal curve escapes the causal past of every compact set. -/
lemma IsGloballyHyperbolic.eventually_notMem_causalPast [T2Space M]
    (h : C.IsGloballyHyperbolic) (hS : IsCompact S) {s : Set ℝ}
    (hγ : C.IsCausalCurveOn γ s) (hi : IsFutureInextendibleOn γ s) :
    ∀ᶠ t : s in atTop, γ t ∉ C.causalPast S := by
  obtain ⟨a, ha⟩ := IsFutureInextendibleIn.nonempty hi ⟨γ 0, trivial⟩
  have hK := h.isCompact_causalFuture_inter_causalPast (isCompact_singleton (x := γ a)) hS
  have hsc : C.IsStronglyCausalOn (C.causalFuture {γ a} ∩ C.causalPast S) :=
    fun x _ ↦ h.isStronglyCausalOn x trivial
  filter_upwards [hsc.eventually_notMem_of_isFutureInextendibleOn hK hγ hi,
    eventually_ge_atTop (⟨a, ha⟩ : s)] with t ht hat
  exact fun hp ↦ ht ⟨C.mem_causalFuture_singleton.2 (hγ.causalLE_of_le ha t.2 hat), hp⟩

/-- Global hyperbolicity excludes inextendible pairs related by the closure of `J`.
In fact the future ray eventually escapes the past of the initial point of the other ray. -/
lemma IsGloballyHyperbolic.forall_exists_notMem_closure [T2Space M]
    (hc : C.IsGloballyHyperbolic) :
    ∀ α β : ℝ → M, C.IsCausalCurveOn α (Ici 0) → IsFutureInextendibleOn α (Ici 0) →
      C.IsCausalCurveOn β (Iic 0) → IsPastInextendibleOn β (Iic 0) →
      ∃ a ∈ Ici (0 : ℝ), ∃ b ∈ Iic (0 : ℝ),
        (α a, β b) ∉ closure {z : M × M | C.CausalLE z.1 z.2} := by
  intro α β hα hi _ _
  obtain ⟨a, ha⟩ :=
    (hc.eventually_notMem_causalPast (isCompact_singleton (x := β 0)) hα hi).exists
  rw [hc.isClosed_causalLE.closure_eq]
  exact ⟨a, a.2, 0, le_rfl, fun h ↦ ha (C.mem_causalPast_singleton.2 h)⟩

/-- Closedness of the cone bundle is inherited by open submanifolds. -/
lemma IsClosedConeBundle.restrict [IsManifold I 1 M] (hc : C.IsClosedConeBundle)
    (U : TopologicalSpace.Opens M) : (C.restrict U).IsClosedConeBundle := by
  have hf := (contMDiff_subtype_val (I := I) (U := U) (n := 1)).continuous_tangentMap le_rfl
  have he : tangentMap I I (Subtype.val : U → M) =
      fun v : TangentBundle I U ↦ (⟨v.1, v.2⟩ : TangentBundle I M) := by
    funext v
    simp only [tangentMap, mfderiv_subtype_val]
    rfl
  rw [he] at hf
  exact IsClosed.preimage hf hc

/-!
## D. Limits of marked causal paths
-/

/-- A point of the diamond of two distinct points lies on a causal path from the first to the
second. -/
lemma exists_isCausalPath_of_mem_diamond (hz : z ∈ C.diamond p q) (hpq : p ≠ q) :
    ∃ c : C(unitInterval, M), C.IsCausalPath c ∧ c 0 = p ∧ c 1 = q ∧ ∃ t, c t = z := by
  rw [mem_diamond] at hz
  have hcurve : ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) →
      ∃ c : C(unitInterval, M), C.IsCausalPath c ∧ ∀ t : unitInterval, c t = γ t := by
    intro γ hγ
    let c : C(unitInterval, M) :=
      ⟨(Icc 0 1).domRestrict γ, continuousOn_iff_continuous_domRestrict.1 hγ.continuousOn⟩
    exact ⟨c, hγ.congr fun t ht ↦ (IccExtend_of_mem (zero_le_one' ℝ) c ht).symm, fun _ ↦ rfl⟩
  have hprec : ∀ {x y : M}, C.CausalLE x y → x ≠ y → ∃ c : C(unitInterval, M),
      C.IsCausalPath c ∧ c 0 = x ∧ c 1 = y := fun hxy hne ↦
    (C.causalPrec_iff_exists_isCausalPath).1 ((C.causalLE_iff.1 hxy).resolve_left hne)
  rcases eq_or_ne p z with rfl | hpz
  · obtain ⟨c, hc, h0, h1⟩ := hprec hz.2 hpq
    exact ⟨c, hc, h0, h1, 0, h0⟩
  rcases eq_or_ne z q with rfl | hzq
  · obtain ⟨c, hc, h0, h1⟩ := hprec hz.1 hpq
    exact ⟨c, hc, h0, h1, 1, h1⟩
  obtain ⟨γ, hγ, h0, h1, h2⟩ :=
    ((C.causalLE_iff.1 hz.1).resolve_left hpz).exists_isCausalCurveOn_Icc
      ((C.causalLE_iff.1 hz.2).resolve_left hzq)
  have e : (fun t : ℝ ↦ 2 * t + 0) ⁻¹' Icc 0 2 = Icc 0 1 := by
    rw [preimage_mul_add_Icc two_pos]
    norm_num
  have hγ' := hγ.comp_mul_add_of_pos two_pos 0
  rw [e] at hγ'
  obtain ⟨c, hc, hct⟩ := hcurve _ hγ'
  refine ⟨c, hc, by rw [hct]; simpa using h0, by rw [hct]; simpa using h2,
    ⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
  rw [hct]
  simpa using h1

section Limit

variable [IsManifold I 1 M] [FiniteDimensional ℝ E] [T2Space M] [ParacompactSpace M]

/-- If no inextendible pair is related by the closure of `J`, paths with distinct limiting
endpoints admit a subsequence converging, after increasing reparametrizations fixing the
endpoints, to a causal path. The starting points and their limit are compact, so one clopen
σ-compact union of components contains all the paths. -/
lemma exists_tendsto_isCausalPath_of_no_inextendible_pair (hc : C.IsClosedConeBundle)
    (h : ∀ α β : ℝ → M, C.IsCausalCurveOn α (Ici 0) → IsFutureInextendibleOn α (Ici 0) →
      C.IsCausalCurveOn β (Iic 0) → IsPastInextendibleOn β (Iic 0) →
      ∃ a ∈ Ici (0 : ℝ), ∃ b ∈ Iic (0 : ℝ), (α a, β b) ∉ closure {z : M × M | C.CausalLE z.1 z.2})
    {c : ℕ → C(unitInterval, M)} (hcc : ∀ n, C.IsCausalPath (c n))
    (hp : Tendsto (fun n ↦ c n 0) atTop (𝓝 p)) (hq : Tendsto (fun n ↦ c n 1) atTop (𝓝 q))
    (hpq : p ≠ q) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → C(unitInterval, unitInterval)) (Γ : C(unitInterval, M)),
      StrictMono φ ∧ (∀ n, StrictMono (σ n) ∧ σ n 0 = 0 ∧ σ n 1 = 1) ∧
      C.IsCausalPath Γ ∧ Γ 0 = p ∧ Γ 1 = q ∧
      Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨A, hA, hcl, hσ⟩ := hp.isCompact_insert_range.exists_isClopen_isSigmaCompact
  let U : TopologicalSpace.Opens M := ⟨A, hcl.isOpen⟩
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.1 hσ
  have hmem (n : ℕ) (t : unitInterval) : c n t ∈ A :=
    (isPreconnected_range (c n).continuous).subset_isClopen hcl
      ⟨_, mem_range_self 0, hA (mem_insert_of_mem _ (mem_range_self n))⟩ (mem_range_self t)
  let d (n : ℕ) : C(unitInterval, U) :=
    ⟨fun t ↦ ⟨c n t, hmem n t⟩, (c n).continuous.subtype_mk _⟩
  let x : U := ⟨p, hA (mem_insert _ _)⟩
  let y : U := ⟨q, hcl.isClosed.mem_of_tendsto hq (Eventually.of_forall fun n ↦ hmem n 1)⟩
  have hd (n : ℕ) : (C.restrict U).IsCausalPath (d n) :=
    IsCausalCurveOn.of_subtypeVal (hcc n)
  let j : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  rcases (C.restrict U).exists_tendsto_isCausalPath_or (hc.restrict U) hd
      (p := x) (q := y) (tendsto_subtype_rng.2 hp) (tendsto_subtype_rng.2 hq)
      (fun he ↦ hpq (congrArg j he)) with
    ⟨φ, σ, Γ, hφ, hσ', hΓ, hΓ0, hΓ1, hlim⟩ |
    ⟨φ, σp, σq, Γp, Γq, -, -, hp₁, hp₂, -, hq₁, hq₂, -, -, -, hJ⟩
  · exact ⟨φ, σ, j.comp Γ, hφ, hσ', IsCausalCurveOn.subtypeVal hΓ, congrArg j hΓ0,
      congrArg j hΓ1, (j.continuous_postcomp.tendsto Γ).comp hlim⟩
  · have hf : IsFutureInextendibleOn (j ∘ IciExtend Γp) (Ici 0) := by
      intro z _ hz
      have hz' : z ∈ A := hcl.isClosed.mem_of_tendsto hz
        (Eventually.of_forall fun t ↦ (IciExtend Γp t).2)
      exact hp₂ ⟨z, hz'⟩ trivial (tendsto_subtype_rng.2 hz)
    have hb : IsPastInextendibleOn (j ∘ IicExtend Γq) (Iic 0) := by
      intro z _ hz
      have hz' : z ∈ A := hcl.isClosed.mem_of_tendsto hz
        (Eventually.of_forall fun t ↦ (IicExtend Γq t).2)
      exact hq₂ ⟨z, hz'⟩ trivial (tendsto_subtype_rng.2 hz)
    obtain ⟨a, ha, b, hb', hab⟩ := h _ _ hp₁.subtypeVal hf hq₁.subtypeVal hb
    rw [IciExtend_of_mem _ ha, IicExtend_of_mem _ hb'] at hab
    have hm : MapsTo (Prod.map j j) {z : U × U | (C.restrict U).CausalLE z.1 z.2}
        {z : M × M | C.CausalLE z.1 z.2} := fun _ hz ↦ CausalLE.of_restrict hz
    exact (hab (hm.closure (j.continuous.prodMap j.continuous) (hJ _ _))).elim

/-- **Marked limits** (one application of the limit curve theorem, Minguzzi, Theorem 2.14). If no
inextendible pair is related by the closure of `J`, causal paths whose endpoints converge to
distinct points `p` and `q`, marked at any parameters, have a subsequence whose marked points
converge to a point of the diamond `J(p, q)`. -/
lemma exists_tendsto_of_no_inextendible_pair (hc : C.IsClosedConeBundle)
    (h : ∀ α β : ℝ → M, C.IsCausalCurveOn α (Ici 0) → IsFutureInextendibleOn α (Ici 0) →
      C.IsCausalCurveOn β (Iic 0) → IsPastInextendibleOn β (Iic 0) →
      ∃ a ∈ Ici (0 : ℝ), ∃ b ∈ Iic (0 : ℝ), (α a, β b) ∉ closure {z : M × M | C.CausalLE z.1 z.2})
    {c : ℕ → C(unitInterval, M)} (hcc : ∀ n, C.IsCausalPath (c n))
    (hp : Tendsto (fun n ↦ c n 0) atTop (𝓝 p)) (hq : Tendsto (fun n ↦ c n 1) atTop (𝓝 q))
    (hpq : p ≠ q) (τ : ℕ → unitInterval) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w ∈ C.diamond p q,
      Tendsto (fun n ↦ c (φ n) (τ (φ n))) atTop (𝓝 w) := by
  obtain ⟨φ, σ, Γ, hφ, hσ, hΓ, hΓ0, hΓ1, hlim⟩ :=
    exists_tendsto_isCausalPath_of_no_inextendible_pair hc h hcc hp hq hpq
  have hsurj : ∀ n, ∃ s, σ n s = τ (φ n) := by
    intro n
    obtain ⟨s, hs⟩ := intermediate_value_univ (0 : unitInterval) 1
      (continuous_subtype_val.comp (σ n).continuous)
      (by simp only [Function.comp_apply, (hσ n).2.1, (hσ n).2.2]; exact (τ (φ n)).2)
    exact ⟨s, Subtype.ext hs⟩
  choose ρ hρ using hsurj
  obtain ⟨s, ψ, hψ, hs⟩ := CompactSpace.tendsto_subseq ρ
  refine ⟨φ ∘ ψ, hφ.comp hψ, Γ s, ?_, ?_⟩
  · have hm := hΓ.causalLE_of_mem s.2
    simp only [IccExtend_val, IccExtend_left, IccExtend_right] at hm
    rw [mem_diamond, ← hΓ0, ← hΓ1]
    convert hm using 2
  · have ht := (ContinuousEval.continuous_eval.tendsto (Γ, s)).comp
      ((hlim.comp hψ.tendsto_atTop).prodMk_nhds hs)
    refine ht.congr fun n ↦ ?_
    simp [hρ]

/-- **Marked limits for sequences, off the diagonal.** If no inextendible pair is related by the
closure of `J`, a sequence `z n` between `x n → p` and `y n → q`, `x n ≤ z n ≤ y n`, `p ≠ q`, has
a subsequence converging to a point of the diamond `J(p, q)`. -/
lemma exists_tendsto_of_causalLE_of_no_inextendible_pair_of_ne (hc : C.IsClosedConeBundle)
    (h : ∀ α β : ℝ → M, C.IsCausalCurveOn α (Ici 0) → IsFutureInextendibleOn α (Ici 0) →
      C.IsCausalCurveOn β (Iic 0) → IsPastInextendibleOn β (Iic 0) →
      ∃ a ∈ Ici (0 : ℝ), ∃ b ∈ Iic (0 : ℝ), (α a, β b) ∉ closure {z : M × M | C.CausalLE z.1 z.2})
    {x y z : ℕ → M} (hxz : ∀ n, C.CausalLE (x n) (z n)) (hzy : ∀ n, C.CausalLE (z n) (y n))
    (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 q)) (hpq : p ≠ q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w ∈ C.diamond p q, Tendsto (z ∘ φ) atTop (𝓝 w) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hx.prodMk_nhds hy).eventually
    ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hpq))
  have hpath : ∀ n, ∃ c : C(unitInterval, M), C.IsCausalPath c ∧ c 0 = x (n + N) ∧
      c 1 = y (n + N) ∧ ∃ t, c t = z (n + N) := fun n ↦
    exists_isCausalPath_of_mem_diamond (C.mem_diamond.2 ⟨hxz _, hzy _⟩)
      (hN (n + N) (Nat.le_add_left N n))
  choose c hc' hc0 hc1 τ hτ using hpath
  obtain ⟨φ, hφ, w, hw, hlim⟩ := exists_tendsto_of_no_inextendible_pair hc h hc'
    (by simpa only [hc0] using (tendsto_add_atTop_iff_nat N).2 hx)
    (by simpa only [hc1] using (tendsto_add_atTop_iff_nat N).2 hy) hpq τ
  have hlim' : Tendsto (fun n ↦ z (φ n + N)) atTop (𝓝 w) := by simpa only [hτ] using hlim
  exact ⟨fun n ↦ φ n + N, fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N, w, hw, hlim'⟩

/-- **No inextendible pair closes `J`.** -/
lemma isClosed_causalLE_of_no_inextendible_pair (hc : C.IsClosedConeBundle)
    (h : ∀ α β : ℝ → M, C.IsCausalCurveOn α (Ici 0) → IsFutureInextendibleOn α (Ici 0) →
      C.IsCausalCurveOn β (Iic 0) → IsPastInextendibleOn β (Iic 0) →
      ∃ a ∈ Ici (0 : ℝ), ∃ b ∈ Iic (0 : ℝ), (α a, β b) ∉ closure {z : M × M | C.CausalLE z.1 z.2}) :
    IsClosed {z : M × M | C.CausalLE z.1 z.2} := by
  have := Manifold.metrizableSpace_of_paracompactSpace I M
  refine IsSeqClosed.isClosed fun u v hu hv ↦ ?_
  rcases eq_or_ne v.1 v.2 with hv' | hv'
  · rw [mem_ofPred_eq, ← hv']
  obtain ⟨-, -, w, hw, -⟩ := exists_tendsto_of_causalLE_of_no_inextendible_pair_of_ne hc h
    (z := fun n ↦ (u n).1) (fun n ↦ C.causalLE_refl _) hu ((continuous_fst.tendsto v).comp hv)
    ((continuous_snd.tendsto v).comp hv) hv'
  exact (C.mem_diamond.1 hw).1.trans (C.mem_diamond.1 hw).2

/-- **No inextendible pair gives causal simplicity**: causality and closed `J`. -/
lemma isCausallySimple_of_no_inextendible_pair (hc : C.IsClosedConeBundle)
    (h : ∀ α β : ℝ → M, C.IsCausalCurveOn α (Ici 0) → IsFutureInextendibleOn α (Ici 0) →
      C.IsCausalCurveOn β (Iic 0) → IsPastInextendibleOn β (Iic 0) →
      ∃ a ∈ Ici (0 : ℝ), ∃ b ∈ Iic (0 : ℝ), (α a, β b) ∉ closure {z : M × M | C.CausalLE z.1 z.2}) :
    C.IsCausallySimple :=
  C.isCausallySimple_iff.2 ⟨isCausal_of_no_inextendible_pair h,
    isClosed_causalLE_of_no_inextendible_pair hc h⟩

/-- **Marked limits for sequences.** If no inextendible pair is related by the closure of `J`, a
sequence `z n` between `x n → p` and `y n → q`, `x n ≤ z n ≤ y n`, has a subsequence converging
to a point of the diamond `J(p, q)`: by marked limits off the diagonal, and to `p` by strong
causality when `p = q`. -/
lemma exists_tendsto_of_causalLE_of_no_inextendible_pair (hc : C.IsClosedConeBundle)
    (h : ∀ α β : ℝ → M, C.IsCausalCurveOn α (Ici 0) → IsFutureInextendibleOn α (Ici 0) →
      C.IsCausalCurveOn β (Iic 0) → IsPastInextendibleOn β (Iic 0) →
      ∃ a ∈ Ici (0 : ℝ), ∃ b ∈ Iic (0 : ℝ), (α a, β b) ∉ closure {z : M × M | C.CausalLE z.1 z.2})
    {x y z : ℕ → M} (hxz : ∀ n, C.CausalLE (x n) (z n)) (hzy : ∀ n, C.CausalLE (z n) (y n))
    (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 q)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w ∈ C.diamond p q, Tendsto (z ∘ φ) atTop (𝓝 w) := by
  rcases eq_or_ne p q with rfl | hpq
  · have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    have hsc := isStronglyCausalAt_iff_causalLE.1
      ((isCausallySimple_of_no_inextendible_pair hc h).isStronglyCausalOn p (mem_univ p))
    refine ⟨id, strictMono_id, p, C.mem_diamond.2 ⟨C.causalLE_refl p, C.causalLE_refl p⟩,
      (𝓝 p).basis_sets.tendsto_right_iff.2 fun U hU ↦ ?_⟩
    obtain ⟨V, hV, -, hVU⟩ := hsc U hU
    filter_upwards [hx hV, hy hV] with n hxn hyn
    exact hVU _ hxn _ _ hyn (hxz n) (hzy n)
  · exact exists_tendsto_of_causalLE_of_no_inextendible_pair_of_ne hc h hxz hzy hx hy hpq

/-- **No inextendible pair gives global hyperbolicity** (Minguzzi, Theorem 2.14 applied to the
emeralds). If no future inextendible causal ray and past inextendible causal ray have every point
of the first related to every point of the second by the closure of `J`, a closed cone structure
on a paracompact Hausdorff manifold modelled on a finite-dimensional space is globally hyperbolic.
A sequence of an emerald `J⁺(K₁) ∩ J⁻(K₂)` lies between sequences of `K₁` and `K₂`, and marked
limits give a limit in the emerald. -/
lemma isGloballyHyperbolic_of_no_inextendible_pair (hc : C.IsClosedConeBundle)
    (h : ∀ α β : ℝ → M, C.IsCausalCurveOn α (Ici 0) → IsFutureInextendibleOn α (Ici 0) →
      C.IsCausalCurveOn β (Iic 0) → IsPastInextendibleOn β (Iic 0) →
      ∃ a ∈ Ici (0 : ℝ), ∃ b ∈ Iic (0 : ℝ), (α a, β b) ∉ closure {z : M × M | C.CausalLE z.1 z.2}) :
    C.IsGloballyHyperbolic := by
  have := Manifold.metrizableSpace_of_paracompactSpace I M
  refine ⟨isCausal_of_no_inextendible_pair h, fun K₁ K₂ hK₁ hK₂ ↦
    IsSeqCompact.isCompact fun z hz ↦ ?_⟩
  choose x hx hxz using fun n ↦ C.mem_causalFuture.1 (hz n).1
  choose y hy hzy using fun n ↦ C.mem_causalPast.1 (hz n).2
  obtain ⟨p, hp, φ₁, hφ₁, hxφ⟩ := hK₁.tendsto_subseq hx
  obtain ⟨q, hq, φ₂, hφ₂, hyφ⟩ := hK₂.tendsto_subseq fun n ↦ hy (φ₁ n)
  obtain ⟨φ₃, hφ₃, w, hw, hzw⟩ := exists_tendsto_of_causalLE_of_no_inextendible_pair hc h
    (fun n ↦ hxz (φ₁ (φ₂ n))) (fun n ↦ hzy (φ₁ (φ₂ n))) (hxφ.comp hφ₂.tendsto_atTop) hyφ
  exact ⟨w, ⟨⟨p, hp, (C.mem_diamond.1 hw).1⟩, ⟨q, hq, (C.mem_diamond.1 hw).2⟩⟩,
    φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp (hφ₂.comp hφ₃), hzw⟩

end Limit

/-- For a Baire model and σ-compact connected components, global hyperbolicity of a
closed cone structure is equivalent to the exclusion of inextendible pairs. A single
nonempty component forces the model to be finite-dimensional. -/
lemma isGloballyHyperbolic_iff_forall_exists_notMem_closure [IsManifold I 1 M]
    [T2Space M] [BaireSpace E] (hc : C.IsClosedConeBundle)
    (hσ : ∀ x : M, IsSigmaCompact (connectedComponent x)) :
    C.IsGloballyHyperbolic ↔
      ∀ α β : ℝ → M, C.IsCausalCurveOn α (Ici 0) → IsFutureInextendibleOn α (Ici 0) →
        C.IsCausalCurveOn β (Iic 0) → IsPastInextendibleOn β (Iic 0) →
        ∃ a ∈ Ici (0 : ℝ), ∃ b ∈ Iic (0 : ℝ),
          (α a, β b) ∉ closure {z : M × M | C.CausalLE z.1 z.2} := by
  refine ⟨IsGloballyHyperbolic.forall_exists_notMem_closure, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · exact ⟨fun p ↦ isEmptyElim p, fun _ _ _ _ ↦ (Set.toFinite _).isCompact⟩
  have := I.locallyPathConnectedSpace
  have := ChartedSpace.locallyConnectedSpace H M
  let U : TopologicalSpace.Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : Nonempty U := ⟨⟨x, mem_connectedComponent⟩⟩
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.1 (hσ x)
  have := FiniteDimensional.of_sigmaCompactSpace_manifold I U
  have := (Manifold.paracompactSpace_iff_isSigmaCompact_connectedComponent I M).2 hσ
  exact isGloballyHyperbolic_of_no_inextendible_pair hc h

/-!
## E. Cauchy hypersurfaces separate inextendible rays
-/

section Crossing

variable [IsManifold I 1 M] [TopologicalSpace.MetrizableSpace M]

/-- **A Cauchy hypersurface separates inextendible rays.** Under causal plainness, on a
metrizable manifold whose points have nonempty chronological pasts and futures, some point of a
future inextendible causal curve and some point of a past inextendible causal curve are not
related by the closure of `J`: by crossing they lie in `I⁺(S)` and `I⁻(S)`, open, and a relation
between these would join two points of `S` chronologically by push-up. -/
lemma IsCauchyHypersurface.exists_notMem_closure_causalLE (hS : C.IsCauchyHypersurface S)
    (hT : ∀ x : M, (C.chronoPast {x}).Nonempty ∧ (C.chronoFuture {x}).Nonempty)
    (hP : C.IsCausallyPlain) {α β : ℝ → M} {s s' : Set ℝ} (hα : C.IsCausalCurveOn α s)
    (hαi : IsFutureInextendibleOn α s) (hβ : C.IsCausalCurveOn β s')
    (hβi : IsPastInextendibleOn β s') :
    ∃ a ∈ s, ∃ b ∈ s', (α a, β b) ∉ closure {z : M × M | C.CausalLE z.1 z.2} := by
  obtain ⟨a₀, ha₀⟩ := IsFutureInextendibleIn.nonempty hαi ⟨α 0, trivial⟩
  obtain ⟨b₀, hb₀⟩ := IsPastInextendibleIn.nonempty hβi ⟨β 0, trivial⟩
  have : Nonempty s := ⟨⟨a₀, ha₀⟩⟩
  have : Nonempty s' := ⟨⟨b₀, hb₀⟩⟩
  obtain ⟨a, ha⟩ := (hS.eventually_mem_chronoFuture (fun x ↦ (hT x).1) hP hα hαi).exists
  obtain ⟨b, hb⟩ := (hS.eventually_mem_chronoPast (fun x ↦ (hT x).2) hP hβ hβi).exists
  refine ⟨a, a.2, b, b.2, fun hab ↦ ?_⟩
  obtain ⟨w, ⟨hw₁, hw₂⟩, hw⟩ := mem_closure_iff_nhds.1 hab _
    (prod_mem_nhds ((C.isOpen_chronoFuture S).mem_nhds ha) ((C.isOpen_chronoPast S).mem_nhds hb))
  obtain ⟨s₁, hs₁, h₁⟩ := C.mem_chronoFuture.1 hw₁
  obtain ⟨s₂, hs₂, h₂⟩ := C.mem_chronoPast.1 hw₂
  exact hS.isAchronal (C.exists_isTimelikeCurveOn_univ hT) s₁ hs₁ s₂ hs₂
    ((h₁.trans_causalLE hP hw).trans h₂)

/-- **A set met at exactly one parameter by every inextendible causal curve separates inextendible
rays**, without plainness, on a metrizable manifold whose points have nonempty chronological pasts
and futures: by strict crossing the rays reach `I⁺(S)` and `I⁻(S)`, and a relation between these
would join two points of the acausal set `S` by a causal curve. -/
lemma exists_notMem_closure_causalLE_of_forall_existsUnique
    (hT : ∀ x : M, (C.chronoPast {x}).Nonempty ∧ (C.chronoFuture {x}).Nonempty)
    (hS : ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S)
    {α β : ℝ → M} {s s' : Set ℝ} (hα : C.IsCausalCurveOn α s)
    (hαi : IsFutureInextendibleOn α s) (hβ : C.IsCausalCurveOn β s')
    (hβi : IsPastInextendibleOn β s') :
    ∃ a ∈ s, ∃ b ∈ s', (α a, β b) ∉ closure {z : M × M | C.CausalLE z.1 z.2} := by
  have hρ : ∀ x : M, ∃ ρ : ℝ → M, ρ 0 = x ∧ C.IsTimelikeCurveOn ρ (Iic 0) ∧
      IsPastInextendibleOn ρ (Iic 0) := C.exists_isTimelikeCurveOn_Iic fun y ↦ (hT y).1
  have hσ : ∀ x : M, ∃ σ : ℝ → M, σ 0 = x ∧ C.IsTimelikeCurveOn σ (Ici 0) ∧
      IsFutureInextendibleOn σ (Ici 0) := C.exists_isTimelikeCurveOn_Ici fun y ↦ (hT y).2
  have hA : C.IsAcausal S := isAcausal_of_forall_existsUnique
    (fun x _ ↦ (hρ x).imp fun _ h ↦ ⟨h.1, h.2.1.isCausalCurveOn, h.2.2⟩)
    (fun x _ ↦ (hσ x).imp fun _ h ↦ ⟨h.1, h.2.1.isCausalCurveOn, h.2.2⟩) hS
  obtain ⟨a₀, ha₀⟩ := IsFutureInextendibleIn.nonempty hαi ⟨α 0, trivial⟩
  obtain ⟨b₀, hb₀⟩ := IsPastInextendibleIn.nonempty hβi ⟨β 0, trivial⟩
  have : Nonempty s := ⟨⟨a₀, ha₀⟩⟩
  have : Nonempty s' := ⟨⟨b₀, hb₀⟩⟩
  obtain ⟨a, ha⟩ := (eventually_mem_chronoFuture_of_forall_existsUnique hS
    (fun t _ ↦ hρ (α t)) hα hαi).exists
  obtain ⟨b, hb⟩ := (eventually_mem_chronoPast_of_forall_existsUnique hS
    (fun t _ ↦ hσ (β t)) hβ hβi).exists
  refine ⟨a, a.2, b, b.2, fun hab ↦ ?_⟩
  obtain ⟨w, ⟨hw₁, hw₂⟩, hw⟩ := mem_closure_iff_nhds.1 hab _
    (prod_mem_nhds ((C.isOpen_chronoFuture S).mem_nhds ha) ((C.isOpen_chronoPast S).mem_nhds hb))
  obtain ⟨s₁, hs₁, h₁⟩ := C.mem_chronoFuture.1 hw₁
  obtain ⟨s₂, hs₂, h₂⟩ := C.mem_chronoPast.1 hw₂
  exact hA s₁ hs₁ s₂ hs₂ ((h₁.causalPrec.trans_causalLE hw).trans h₂.causalPrec)

end Crossing

/-!
## F. Global hyperbolicity from a Cauchy hypersurface
-/

section Cauchy

variable [IsManifold I 1 M] [FiniteDimensional ℝ E] [T2Space M] [ParacompactSpace M]

/-- **A Cauchy hypersurface gives global hyperbolicity** (O'Neill, Corollary 14.39), for a closed
causally plain cone structure on a paracompact Hausdorff
manifold modelled on a finite-dimensional space, whose points have nonempty chronological pasts and
futures. -/
lemma IsCauchyHypersurface.isGloballyHyperbolic_of_nonempty (hS : C.IsCauchyHypersurface S)
    (hc : C.IsClosedConeBundle)
    (hT : ∀ x : M, (C.chronoPast {x}).Nonempty ∧ (C.chronoFuture {x}).Nonempty)
    (hP : C.IsCausallyPlain) : C.IsGloballyHyperbolic :=
  have := Manifold.metrizableSpace_of_paracompactSpace I M
  isGloballyHyperbolic_of_no_inextendible_pair hc fun _ _ hα hαi hβ hβi ↦
    hS.exists_notMem_closure_causalLE hT hP hα hαi hβ hβi

/-- **A Cauchy hypersurface gives global hyperbolicity** for a proper causally plain cone
structure on a paracompact Hausdorff manifold without boundary modelled on a finite-dimensional
space (O'Neill's setting, Corollary 14.39). -/
lemma IsCauchyHypersurface.isGloballyHyperbolic [BoundarylessManifold I M]
    (hS : C.IsCauchyHypersurface S) (hc : C.IsProper) (hP : C.IsCausallyPlain) :
    C.IsGloballyHyperbolic :=
  hS.isGloballyHyperbolic_of_nonempty hc.isClosedConeBundle (fun x ↦
    ⟨closure_nonempty_iff.1 ⟨x, hc.mem_closure_chronoPast x⟩,
      closure_nonempty_iff.1 ⟨x, hc.mem_closure_chronoFuture x⟩⟩) hP

/-- **The strict causal criterion gives global hyperbolicity** (Minguzzi, Theorem 2.43, for an
acausal topological hypersurface `S` with `D(S) = M`), without plainness: a closed cone structure
on a paracompact Hausdorff manifold modelled on a finite-dimensional space, whose points have
nonempty chronological pasts and futures, with a set met at exactly one parameter by every
inextendible causal curve. -/
lemma isGloballyHyperbolic_of_forall_existsUnique (hc : C.IsClosedConeBundle)
    (hT : ∀ x : M, (C.chronoPast {x}).Nonempty ∧ (C.chronoFuture {x}).Nonempty)
    (hS : ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S) :
    C.IsGloballyHyperbolic :=
  have := Manifold.metrizableSpace_of_paracompactSpace I M
  isGloballyHyperbolic_of_no_inextendible_pair hc fun _ _ hα hαi hβ hβi ↦
    exists_notMem_closure_causalLE_of_forall_existsUnique hT hS hα hαi hβ hβi

/-- **An acausal set met by every inextendible causal curve gives global hyperbolicity**: the
strict causal criterion in its textbook form. -/
lemma IsAcausal.isGloballyHyperbolic (hA : C.IsAcausal S) (hc : C.IsClosedConeBundle)
    (hT : ∀ x : M, (C.chronoPast {x}).Nonempty ∧ (C.chronoFuture {x}).Nonempty)
    (hm : ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → ∃ t ∈ s, γ t ∈ S) :
    C.IsGloballyHyperbolic :=
  isGloballyHyperbolic_of_forall_existsUnique hc hT fun γ s hγ hp hf ↦
    hA.existsUnique hγ (hm γ s hγ hp hf)

end Cauchy

end Manifold.ConeStructure
