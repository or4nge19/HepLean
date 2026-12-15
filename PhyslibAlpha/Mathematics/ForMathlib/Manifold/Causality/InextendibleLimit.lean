/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Causality.LimitCurve

/-!
# Limit curves of inextendible and of long causal curves

Minguzzi's limit curve lemma (Lemma 2.1) for closed cone structures: on a `σ`-compact manifold,
future inextendible causal rays from points converging to `p` have a subsequence converging
locally uniformly, after increasing homeomorphic reparametrizations of `[0, ∞)`, to a future
inextendible causal ray from `p`; dually for past inextendible rays ending at points converging to
`p`. Causal paths whose lengths tend to infinity have limit rays as well, which gives Minguzzi's
limit curve theorem (Theorem 2.14) without strong causality: causal paths from `p_n → p` to
`q_n → q ≠ p` have either a limit causal path from `p` to `q`, or a future inextendible limit ray
from `p` and a past inextendible one ending at `q`, causally related in the limit. As in Minguzzi,
the curves may be causal for closed cone structures `Cn n` decreasing to `C`, and the limits are
causal for `C`; one cone structure is the constant sequence.

## i. Overview

Minguzzi assumes a complete Riemannian metric `h` and `h`-arc-length parametrizations in the
statement. Here the convergence is in `C(Ici 0, M)` and `C(Iic 0, M)` with the compact-open
topology, and a proper bump-covering embedding in `ℓ^∞` replaces `h` in the proofs.

## ii. Key results

* `ConeStructure.exists_tendsto_isFutureInextendible_of_lipschitz`: limits of unit-speed causal
  rays, measured by a proper locally bi-Lipschitz embedding.
* `ConeStructure.exists_tendsto_isFutureInextendible_of_antitone`,
  `ConeStructure.exists_tendsto_isFutureInextendible`: the limit curve lemma, future half.
* `ConeStructure.exists_tendsto_isPastInextendible_of_antitone`,
  `ConeStructure.exists_tendsto_isPastInextendible`: the limit curve lemma, past half.
* `ConeStructure.exists_tendsto_isFutureInextendible_of_tendsto_eVariationOn`: causal paths of
  lengths tending to infinity have a limit ray.
* `ConeStructure.exists_tendsto_isCausalPath_or_of_antitone`,
  `ConeStructure.exists_tendsto_isCausalPath_or`: the limit curve theorem (Minguzzi, Theorem
  2.14): a limit path, or two limit rays related by the closure of `J`.
* `isCausalCurveOn_IicExtend_neg_iff`, `isPastInextendibleOn_IicExtend_neg_iff`: a ray on
  `[0, ∞)` read backwards on `(-∞, 0]` is causal for the reversed cones and past inextendible.

## iii. Table of contents

- A. Rays read backwards

## iv. References

* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) 1930001, arXiv:1709.06494: Lemma 2.1 (p. 28) and Theorem 2.14 (pp. 28–29).
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology Manifold NNReal ENNReal

/-!
## A. Rays read backwards
-/

/-- On `(-∞, 0]` read backwards, the extension of a map on `[0, ∞)` is its extension at `-t`. -/
lemma IicExtend_neg {β : Type*} (Γ : Ici (0 : ℝ) → β) (t : ℝ) :
    IicExtend (fun u : Iic (0 : ℝ) ↦ Γ ⟨-u, neg_nonneg.2 u.2⟩) t = IciExtend Γ (-1 * t + 0) := by
  simp only [IicExtend, IciExtend, Function.comp_apply]
  congr 1
  refine Subtype.ext ?_
  simp only [projIic, projIci]
  rw [min_def, max_def]
  split_ifs <;> linarith

/-- The projection onto `[a, b]` does not increase distances. -/
lemma coe_projIcc_sub_le {a b : ℝ} (h : a ≤ b) {x y : ℝ} (hxy : x ≤ y) :
    (projIcc a b h y : ℝ) - projIcc a b h x ≤ y - x := by
  simp only [projIcc]
  rw [max_def, max_def, min_def, min_def]
  split_ifs <;> linarith

variable {M : Type*} [TopologicalSpace M]

/-- A ray read backwards is past inextendible iff the ray is future inextendible. -/
lemma isPastInextendibleOn_IicExtend_neg_iff {Γ : Ici (0 : ℝ) → M} :
    IsPastInextendibleOn (IicExtend fun u : Iic (0 : ℝ) ↦ Γ ⟨-u, neg_nonneg.2 u.2⟩) (Iic 0) ↔
      IsFutureInextendibleOn (IciExtend Γ) (Ici 0) := by
  set ν : Iic (0 : ℝ) → Ici (0 : ℝ) := fun u ↦ ⟨-u, neg_nonneg.2 u.2⟩
  set ν' : Ici (0 : ℝ) → Iic (0 : ℝ) := fun u ↦ ⟨-u, neg_nonpos.2 u.2⟩
  have hν : Tendsto ν atBot atTop := tendsto_atTop.2 fun b ↦ eventually_atBot.2
    ⟨⟨-b, neg_nonpos.2 b.2⟩, fun a ha ↦ Subtype.coe_le_coe.1 (by
      have h : (a : ℝ) ≤ -b := ha
      simp only [ν]
      linarith)⟩
  have hν' : Tendsto ν' atTop atBot := tendsto_atBot.2 fun b ↦ eventually_atTop.2
    ⟨⟨-b, neg_nonneg.2 b.2⟩, fun a ha ↦ Subtype.coe_le_coe.1 (by
      have h : -(b : ℝ) ≤ a := ha
      simp only [ν']
      linarith)⟩
  have hfun : (fun u : Iic (0 : ℝ) ↦ IicExtend (fun u : Iic (0 : ℝ) ↦ Γ (ν u)) u) =
      (fun u : Ici (0 : ℝ) ↦ IciExtend Γ u) ∘ ν := funext fun u ↦ by
    simp only [Function.comp_apply, IicExtend_of_mem _ u.2, IciExtend_of_mem _ (ν u).2]
  have hνν' : ν ∘ ν' = id := funext fun u ↦ Subtype.ext (neg_neg _)
  refine ⟨fun h q hq hq' ↦ h q hq ?_, fun h q hq hq' ↦ h q hq ?_⟩
  · rw [hfun]
    exact hq'.comp hν
  · rw [hfun] at hq'
    have := hq'.comp hν'
    rwa [Function.comp_assoc, hνν', Function.comp_id] at this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- A ray on `[0, ∞)` read backwards on `(-∞, 0]` is causal iff the ray is causal for the reversed
cones. -/
lemma Manifold.ConeStructure.isCausalCurveOn_IicExtend_neg_iff {C : ConeStructure I M}
    {Γ : Ici (0 : ℝ) → M} :
    C.IsCausalCurveOn (IicExtend fun u : Iic (0 : ℝ) ↦ Γ ⟨-u, neg_nonneg.2 u.2⟩) (Iic 0) ↔
      C.reverse.IsCausalCurveOn (IciExtend Γ) (Ici 0) := by
  have hpre₁ : (fun t : ℝ ↦ -1 * t + 0) ⁻¹' Ici 0 = Iic 0 := by
    ext t
    simp only [mem_preimage, mem_Ici, mem_Iic]
    constructor <;> intro h <;> linarith
  have hpre₂ : (fun t : ℝ ↦ -1 * t + 0) ⁻¹' Iic 0 = Ici 0 := by
    ext t
    simp only [mem_preimage, mem_Ici, mem_Iic]
    constructor <;> intro h <;> linarith
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.comp_mul_add_of_neg (a := -1) (by norm_num) 0
    rw [hpre₂] at h'
    refine h'.congr fun t _ ↦ ?_
    simp only [IicExtend_neg]
    congr 1
    ring
  · have h' := h.comp_mul_add_of_neg (a := -1) (by norm_num) 0
    rw [hpre₁, reverse_reverse] at h'
    exact h'.congr fun t _ ↦ (IicExtend_neg Γ t).symm

namespace Manifold.ConeStructure

variable {C : ConeStructure I M}

/-- Reversal commutes with the intersection of a family of cone structures. -/
lemma reverse_cone_iInf {Cn : ℕ → ConeStructure I M} (hC : ∀ x, C.cone x = ⨅ n, (Cn n).cone x)
    (x : M) : C.reverse.cone x = ⨅ n, (Cn n).reverse.cone x := by
  ext v
  simp only [mem_reverse_cone, ConvexCone.mem_iInf, hC]

/-- Reversal keeps a sequence of cone structures decreasing. -/
lemma antitone_reverse_cone {Cn : ℕ → ConeStructure I M}
    (hanti : ∀ x, Antitone fun n ↦ (Cn n).cone x) (x : M) :
    Antitone fun n ↦ (Cn n).reverse.cone x :=
  fun _ _ h _ hv ↦ hanti x h hv

variable [IsManifold I 1 M] [FiniteDimensional ℝ E]

/-- **Limits of unit-speed causal rays.** Let `Cn` be closed cone structures decreasing to `C`, and
`Ψ` an injective map into a normed space, locally bi-Lipschitz in charts, with compact preimages of
closed balls. Let `g n = γ n ∘ σ n` be causal curves of the `Cn n` reparametrized on `[0, ∞)`,
`1`-Lipschitz when read through `Ψ`, of speed eventually at least one on each compact interval,
starting at points converging to `p`. A subsequence converges locally uniformly to a future
inextendible causal ray of `C` from `p`. -/
lemma exists_tendsto_isFutureInextendible_of_lipschitz [T2Space M]
    {Cn : ℕ → ConeStructure I M} (hCn : ∀ n, (Cn n).IsClosedConeBundle)
    (hanti : ∀ x, Antitone fun n ↦ (Cn n).cone x) (hC : ∀ x, C.cone x = ⨅ n, (Cn n).cone x)
    {F : Type*} [NormedAddCommGroup F] {Ψ : M → F}
    (hΨ : ∀ x, ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (Ψ y) (Ψ z) ≤ A * dist (extChartAt I x y) (extChartAt I x z))
    (hΨK : ∀ x, ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (extChartAt I x y) (extChartAt I x z) ≤ A * dist (Ψ y) (Ψ z))
    (hΨinj : Function.Injective Ψ) (hΨball : ∀ y R, IsCompact (Ψ ⁻¹' Metric.closedBall y R))
    {s' : Set ℝ} {γ : ℕ → ℝ → M} (hγ : ∀ n, (Cn n).IsCausalCurveOn (γ n) s')
    {σ : ℕ → ℝ → ℝ} (hσ : ∀ n, MonotoneOn (σ n) (Ici 0))
    (hσc : ∀ n, ContinuousOn (σ n) (Ici 0)) (hσs : ∀ n, MapsTo (σ n) (Ici 0) s')
    {g : ℕ → C(Ici (0 : ℝ), M)} (hg : ∀ n x, g n x = γ n (σ n x))
    (hlip : ∀ n (a b : Ici (0 : ℝ)), dist (Ψ (g n a)) (Ψ (g n b)) ≤ dist a b)
    (hspeed : ∀ a ∈ Ici (0 : ℝ), ∀ b ∈ Ici (0 : ℝ), a ≤ b → ∀ᶠ n in atTop,
      ENNReal.ofReal (b - a) ≤ eVariationOn (Ψ ∘ γ n) (Icc (σ n a) (σ n b)))
    {p : M} (hp : Tendsto (fun n ↦ g n ⟨0, mem_Ici.2 le_rfl⟩) atTop (𝓝 p)) :
    ∃ (φ : ℕ → ℕ) (Γ : C(Ici (0 : ℝ), M)), StrictMono φ ∧
      C.IsCausalCurveOn (IciExtend Γ) (Ici 0) ∧ IsFutureInextendibleOn (IciExtend Γ) (Ici 0) ∧
      Γ ⟨0, mem_Ici.2 le_rfl⟩ = p ∧ Tendsto (g ∘ φ) atTop (𝓝 Γ) := by
  classical
  have : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have hΨc : Continuous Ψ := continuous_of_forall_exists_dist_le hΨ
  have hΨemb : Topology.IsClosedEmbedding Ψ := by
    refine .of_continuous_injective_isClosedMap hΨc hΨinj ?_
    refine (isProperMap_iff_isCompact_preimage.2 ⟨hΨc, fun K hK ↦ ?_⟩).isClosedMap
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact (hΨball 0 R).of_isClosed_subset (hK.isClosed.preimage hΨc) (preimage_mono hR)
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl
  -- the curves read through `Ψ`
  set G : ℕ → C(Ici (0 : ℝ), F) := fun n ↦ (⟨Ψ, hΨc⟩ : C(M, F)).comp (g n)
  have hlipG : ∀ n, LipschitzWith 1 (G n) := fun n ↦ LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul]
    exact hlip n a b
  set Q : Ici (0 : ℝ) → Set F := fun x ↦ Ψ '' (Ψ ⁻¹' Metric.closedBall (Ψ p) ((x : ℝ) + 1))
  have hQ : ∀ x, IsCompact (Q x) := fun x ↦ (hΨball _ _).image hΨc
  have hGQ : ∀ᶠ n in atTop, G n ∈ {f : C(Ici (0 : ℝ), F) |
      LipschitzWith 1 f ∧ ∀ x, f x ∈ Q x} := by
    filter_upwards [((hΨc.tendsto p).comp hp).eventually (Metric.ball_mem_nhds (Ψ p) one_pos)]
      with n hn
    refine ⟨hlipG n, fun x ↦ ⟨g n x, ?_, rfl⟩⟩
    have h1 : dist (Ψ (g n x)) (Ψ (g n ⟨0, h0⟩)) ≤ (x : ℝ) := by
      have h := hlip n x ⟨0, h0⟩
      rwa [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (mem_Ici.1 x.2)] at h
    have h3 : dist (Ψ (g n ⟨0, h0⟩)) (Ψ p) < 1 := hn
    rw [mem_preimage, Metric.mem_closedBall]
    linarith [dist_triangle (Ψ (g n x)) (Ψ (g n ⟨0, h0⟩)) (Ψ p)]
  obtain ⟨Glim, hGlimS, φ, hφ, hlim⟩ :=
    (ContinuousMap.isCompact_setOf_lipschitzWith 1 hQ).tendsto_subseq' hGQ.frequently
  -- the limit curve
  have : Nonempty M := ⟨p⟩
  set Γ₀ : Ici (0 : ℝ) → M := fun x ↦ Function.invFun Ψ (Glim x)
  have hΓ₀ : ∀ x, Ψ (Γ₀ x) = Glim x := fun x ↦ Function.invFun_eq (by
    obtain ⟨y, -, hxy⟩ := hGlimS.2 x
    exact ⟨y, hxy⟩)
  have hcomp : Ψ ∘ Γ₀ = ⇑Glim := funext hΓ₀
  have hΓ₀c : Continuous Γ₀ := hΨemb.isInducing.continuous_iff.2 (hcomp ▸ Glim.continuous)
  set Γ : C(Ici (0 : ℝ), M) := ⟨Γ₀, hΓ₀c⟩
  have hΨΓ : ∀ x, Ψ (Γ x) = Glim x := hΓ₀
  have hconv : Tendsto (g ∘ φ) atTop (𝓝 Γ) := by
    rw [(ContinuousMap.isInducing_postcomp ⟨Ψ, hΨc⟩ hΨemb.isInducing).tendsto_nhds_iff]
    have hfun : (ContinuousMap.comp ⟨Ψ, hΨc⟩ ∘ (g ∘ φ)) = G ∘ φ :=
      funext fun n ↦ ContinuousMap.ext fun x ↦ rfl
    have hΓG : (⟨Ψ, hΨc⟩ : C(M, F)).comp Γ = Glim := ContinuousMap.ext hΓ₀
    rw [hfun, hΓG]
    exact hlim
  have heval : ∀ x : Ici (0 : ℝ), Tendsto (fun n ↦ g (φ n) x) atTop (𝓝 (Γ x)) :=
    fun x ↦ ((continuous_eval_const x).tendsto Γ).comp hconv
  have hΓp : Γ ⟨0, h0⟩ = p := tendsto_nhds_unique (heval ⟨0, h0⟩) (hp.comp hφ.tendsto_atTop)
  have hval : ∀ n r (hr : r ∈ Ici (0 : ℝ)), γ (φ n) (σ (φ n) r) = g (φ n) ⟨r, hr⟩ :=
    fun n r hr ↦ (hg (φ n) ⟨r, hr⟩).symm
  have hloc : ∀ a b, Icc a b ⊆ Ici (0 : ℝ) → ∀ W, IsOpen W → MapsTo (IciExtend Γ) (Icc a b) W →
      ∀ᶠ n in atTop, MapsTo (fun t ↦ γ (φ n) (σ (φ n) t)) (Icc a b) W := by
    intro a b hsub W hW hmaps
    have hQ' : IsCompact {x : Ici (0 : ℝ) | (x : ℝ) ∈ Icc a b} :=
      isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
    have hopen := ContinuousMap.isOpen_setOfPred_mapsTo hQ' hW
    have hΓmem : MapsTo Γ {x : Ici (0 : ℝ) | (x : ℝ) ∈ Icc a b} W := fun x hx ↦ by
      have h := hmaps hx
      rwa [IciExtend_of_mem _ x.2] at h
    filter_upwards [hconv (hopen.mem_nhds hΓmem)] with n hn r hr
    simp only [hval n r (hsub hr)]
    exact hn (x := ⟨r, hsub hr⟩) hr
  have hγφ : ∀ n, (Cn n).IsCausalCurveOn (γ (φ n)) s' := fun n ↦
    (hγ (φ n)).mono_cone fun x ↦ hanti x (hφ.id_le n)
  refine ⟨φ, Γ, hφ, ?_, ?_, hΓp, hconv⟩
  · -- the limit is causal
    refine isCausalCurveOn_of_tendsto_iInf hCn hanti hC (γ := fun n ↦ γ (φ n))
      (σ := fun n ↦ σ (φ n)) (Γ := IciExtend Γ) (K := univ) hΨ (fun x _ ↦ hΨK x)
      ordConnected_Ici hγφ (fun n ↦ hσ (φ n)) (fun n ↦ hσc (φ n)) (fun n ↦ hσs (φ n))
      (continuous_IciExtend_iff.2 Γ.continuous).continuousOn (mapsTo_univ _ _) (L := 1)
      ?_ one_pos ?_ ?_ hloc
    · intro a ha b hb
      have h := (hGlimS.1).dist_le_mul ⟨a, ha⟩ ⟨b, hb⟩
      rw [← hΨΓ, ← hΨΓ] at h
      simpa only [IciExtend_of_mem _ ha, IciExtend_of_mem _ hb, Subtype.dist_eq] using h
    · intro a ha b hb hab
      simpa only [one_mul] using hφ.tendsto_atTop.eventually (hspeed a ha b hb hab)
    · intro r hr
      simp only [hval _ _ hr, IciExtend_of_mem _ hr]
      exact heval ⟨r, hr⟩
  · -- the limit is future inextendible
    intro x _ htend
    obtain ⟨ω, hω⟩ := ((Cn 0).cone x).exists_pos (E := E) ((Cn 0).blunt x)
      ((hCn 0).isClosed_insert_zero_cone x)
    obtain ⟨c₀, hc₀, hev⟩ := (hCn 0).exists_eventually_mul_norm_le hω
    obtain ⟨N, hN, A, hA⟩ := hΨ x
    have hN' : ∀ᶠ y in 𝓝 x, y ∈ N := hN
    have hsrc : ∀ᶠ y in 𝓝 x, y ∈ (chartAt H x).source := chart_source_mem_nhds H x
    have hωc : ∀ᶠ y in 𝓝 x, dist (ω (extChartAt I x y)) (ω (extChartAt I x x)) < 1 :=
      Metric.tendsto_nhds.1 (ω.continuous.continuousAt.comp (continuousAt_extChartAt x)) 1 one_pos
    obtain ⟨W, hWP, hWo, hxW⟩ := eventually_nhds_iff.1 (((hsrc.and hev).and hN').and hωc)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (htend (hWo.mem_nhds hxW))
    set b : ℝ := T + 2 * ((A : ℝ) + 1) / c₀ + 1
    have hTb : (T : ℝ) ≤ b := by
      have : 0 ≤ 2 * ((A : ℝ) + 1) / c₀ := by positivity
      linarith
    have hb0 : b ∈ Ici (0 : ℝ) := le_trans T.2 hTb
    have hsub : Icc (T : ℝ) b ⊆ Ici (0 : ℝ) := fun r hr ↦ le_trans T.2 hr.1
    have hmapsΓ : MapsTo (IciExtend Γ) (Icc (T : ℝ) b) W := fun r hr ↦
      hT ⟨r, hsub hr⟩ (Subtype.coe_le_coe.1 hr.1)
    obtain ⟨n, hn, hsp⟩ := ((hloc T b hsub W hWo hmapsΓ).and
      (hφ.tendsto_atTop.eventually (hspeed T T.2 b hb0 hTb))).exists
    -- the approximant on `[σ T, σ b]` is a causal curve of `Cn 0` in `W`
    have hle : σ (φ n) T ≤ σ (φ n) b := hσ (φ n) T.2 hb0 hTb
    have hcaus : (Cn 0).IsCausalCurveOn (γ (φ n)) (Icc (σ (φ n) T) (σ (φ n) b)) :=
      ((hγφ n).mono_cone fun y ↦ hanti y (Nat.zero_le n)).mono
        ((hγφ n).ordConnected.out (hσs _ T.2) (hσs _ hb0)) ordConnected_Icc
    have hmaps : MapsTo (γ (φ n)) (Icc (σ (φ n) T) (σ (φ n) b)) W := by
      intro r hr
      obtain ⟨r', hr', rfl⟩ := intermediate_value_Icc hTb ((hσc (φ n)).mono hsub) hr
      exact hn hr'
    have hvarφ := hcaus.eVariationOn_le hc₀ (fun y hy ↦ (hWP y hy).1.1.1)
      (fun y hy ↦ (hWP y hy).1.1.2) hle hmaps
    have hvarΨ : eVariationOn (Ψ ∘ γ (φ n)) (Icc (σ (φ n) T) (σ (φ n) b)) ≤
        ENNReal.ofReal ((A : ℝ) + 1) *
          eVariationOn (extChartAt I x ∘ γ (φ n)) (Icc (σ (φ n) T) (σ (φ n) b)) := by
      refine eVariationOn.le_mul_of_edist_le fun y hy z hz ↦ ?_
      simp only [Function.comp_apply]
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((hA _ (hWP _ (hmaps hy)).1.2 _
        (hWP _ (hmaps hz)).1.2).trans ?_)
      gcongr
      linarith
    have hω1 := (hWP _ (hmaps (right_mem_Icc.2 hle))).2
    have hω2 := (hWP _ (hmaps (left_mem_Icc.2 hle))).2
    rw [Real.dist_eq, abs_lt] at hω1 hω2
    have hchain : ENNReal.ofReal (b - T) ≤ ENNReal.ofReal (((A : ℝ) + 1) * (2 / c₀)) := by
      calc ENNReal.ofReal (b - T)
          ≤ eVariationOn (Ψ ∘ γ (φ n)) (Icc (σ (φ n) T) (σ (φ n) b)) := hsp
        _ ≤ ENNReal.ofReal ((A : ℝ) + 1) *
            eVariationOn (extChartAt I x ∘ γ (φ n)) (Icc (σ (φ n) T) (σ (φ n) b)) := hvarΨ
        _ ≤ ENNReal.ofReal ((A : ℝ) + 1) * ENNReal.ofReal (2 / c₀) := by
          gcongr
          refine hvarφ.trans (ENNReal.ofReal_le_ofReal ?_)
          gcongr
          linarith
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
    have hbT : (b : ℝ) - T = 2 * ((A : ℝ) + 1) / c₀ + 1 := by simp only [b]; ring
    rw [hbT] at hchain
    have h2 : ((A : ℝ) + 1) * (2 / c₀) = 2 * ((A : ℝ) + 1) / c₀ := by ring
    linarith

variable (C) in
/-- **Limit curve lemma, future half** (Minguzzi, Lemma 2.1, p. 28). On a `σ`-compact manifold, let
`Cn` be closed cone structures decreasing to `C`. Future inextendible causal rays of the `Cn n` from
points converging to `p` have a subsequence that, after increasing homeomorphic
reparametrizations `σ n` of `[0, ∞)`, converges locally uniformly to a future inextendible causal
ray of `C` from `p`.

Minguzzi assumes a complete Riemannian metric `h` and `h`-arc-length parametrizations in the
statement; here the convergence is in `C(Ici 0, M)` with the compact-open topology. -/
lemma exists_tendsto_isFutureInextendible_of_antitone [T2Space M] [SigmaCompactSpace M]
    {Cn : ℕ → ConeStructure I M} (hCn : ∀ n, (Cn n).IsClosedConeBundle)
    (hanti : ∀ x, Antitone fun n ↦ (Cn n).cone x) (hC : ∀ x, C.cone x = ⨅ n, (Cn n).cone x)
    {c : ℕ → C(Ici (0 : ℝ), M)} (hc : ∀ n, (Cn n).IsCausalCurveOn (IciExtend (c n)) (Ici 0))
    (hinext : ∀ n, IsFutureInextendibleOn (IciExtend (c n)) (Ici 0)) {p : M}
    (hp : Tendsto (fun n ↦ c n ⟨0, mem_Ici.2 le_rfl⟩) atTop (𝓝 p)) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → C(Ici (0 : ℝ), Ici (0 : ℝ))) (Γ : C(Ici (0 : ℝ), M)),
      StrictMono φ ∧
      (∀ n, StrictMono (σ n) ∧ Function.Surjective (σ n) ∧
        σ n ⟨0, mem_Ici.2 le_rfl⟩ = ⟨0, mem_Ici.2 le_rfl⟩) ∧
      C.IsCausalCurveOn (IciExtend Γ) (Ici 0) ∧ IsFutureInextendibleOn (IciExtend Γ) (Ici 0) ∧
      Γ ⟨0, mem_Ici.2 le_rfl⟩ = p ∧ Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ) := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- a proper bump-covering embedding of `M`
  obtain ⟨ι, fs, -⟩ := SmoothBumpCovering.exists_isSubordinate (M := M) I isClosed_univ
    (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  obtain ⟨w, hw1, hwf⟩ := fs.exists_weight
  have hw : ∀ i, w i ≠ 0 := fun i ↦ (zero_lt_one.trans_le (hw1 i)).ne'
  set Ψ := fs.lpEmbedding w
  have hΨc : Continuous Ψ := fs.continuous_lpEmbedding w
  have hΨinj : Function.Injective Ψ := fs.injective_lpEmbedding w hw
  have hΨemb : Topology.IsClosedEmbedding Ψ :=
    .of_continuous_injective_isClosedMap hΨc hΨinj (fs.isProperMap_lpEmbedding w hwf).isClosedMap
  have hΨU := fs.exists_dist_lpEmbedding_le w
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl
  -- the curves on `ℝ`
  set γ : ℕ → ℝ → M := fun n ↦ IciExtend (c n)
  have hγc : ∀ n, Continuous (γ n) := fun n ↦ continuous_IciExtend_iff.2 (c n).continuous
  have hγval : ∀ n (x : Ici (0 : ℝ)), γ n x = c n x := fun n x ↦ IciExtend_of_mem _ x.2
  have hbv : ∀ n, LocallyBoundedVariationOn (Ψ ∘ γ n) (Ici 0) := by
    intro n a b ha hb
    obtain ⟨K, hK⟩ := (((hc n).isLocallyLipschitzCurveOn.locallyLipschitzOn_comp hΨU).mono
      inter_subset_left).exists_lipschitzOnWith_of_compact (isCompact_Icc.inter_left isClosed_Ici)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_)
      (hK.comp_eVariationOn_le (g := id) (mapsTo_id _))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eVariationOn.mono id inter_subset_right).trans_eq (eVariationOn_id_Icc a b))
  have hpause : ∀ n, ∀ a ∈ Ici (0 : ℝ), ∀ b ∈ Ici (0 : ℝ), a < b →
      eVariationOn (Ψ ∘ γ n) (Icc a b) ≠ 0 := by
    intro n a ha b hb hab h0'
    obtain ⟨u, hu, hne⟩ := ((hc n).mono (Icc_subset_Ici_iff hab.le |>.2 ha)
      ordConnected_Icc).exists_ne hab
    exact hne (hΨinj (edist_eq_zero.1 ((eVariationOn.eq_zero_iff _).1 h0' u hu a
      ⟨le_rfl, hab.le⟩)))
  have htop : ∀ n, eVariationOn (Ψ ∘ γ n) (Ici 0) = ⊤ := by
    intro n
    by_contra hfin
    obtain ⟨l, hl⟩ := BoundedVariationOn.exists_tendsto_atTop (f := Ψ ∘ γ n) hfin
    rw [inf_eq_right.2 (le_principal_iff.2 (Ici_mem_atTop 0))] at hl
    have hl' : Tendsto (fun t : Ici (0 : ℝ) ↦ Ψ (γ n t)) atTop (𝓝 l) :=
      tendsto_comp_val_Ici_atTop.2 hl
    obtain ⟨x, rfl⟩ := hΨemb.isClosed_range.mem_of_tendsto hl'
      (Eventually.of_forall fun t ↦ mem_range_self _)
    exact hinext n x (mem_univ x)
      ((hΨemb.isInducing.tendsto_nhds_iff (f := fun t : Ici (0 : ℝ) ↦ γ n t)).2 hl')
  choose σ hσmono hσsurj hσ0 hσspeed using fun n ↦ exists_strictMono_eVariationOn_eq_Ici
    (hΨc.comp (hγc n)).continuousOn (hbv n) (htop n) (hpause n)
  have hdist : ∀ n (a b : Ici (0 : ℝ)), a ≤ b →
      dist (Ψ (c n (σ n a))) (Ψ (c n (σ n b))) ≤ b - a := by
    intro n a b hab
    have hab' : 0 ≤ (b : ℝ) - a := sub_nonneg.2 (Subtype.coe_le_coe.2 hab)
    have h := eVariationOn.edist_le (Ψ ∘ γ n) (s := Icc (σ n a : ℝ) (σ n b))
      (left_mem_Icc.2 ((hσmono n).monotone hab)) (right_mem_Icc.2 ((hσmono n).monotone hab))
    rw [hσspeed n a b hab, edist_dist, Function.comp_apply, Function.comp_apply, hγval, hγval,
      ENNReal.ofReal_le_ofReal_iff hab'] at h
    exact h
  obtain ⟨φ, Γ, hφ, hcaus, hinextΓ, hΓp, hconv⟩ :=
    exists_tendsto_isFutureInextendible_of_lipschitz hCn hanti hC hΨU
      (fun x ↦ fs.exists_dist_extChartAt_le w hw (mem_univ x)) hΨinj
      (fs.isCompact_preimage_closedBall w hwf) hc
      (σ := fun n r ↦ (σ n (projIci 0 r) : ℝ))
      (fun n a _ b _ hab ↦ Subtype.coe_le_coe.2 ((hσmono n).monotone (monotone_projIci hab)))
      (fun n ↦ (continuous_subtype_val.comp ((σ n).continuous.comp
        continuous_projIci)).continuousOn) (fun n r _ ↦ (σ n _).2)
      (g := fun n ↦ (c n).comp (σ n))
      (fun n x ↦ by
        simp only [projIci_of_mem x.2]
        exact (IciExtend_of_mem (c n) (σ n x).2).symm)
      (fun n a b ↦ by
        rcases le_total a b with hab | hba
        · rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hab))]
          exact hdist n a b hab
        · rw [Subtype.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hba)), dist_comm]
          exact hdist n b a hba)
      (fun a ha b hb hab ↦ Eventually.of_forall fun n ↦ by
        have hab' : (⟨a, ha⟩ : Ici (0 : ℝ)) ≤ ⟨b, hb⟩ := hab
        simp only [projIci_of_mem ha, projIci_of_mem hb]
        rw [hσspeed n ⟨a, ha⟩ ⟨b, hb⟩ hab'])
      (by simpa [hσ0] using hp)
  exact ⟨φ, fun n ↦ σ (φ n), Γ, hφ, fun n ↦ ⟨hσmono _, hσsurj _, hσ0 _⟩, hcaus, hinextΓ, hΓp,
    hconv⟩

variable (C) in
/-- **Limit curve lemma, future half** (Minguzzi, Lemma 2.1, p. 28), for one closed cone structure:
`exists_tendsto_isFutureInextendible_of_antitone` for the constant sequence. -/
lemma exists_tendsto_isFutureInextendible [T2Space M] [SigmaCompactSpace M]
    (hC : C.IsClosedConeBundle)
    {c : ℕ → C(Ici (0 : ℝ), M)} (hc : ∀ n, C.IsCausalCurveOn (IciExtend (c n)) (Ici 0))
    (hinext : ∀ n, IsFutureInextendibleOn (IciExtend (c n)) (Ici 0)) {p : M}
    (hp : Tendsto (fun n ↦ c n ⟨0, mem_Ici.2 le_rfl⟩) atTop (𝓝 p)) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → C(Ici (0 : ℝ), Ici (0 : ℝ))) (Γ : C(Ici (0 : ℝ), M)),
      StrictMono φ ∧
      (∀ n, StrictMono (σ n) ∧ Function.Surjective (σ n) ∧
        σ n ⟨0, mem_Ici.2 le_rfl⟩ = ⟨0, mem_Ici.2 le_rfl⟩) ∧
      C.IsCausalCurveOn (IciExtend Γ) (Ici 0) ∧ IsFutureInextendibleOn (IciExtend Γ) (Ici 0) ∧
      Γ ⟨0, mem_Ici.2 le_rfl⟩ = p ∧ Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ) :=
  exists_tendsto_isFutureInextendible_of_antitone C (fun _ ↦ hC) (fun _ ↦ antitone_const)
    (fun _ ↦ iInf_const.symm) hc hinext hp

variable (C) in
/-- **Limit curve lemma, past half** (Minguzzi, Lemma 2.1, p. 28). On a `σ`-compact manifold, let
`Cn` be closed cone structures decreasing to `C`. Past inextendible causal curves of the `Cn n` on
`(-∞, 0]` ending at points converging to `p` have a subsequence that, after increasing
homeomorphic reparametrizations of `(-∞, 0]`, converges locally uniformly to a past inextendible
causal curve of `C` ending at `p`. It is the future half for the reversed cones. -/
lemma exists_tendsto_isPastInextendible_of_antitone [T2Space M] [SigmaCompactSpace M]
    {Cn : ℕ → ConeStructure I M} (hCn : ∀ n, (Cn n).IsClosedConeBundle)
    (hanti : ∀ x, Antitone fun n ↦ (Cn n).cone x) (hC : ∀ x, C.cone x = ⨅ n, (Cn n).cone x)
    {c : ℕ → C(Iic (0 : ℝ), M)} (hc : ∀ n, (Cn n).IsCausalCurveOn (IicExtend (c n)) (Iic 0))
    (hinext : ∀ n, IsPastInextendibleOn (IicExtend (c n)) (Iic 0)) {p : M}
    (hp : Tendsto (fun n ↦ c n ⟨0, mem_Iic.2 le_rfl⟩) atTop (𝓝 p)) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → C(Iic (0 : ℝ), Iic (0 : ℝ))) (Γ : C(Iic (0 : ℝ), M)),
      StrictMono φ ∧
      (∀ n, StrictMono (σ n) ∧ Function.Surjective (σ n) ∧
        σ n ⟨0, mem_Iic.2 le_rfl⟩ = ⟨0, mem_Iic.2 le_rfl⟩) ∧
      C.IsCausalCurveOn (IicExtend Γ) (Iic 0) ∧ IsPastInextendibleOn (IicExtend Γ) (Iic 0) ∧
      Γ ⟨0, mem_Iic.2 le_rfl⟩ = p ∧ Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ) := by
  set ν : C(Iic (0 : ℝ), Ici (0 : ℝ)) :=
    ⟨fun u ↦ ⟨-u, neg_nonneg.2 u.2⟩, (continuous_neg.comp continuous_subtype_val).subtype_mk _⟩
  set ν' : C(Ici (0 : ℝ), Iic (0 : ℝ)) :=
    ⟨fun u ↦ ⟨-u, neg_nonpos.2 u.2⟩, (continuous_neg.comp continuous_subtype_val).subtype_mk _⟩
  have hνν' : ∀ u, ν (ν' u) = u := fun u ↦ Subtype.ext (neg_neg _)
  have hν'ν : ∀ u, ν' (ν u) = u := fun u ↦ Subtype.ext (neg_neg _)
  -- the curves read backwards
  set c' : ℕ → C(Ici (0 : ℝ), M) := fun n ↦ (c n).comp ν'
  have hcc' : ∀ n, (fun u : Iic (0 : ℝ) ↦ c' n ⟨-u, neg_nonneg.2 u.2⟩) = c n := fun n ↦
    funext fun u ↦ congrArg (c n) (hν'ν u)
  have hc' : ∀ n, (Cn n).reverse.IsCausalCurveOn (IciExtend (c' n)) (Ici 0) := fun n ↦ by
    rw [← isCausalCurveOn_IicExtend_neg_iff, hcc']
    exact hc n
  have hinext' : ∀ n, IsFutureInextendibleOn (IciExtend (c' n)) (Ici 0) := fun n ↦ by
    rw [← isPastInextendibleOn_IicExtend_neg_iff, hcc']
    exact hinext n
  obtain ⟨φ, σ', Γ', hφ, hσ', hcaus, hinextΓ, hΓp, hconv⟩ :=
    exists_tendsto_isFutureInextendible_of_antitone C.reverse (fun n ↦ (hCn n).reverse)
      (antitone_reverse_cone hanti) (reverse_cone_iInf hC) hc' hinext'
      (p := p) (by simpa [c', ν'] using hp)
  refine ⟨φ, fun n ↦ ν'.comp ((σ' n).comp ν), Γ'.comp ν, hφ, fun n ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 : ν b < ν a := Subtype.mk_lt_mk.2 (neg_lt_neg (Subtype.coe_lt_coe.2 hab))
    exact Subtype.mk_lt_mk.2 (neg_lt_neg (Subtype.coe_lt_coe.2 ((hσ' n).1 h1)))
  · intro u
    obtain ⟨v, hv⟩ := (hσ' n).2.1 (ν u)
    exact ⟨ν' v, by simp only [ContinuousMap.comp_apply, hνν', hv, hν'ν]⟩
  · have hν0 : ν ⟨0, mem_Iic.2 le_rfl⟩ = ⟨0, mem_Ici.2 le_rfl⟩ := Subtype.ext neg_zero
    have hν'0 : ν' ⟨0, mem_Ici.2 le_rfl⟩ = ⟨0, mem_Iic.2 le_rfl⟩ := Subtype.ext neg_zero
    simp only [ContinuousMap.comp_apply]
    rw [hν0, (hσ' n).2.2, hν'0]
  · exact isCausalCurveOn_IicExtend_neg_iff.2 hcaus
  · exact isPastInextendibleOn_IicExtend_neg_iff.2 hinextΓ
  · simpa [ν] using hΓp
  · have hfun : (fun n ↦ (c (φ n)).comp (ν'.comp ((σ' n).comp ν))) =
        fun n ↦ ((c' (φ n)).comp (σ' n)).comp ν := funext fun n ↦ rfl
    rw [hfun]
    exact ((ContinuousMap.continuous_precomp ν).tendsto Γ').comp hconv

variable (C) in
/-- **Limit curve lemma, past half** (Minguzzi, Lemma 2.1, p. 28), for one closed cone structure:
`exists_tendsto_isPastInextendible_of_antitone` for the constant sequence. -/
lemma exists_tendsto_isPastInextendible [T2Space M] [SigmaCompactSpace M]
    (hC : C.IsClosedConeBundle)
    {c : ℕ → C(Iic (0 : ℝ), M)} (hc : ∀ n, C.IsCausalCurveOn (IicExtend (c n)) (Iic 0))
    (hinext : ∀ n, IsPastInextendibleOn (IicExtend (c n)) (Iic 0)) {p : M}
    (hp : Tendsto (fun n ↦ c n ⟨0, mem_Iic.2 le_rfl⟩) atTop (𝓝 p)) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → C(Iic (0 : ℝ), Iic (0 : ℝ))) (Γ : C(Iic (0 : ℝ), M)),
      StrictMono φ ∧
      (∀ n, StrictMono (σ n) ∧ Function.Surjective (σ n) ∧
        σ n ⟨0, mem_Iic.2 le_rfl⟩ = ⟨0, mem_Iic.2 le_rfl⟩) ∧
      C.IsCausalCurveOn (IicExtend Γ) (Iic 0) ∧ IsPastInextendibleOn (IicExtend Γ) (Iic 0) ∧
      Γ ⟨0, mem_Iic.2 le_rfl⟩ = p ∧ Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ) :=
  exists_tendsto_isPastInextendible_of_antitone C (fun _ ↦ hC) (fun _ ↦ antitone_const)
    (fun _ ↦ iInf_const.symm) hc hinext hp

/-- **Long causal paths have limit rays.** Let `Cn` be closed cone structures decreasing to `C`,
and `Ψ` an injective map into a normed space, locally bi-Lipschitz in charts, with compact
preimages of closed balls. Causal paths of the `Cn n` from points converging to `p`, whose lengths
measured by `Ψ` tend to infinity, have a subsequence that, read by arc length from the start and
stopped at the end (`σ n`), converges locally uniformly to a future inextendible causal ray of `C`
from `p`. The parametrizations `σ n` measure arc length up to the length of the path. -/
lemma exists_tendsto_isFutureInextendible_of_tendsto_eVariationOn [T2Space M]
    {Cn : ℕ → ConeStructure I M} (hCn : ∀ n, (Cn n).IsClosedConeBundle)
    (hanti : ∀ x, Antitone fun n ↦ (Cn n).cone x) (hC : ∀ x, C.cone x = ⨅ n, (Cn n).cone x)
    {F : Type*} [NormedAddCommGroup F] {Ψ : M → F}
    (hΨ : ∀ x, ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (Ψ y) (Ψ z) ≤ A * dist (extChartAt I x y) (extChartAt I x z))
    (hΨK : ∀ x, ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (extChartAt I x y) (extChartAt I x z) ≤ A * dist (Ψ y) (Ψ z))
    (hΨinj : Function.Injective Ψ) (hΨball : ∀ y R, IsCompact (Ψ ⁻¹' Metric.closedBall y R))
    {c : ℕ → C(unitInterval, M)} (hc : ∀ n, (Cn n).IsCausalPath (c n))
    (hbv : ∀ n, BoundedVariationOn (Ψ ∘ IccExtend zero_le_one (c n)) (Icc 0 1))
    (hℓ : Tendsto (fun n ↦ (eVariationOn (Ψ ∘ IccExtend zero_le_one (c n)) (Icc 0 1)).toReal)
      atTop atTop)
    {p : M} (hp : Tendsto (fun n ↦ c n 0) atTop (𝓝 p)) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → C(Ici (0 : ℝ), unitInterval)) (Γ : C(Ici (0 : ℝ), M)),
      StrictMono φ ∧ (∀ n, Monotone (σ n) ∧ σ n ⟨0, mem_Ici.2 le_rfl⟩ = 0) ∧
      C.IsCausalCurveOn (IciExtend Γ) (Ici 0) ∧ IsFutureInextendibleOn (IciExtend Γ) (Ici 0) ∧
      Γ ⟨0, mem_Ici.2 le_rfl⟩ = p ∧ Tendsto (fun n ↦ (c (φ n)).comp (σ (φ n))) atTop (𝓝 Γ) ∧
      ∀ n (s : Ici (0 : ℝ)),
        (s : ℝ) ≤ (eVariationOn (Ψ ∘ IccExtend zero_le_one (c n)) (Icc 0 1)).toReal →
          eVariationOn (Ψ ∘ IccExtend zero_le_one (c n)) (Icc 0 (σ n s)) = ENNReal.ofReal s := by
  classical
  have hΨc : Continuous Ψ := continuous_of_forall_exists_dist_le hΨ
  set γ : ℕ → ℝ → M := fun n ↦ IccExtend zero_le_one (c n)
  set ℓ : ℕ → ℝ := fun n ↦ (eVariationOn (Ψ ∘ γ n) (Icc 0 1)).toReal
  have hγval : ∀ n (x : unitInterval), γ n x = c n x := fun n x ↦ IccExtend_val _ _ x
  have hpause : ∀ n, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b →
      eVariationOn (Ψ ∘ γ n) (Icc a b) ≠ 0 := by
    intro n a ha b hb hab h0
    obtain ⟨u, hu, hne⟩ := ((hc n).mono (Icc_subset_Icc ha.1 hb.2) ordConnected_Icc).exists_ne hab
    exact hne (hΨinj (edist_eq_zero.1 ((eVariationOn.eq_zero_iff _).1 h0 u hu a
      ⟨le_rfl, hab.le⟩)))
  choose τ hτmono hτ0 hτ1 hτspeed using fun n ↦ exists_strictMono_eVariationOn_eq
    (hΨc.comp (continuous_IccExtend_iff.2 (c n).continuous)).continuousOn (hbv n) (hpause n)
  have hℓpos : ∀ n, 0 < ℓ n := fun n ↦ ENNReal.toReal_pos (hpause n 0
    (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) zero_lt_one) (hbv n)
  -- arc length from the start, stopped at the end
  set κ : ℕ → C(Ici (0 : ℝ), unitInterval) := fun n ↦
    ⟨fun t ↦ projIcc 0 1 zero_le_one ((t : ℝ) / ℓ n),
      continuous_projIcc.comp (continuous_subtype_val.div_const _)⟩
  set σ : ℕ → C(Ici (0 : ℝ), unitInterval) := fun n ↦ (τ n).comp (κ n)
  have hκmono : ∀ n, Monotone (κ n) := fun n a b hab ↦ monotone_projIcc (h := zero_le_one)
    (div_le_div_of_nonneg_right (Subtype.coe_le_coe.2 hab) (hℓpos n).le)
  have hκ0 : ∀ n, κ n ⟨0, mem_Ici.2 le_rfl⟩ = 0 := fun n ↦ by
    simp only [κ, ContinuousMap.coe_mk, zero_div]
    exact projIcc_left _
  have hσ0 : ∀ n, σ n ⟨0, mem_Ici.2 le_rfl⟩ = 0 := fun n ↦ by
    simp only [σ, ContinuousMap.comp_apply, hκ0, hτ0]
  have hvar : ∀ n (a b : Ici (0 : ℝ)), a ≤ b → eVariationOn (Ψ ∘ γ n)
      (Icc (σ n a : ℝ) (σ n b)) = ENNReal.ofReal (ℓ n * ((κ n b : ℝ) - κ n a)) := fun n a b hab ↦
    hτspeed n (κ n a) (κ n b) (hκmono n hab)
  have hκsub : ∀ n (a b : Ici (0 : ℝ)), a ≤ b → ℓ n * ((κ n b : ℝ) - κ n a) ≤ b - a := by
    intro n a b hab
    have h := coe_projIcc_sub_le zero_le_one
      (div_le_div_of_nonneg_right (Subtype.coe_le_coe.2 hab) (hℓpos n).le)
    calc ℓ n * ((κ n b : ℝ) - κ n a) ≤ ℓ n * ((b : ℝ) / ℓ n - a / ℓ n) :=
          mul_le_mul_of_nonneg_left h (hℓpos n).le
      _ = b - a := by
        have := (hℓpos n).ne'
        field_simp
  have hκval : ∀ n (t : Ici (0 : ℝ)), (t : ℝ) ≤ ℓ n → (κ n t : ℝ) = t / ℓ n := fun n t ht ↦ by
    simp only [κ, ContinuousMap.coe_mk]
    rw [projIcc_of_mem _ ⟨div_nonneg t.2 (hℓpos n).le, (div_le_one (hℓpos n)).2 ht⟩]
  have hpos : ∀ n (s : Ici (0 : ℝ)), (s : ℝ) ≤ ℓ n →
      eVariationOn (Ψ ∘ γ n) (Icc 0 (σ n s)) = ENNReal.ofReal s := by
    intro n s hs
    have h := hvar n ⟨0, mem_Ici.2 le_rfl⟩ s (Subtype.coe_le_coe.1 s.2)
    rw [hσ0, hκ0, hκval n s hs] at h
    simp only [Set.Icc.coe_zero, sub_zero] at h
    rw [h, mul_div_cancel₀ _ (hℓpos n).ne']
  have hdist : ∀ n (a b : Ici (0 : ℝ)), a ≤ b →
      dist (Ψ (c n (σ n a))) (Ψ (c n (σ n b))) ≤ b - a := by
    intro n a b hab
    have h := eVariationOn.edist_le (Ψ ∘ γ n) (s := Icc (σ n a : ℝ) (σ n b))
      (left_mem_Icc.2 (Subtype.coe_le_coe.2 ((hτmono n).monotone (hκmono n hab))))
      (right_mem_Icc.2 (Subtype.coe_le_coe.2 ((hτmono n).monotone (hκmono n hab))))
    rw [hvar n a b hab, edist_dist, Function.comp_apply, Function.comp_apply, hγval, hγval] at h
    exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hℓpos n).le
      (sub_nonneg.2 (Subtype.coe_le_coe.2 (hκmono n hab))))).1 h).trans (hκsub n a b hab)
  obtain ⟨φ, Γ, hφ, hcaus, hinextΓ, hΓp, hconv⟩ :=
    exists_tendsto_isFutureInextendible_of_lipschitz hCn hanti hC hΨ hΨK hΨinj hΨball hc
      (σ := fun n r ↦ (σ n (projIci 0 r) : ℝ))
      (fun n a _ b _ hab ↦ Subtype.coe_le_coe.2 ((hτmono n).monotone
        (hκmono n (monotone_projIci hab))))
      (fun n ↦ (continuous_subtype_val.comp ((σ n).continuous.comp
        continuous_projIci)).continuousOn) (fun n r _ ↦ (σ n _).2)
      (g := fun n ↦ (c n).comp (σ n))
      (fun n x ↦ by
        simp only [projIci_of_mem x.2]
        exact (hγval n (σ n x)).symm)
      (fun n a b ↦ by
        rcases le_total a b with hab | hba
        · rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hab))]
          exact hdist n a b hab
        · rw [Subtype.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hba)), dist_comm]
          exact hdist n b a hba)
      (fun a ha b hb hab ↦ by
        filter_upwards [hℓ.eventually_ge_atTop b] with n hn
        have hab' : (⟨a, ha⟩ : Ici (0 : ℝ)) ≤ ⟨b, hb⟩ := hab
        simp only [projIci_of_mem ha, projIci_of_mem hb]
        rw [hvar n ⟨a, ha⟩ ⟨b, hb⟩ hab', hκval n ⟨b, hb⟩ hn, hκval n ⟨a, ha⟩ (hab.trans hn)]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        have := (hℓpos n).ne'
        field_simp)
      (by simpa [hσ0] using hp)
  exact ⟨φ, σ, Γ, hφ, fun n ↦ ⟨(hτmono n).monotone.comp (hκmono n), hσ0 n⟩, hcaus, hinextΓ,
    hΓp, hconv, hpos⟩

variable (C) in
/-- **Limit curve theorem** (Minguzzi, Theorem 2.14, pp. 28–29). On a `σ`-compact manifold, let `Cn`
be closed cone structures decreasing to `C`, and let causal paths of the `Cn n` run from points
converging to `p` to points converging to `q ≠ p`. Either (i) a subsequence, after increasing
homeomorphic reparametrizations of `[0, 1]`, converges uniformly to a causal path of `C` from `p`
to `q`; or (ii) a subsequence, read by arc length from the start (`σp n`) and from the end
(`σq n`), converges locally uniformly to a future inextendible causal ray of `C` from `p` and to a
past inextendible causal curve of `C` ending at `q`, and every point of the first is related to
every point of the second by the closure of each `J(Cn n)`.

Minguzzi assumes a complete Riemannian metric `h` and `h`-arc-length parametrizations in the
statement; here the convergence is in `C(unitInterval, M)`, `C(Ici 0, M)` and `C(Iic 0, M)` with
the compact-open topology. No strong causality is assumed: under strong causality on a compact set
containing the paths, case (i) holds (`exists_tendsto_isCausalPath`). -/
lemma exists_tendsto_isCausalPath_or_of_antitone [T2Space M] [SigmaCompactSpace M]
    {Cn : ℕ → ConeStructure I M} (hCn : ∀ n, (Cn n).IsClosedConeBundle)
    (hanti : ∀ x, Antitone fun n ↦ (Cn n).cone x) (hC : ∀ x, C.cone x = ⨅ n, (Cn n).cone x)
    {c : ℕ → C(unitInterval, M)} (hc : ∀ n, (Cn n).IsCausalPath (c n)) {p q : M}
    (hp : Tendsto (fun n ↦ c n 0) atTop (𝓝 p)) (hq : Tendsto (fun n ↦ c n 1) atTop (𝓝 q))
    (hpq : p ≠ q) :
    (∃ (φ : ℕ → ℕ) (σ : ℕ → C(unitInterval, unitInterval)) (Γ : C(unitInterval, M)),
      StrictMono φ ∧ (∀ n, StrictMono (σ n) ∧ σ n 0 = 0 ∧ σ n 1 = 1) ∧
      C.IsCausalPath Γ ∧ Γ 0 = p ∧ Γ 1 = q ∧
      Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ)) ∨
    (∃ (φ : ℕ → ℕ) (σp : ℕ → C(Ici (0 : ℝ), unitInterval))
        (σq : ℕ → C(Iic (0 : ℝ), unitInterval)) (Γp : C(Ici (0 : ℝ), M)) (Γq : C(Iic (0 : ℝ), M)),
      StrictMono φ ∧
      (∀ n, Monotone (σp n) ∧ σp n ⟨0, mem_Ici.2 le_rfl⟩ = 0 ∧ Monotone (σq n) ∧
        σq n ⟨0, mem_Iic.2 le_rfl⟩ = 1) ∧
      C.IsCausalCurveOn (IciExtend Γp) (Ici 0) ∧ IsFutureInextendibleOn (IciExtend Γp) (Ici 0) ∧
      Γp ⟨0, mem_Ici.2 le_rfl⟩ = p ∧
      C.IsCausalCurveOn (IicExtend Γq) (Iic 0) ∧ IsPastInextendibleOn (IicExtend Γq) (Iic 0) ∧
      Γq ⟨0, mem_Iic.2 le_rfl⟩ = q ∧
      Tendsto (fun n ↦ (c (φ n)).comp (σp n)) atTop (𝓝 Γp) ∧
      Tendsto (fun n ↦ (c (φ n)).comp (σq n)) atTop (𝓝 Γq) ∧
      ∀ s t, (Γp s, Γq t) ∈ ⋂ n, closure {x : M × M | (Cn n).CausalLE x.1 x.2}) := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- a proper bump-covering embedding of `M`
  obtain ⟨ι, fs, -⟩ := SmoothBumpCovering.exists_isSubordinate (M := M) I isClosed_univ
    (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  obtain ⟨w, hw1, hwf⟩ := fs.exists_weight
  have hw : ∀ i, w i ≠ 0 := fun i ↦ (zero_lt_one.trans_le (hw1 i)).ne'
  set Ψ := fs.lpEmbedding w
  have hΨc : Continuous Ψ := fs.continuous_lpEmbedding w
  have hΨinj : Function.Injective Ψ := fs.injective_lpEmbedding w hw
  have hΨU := fs.exists_dist_lpEmbedding_le w
  have hΨL : ∀ x, ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (extChartAt I x y) (extChartAt I x z) ≤ A * dist (Ψ y) (Ψ z) := fun x ↦
    fs.exists_dist_extChartAt_le w hw (mem_univ x)
  have hΨball := fs.isCompact_preimage_closedBall w hwf
  -- the paths on `ℝ` and their lengths
  set γ : ℕ → ℝ → M := fun n ↦ IccExtend zero_le_one (c n)
  have hγval : ∀ n (x : unitInterval), γ n x = c n x := fun n x ↦ IccExtend_val _ _ x
  have hγ0 : ∀ n, γ n 0 = c n 0 := fun n ↦ hγval n 0
  have hbv : ∀ n, BoundedVariationOn (Ψ ∘ γ n) (Icc 0 1) := by
    intro n
    obtain ⟨K, hK⟩ := ((hc n).isLocallyLipschitzCurveOn.locallyLipschitzOn_comp
      hΨU).exists_lipschitzOnWith_of_compact isCompact_Icc
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_)
      (hK.comp_eVariationOn_le (g := id) (mapsTo_id _))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_id_Icc 0 1).le
  set ℓ : ℕ → ℝ := fun n ↦ (eVariationOn (Ψ ∘ γ n) (Icc 0 1)).toReal
  have hdist_le : ∀ n (t : unitInterval), dist (Ψ (c n t)) (Ψ (c n 0)) ≤ ℓ n := by
    intro n t
    have h := ENNReal.toReal_mono (hbv n) (eVariationOn.edist_le (Ψ ∘ γ n) t.2
      (left_mem_Icc.2 zero_le_one))
    rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Function.comp_apply, Function.comp_apply,
      hγval, hγ0] at h
  by_cases hbdd : ∃ L, ∃ᶠ n in atTop, ℓ n ≤ L
  · -- bounded lengths along a subsequence: a limit path
    left
    obtain ⟨L, hL⟩ := hbdd
    obtain ⟨ψ, hψ, hψL⟩ := extraction_of_frequently_atTop hL
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (((hΨc.tendsto p).comp hp).eventually (Metric.ball_mem_nhds (Ψ p) one_pos))
    set ψ' : ℕ → ℕ := fun n ↦ ψ (n + N)
    have hψ' : StrictMono ψ' := fun a b h ↦ hψ (by omega)
    have hcK : ∀ n t, c (ψ' n) t ∈ Ψ ⁻¹' Metric.closedBall (Ψ p) (L + 1) := by
      intro n t
      have h1 := hdist_le (ψ' n) t
      have h2 : dist (Ψ (c (ψ' n) 0)) (Ψ p) < 1 :=
        hN _ ((Nat.le_add_left N n).trans (hψ.id_le _))
      have h3 := hψL (n + N)
      rw [mem_preimage, Metric.mem_closedBall]
      linarith [dist_triangle (Ψ (c (ψ' n) t)) (Ψ (c (ψ' n) 0)) (Ψ p)]
    obtain ⟨φ, σ, Γ, hφ, hσ, hΓ, hΓp, hΓq, hconv⟩ :=
      exists_tendsto_isCausalPath_of_eVariationOn_le (C := C) hCn hanti hC hΨU
        (hΨball (Ψ p) (L + 1)) (fun x _ ↦ hΨL x) hΨinj.injOn (c := fun n ↦ c (ψ' n))
        (fun n ↦ IsCausalCurveOn.mono_cone (hc (ψ' n)) fun x ↦ hanti x (hψ'.id_le n)) hcK
        (Lb := L) (fun n ↦ (ENNReal.le_ofReal_iff_toReal_le (hbv _)
          (ENNReal.toReal_nonneg.trans (hψL (n + N)))).2 (hψL (n + N)))
        (hp.comp hψ'.tendsto_atTop) (hq.comp hψ'.tendsto_atTop) hpq
    exact ⟨ψ' ∘ φ, σ, Γ, hψ'.comp hφ, hσ, hΓ, hΓp, hΓq, hconv⟩
  -- lengths tending to infinity: two limit rays
  right
  push Not at hbdd
  have hℓ : Tendsto ℓ atTop atTop := tendsto_atTop.2 fun L ↦ (hbdd L).mono fun _ h ↦ h.le
  obtain ⟨φ₁, σp, Γp, hφ₁, hσp, hcausp, hinextp, hΓp, hconvp, hposp⟩ :=
    exists_tendsto_isFutureInextendible_of_tendsto_eVariationOn hCn hanti hC hΨU hΨL hΨinj hΨball
      hc hbv hℓ hp
  -- the paths read backwards
  set rev : C(unitInterval, unitInterval) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  set cr : ℕ → C(unitInterval, M) := fun n ↦ (c (φ₁ n)).comp rev
  have hγr : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1,
      IccExtend zero_le_one (cr n) t = γ (φ₁ n) (-1 * t + 1) := by
    intro n t ht
    have ht' : -1 * t + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [IccExtend_of_mem _ _ ht]
    refine (congrArg (c (φ₁ n)) (Subtype.ext ?_)).trans (IccExtend_of_mem _ _ ht').symm
    simp only [rev, ContinuousMap.coe_mk, unitInterval.coe_symm_eq]
    ring
  have himg : ∀ w ∈ Icc (0 : ℝ) 1, (fun t : ℝ ↦ 1 - t) '' Icc 0 w = Icc (1 - w) 1 := by
    intro w hw
    ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun hy ↦ ⟨1 - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by ring⟩⟩
  have hvrw : ∀ n, ∀ w ∈ Icc (0 : ℝ) 1, eVariationOn (Ψ ∘ IccExtend zero_le_one (cr n))
      (Icc 0 w) = eVariationOn (Ψ ∘ γ (φ₁ n)) (Icc (1 - w) 1) := by
    intro n w hw
    rw [← himg w hw, ← eVariationOn.comp_eq_of_antitoneOn _ (fun t : ℝ ↦ 1 - t)
      (fun a _ b _ h ↦ sub_le_sub_left h 1)]
    refine eVariationOn.eq_of_eqOn fun t ht ↦ ?_
    simp only [Function.comp_apply]
    rw [hγr n t ⟨ht.1, ht.2.trans hw.2⟩]
    congr 2
    ring
  have hvr : ∀ n, eVariationOn (Ψ ∘ IccExtend zero_le_one (cr n)) (Icc 0 1) =
      eVariationOn (Ψ ∘ γ (φ₁ n)) (Icc 0 1) := fun n ↦ by
    rw [hvrw n 1 (right_mem_Icc.2 zero_le_one), sub_self]
  have hpre : (fun t : ℝ ↦ -1 * t + 1) ⁻¹' Icc 0 1 = Icc 0 1 := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hcr : ∀ n, (Cn n).reverse.IsCausalPath (cr n) := by
    intro n
    have h := IsCausalCurveOn.comp_mul_add_of_neg (IsCausalCurveOn.mono_cone (hc (φ₁ n))
      fun x ↦ hanti x (hφ₁.id_le n)) (a := -1) (by norm_num) 1
    rw [hpre] at h
    exact h.congr fun t ht ↦ (hγr n t ht).symm
  have hq' : Tendsto (fun n ↦ cr n 0) atTop (𝓝 q) := by
    have h := hq.comp hφ₁.tendsto_atTop
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, cr, rev, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      unitInterval.symm_zero]
  obtain ⟨φ₂, σr, Γr, hφ₂, hσr, hcausr, hinextr, hΓr, hconvr, hposr⟩ :=
    exists_tendsto_isFutureInextendible_of_tendsto_eVariationOn (C := C.reverse)
      (fun n ↦ (hCn n).reverse) (antitone_reverse_cone hanti) (reverse_cone_iInf hC) hΨU hΨL
      hΨinj hΨball hcr (fun n ↦ by rw [BoundedVariationOn, hvr]; exact hbv _)
      ((hℓ.comp hφ₁.tendsto_atTop).congr fun n ↦ (congrArg ENNReal.toReal (hvr n)).symm)
      hq'
  set ν : C(Iic (0 : ℝ), Ici (0 : ℝ)) :=
    ⟨fun u ↦ ⟨-u, neg_nonneg.2 u.2⟩, (continuous_neg.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨φ₁ ∘ φ₂, fun n ↦ σp (φ₁ (φ₂ n)), fun n ↦ rev.comp ((σr (φ₂ n)).comp ν), Γp,
    Γr.comp ν, hφ₁.comp hφ₂, fun n ↦ ⟨(hσp _).1, (hσp _).2, ?_, ?_⟩, hcausp, hinextp, hΓp,
    isCausalCurveOn_IicExtend_neg_iff.2 hcausr, isPastInextendibleOn_IicExtend_neg_iff.2 hinextr,
    by simpa [ν] using hΓr, hconvp.comp hφ₂.tendsto_atTop, ?_, ?_⟩
  · intro a b hab
    have hνab : ν b ≤ ν a := Subtype.mk_le_mk.2 (neg_le_neg (Subtype.coe_le_coe.2 hab))
    exact unitInterval.symm_le_symm.2 ((hσr (φ₂ n)).1 hνab)
  · have hν0 : ν ⟨0, mem_Iic.2 le_rfl⟩ = ⟨0, mem_Ici.2 le_rfl⟩ := Subtype.ext neg_zero
    simp only [ContinuousMap.comp_apply]
    rw [hν0, (hσr (φ₂ n)).2]
    exact unitInterval.symm_zero
  · have hfun : (fun n ↦ (c ((φ₁ ∘ φ₂) n)).comp (rev.comp ((σr (φ₂ n)).comp ν))) =
        fun n ↦ ((cr (φ₂ n)).comp (σr (φ₂ n))).comp ν := funext fun n ↦ rfl
    rw [hfun]
    exact ((ContinuousMap.continuous_precomp ν).tendsto Γr).comp hconvr
  · -- the two rays are causally related in the limit
    intro s t
    refine mem_iInter.2 fun m ↦ ?_
    have hlim : Tendsto (fun k ↦ (c (φ₁ (φ₂ k)) (σp (φ₁ (φ₂ k)) s),
        cr (φ₂ k) (σr (φ₂ k) (ν t)))) atTop (𝓝 (Γp s, Γr (ν t))) :=
      (((continuous_eval_const s).tendsto Γp).comp (hconvp.comp hφ₂.tendsto_atTop)).prodMk_nhds
        (((continuous_eval_const (ν t)).tendsto Γr).comp hconvr)
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [(hφ₁.comp hφ₂).tendsto_atTop.eventually_ge_atTop m,
      (hℓ.comp (hφ₁.comp hφ₂).tendsto_atTop).eventually_gt_atTop ((s : ℝ) + ν t)]
      with k hkm hkℓ
    simp only [Function.comp_apply] at hkm hkℓ
    have hs0 : (0 : ℝ) ≤ s := s.2
    have ht0 : (0 : ℝ) ≤ ν t := (ν t).2
    have hu := hposp (φ₁ (φ₂ k)) s (by simp only [ℓ] at hkℓ; linarith)
    have hv := hposr (φ₂ k) (ν t) (by rw [hvr]; simp only [ℓ] at hkℓ; linarith)
    rw [hvrw (φ₂ k) _ (σr (φ₂ k) (ν t)).2] at hv
    set u : ℝ := Subtype.val (σp (φ₁ (φ₂ k)) s)
    set v : ℝ := 1 - Subtype.val (σr (φ₂ k) (ν t))
    have hu1 : u ∈ Icc (0 : ℝ) 1 := (σp (φ₁ (φ₂ k)) s).2
    have hv1 : v ∈ Icc (0 : ℝ) 1 := (rev (σr (φ₂ k) (ν t))).2
    have huv : u ≤ v := by
      by_contra h
      push Not at h
      have htot := eVariationOn.Icc_add_Icc (Ψ ∘ γ (φ₁ (φ₂ k))) (s := univ) hu1.1 hu1.2
        (mem_univ _)
      simp only [univ_inter] at htot
      have hle : eVariationOn (Ψ ∘ γ (φ₁ (φ₂ k))) (Icc u 1) ≤
          eVariationOn (Ψ ∘ γ (φ₁ (φ₂ k))) (Icc v 1) :=
        eVariationOn.mono _ (Icc_subset_Icc h.le le_rfl)
      have hsum : ENNReal.ofReal (ℓ (φ₁ (φ₂ k))) ≤ ENNReal.ofReal ((s : ℝ) + ν t) := by
        rw [ENNReal.ofReal_add hs0 ht0, ← hu, ← hv]
        simp only [ℓ]
        rw [ENNReal.ofReal_toReal (hbv _), ← htot]
        gcongr
      rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
      linarith
    have hJ : (Cn (φ₁ (φ₂ k))).CausalLE (γ (φ₁ (φ₂ k)) u) (γ (φ₁ (φ₂ k)) v) := by
      rcases huv.eq_or_lt with h | h
      · rw [h]
      · exact (causalPrec_of_isCausalCurveOn ((hc (φ₁ (φ₂ k))).mono
          (Icc_subset_Icc hu1.1 hv1.2) ordConnected_Icc) h).causalLE
    have hJm := hJ.mono_cone fun x ↦ hanti x hkm
    have hγv : γ (φ₁ (φ₂ k)) v = cr (φ₂ k) (σr (φ₂ k) (ν t)) :=
      hγval _ (rev (σr (φ₂ k) (ν t)))
    rwa [hγval, hγv] at hJm

variable (C) in
/-- **Limit curve theorem** (Minguzzi, Theorem 2.14, pp. 28–29), for one closed cone structure:
`exists_tendsto_isCausalPath_or_of_antitone` for the constant sequence. -/
lemma exists_tendsto_isCausalPath_or [T2Space M] [SigmaCompactSpace M] (hC : C.IsClosedConeBundle)
    {c : ℕ → C(unitInterval, M)} (hc : ∀ n, C.IsCausalPath (c n)) {p q : M}
    (hp : Tendsto (fun n ↦ c n 0) atTop (𝓝 p)) (hq : Tendsto (fun n ↦ c n 1) atTop (𝓝 q))
    (hpq : p ≠ q) :
    (∃ (φ : ℕ → ℕ) (σ : ℕ → C(unitInterval, unitInterval)) (Γ : C(unitInterval, M)),
      StrictMono φ ∧ (∀ n, StrictMono (σ n) ∧ σ n 0 = 0 ∧ σ n 1 = 1) ∧
      C.IsCausalPath Γ ∧ Γ 0 = p ∧ Γ 1 = q ∧
      Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ)) ∨
    (∃ (φ : ℕ → ℕ) (σp : ℕ → C(Ici (0 : ℝ), unitInterval))
        (σq : ℕ → C(Iic (0 : ℝ), unitInterval)) (Γp : C(Ici (0 : ℝ), M)) (Γq : C(Iic (0 : ℝ), M)),
      StrictMono φ ∧
      (∀ n, Monotone (σp n) ∧ σp n ⟨0, mem_Ici.2 le_rfl⟩ = 0 ∧ Monotone (σq n) ∧
        σq n ⟨0, mem_Iic.2 le_rfl⟩ = 1) ∧
      C.IsCausalCurveOn (IciExtend Γp) (Ici 0) ∧ IsFutureInextendibleOn (IciExtend Γp) (Ici 0) ∧
      Γp ⟨0, mem_Ici.2 le_rfl⟩ = p ∧
      C.IsCausalCurveOn (IicExtend Γq) (Iic 0) ∧ IsPastInextendibleOn (IicExtend Γq) (Iic 0) ∧
      Γq ⟨0, mem_Iic.2 le_rfl⟩ = q ∧
      Tendsto (fun n ↦ (c (φ n)).comp (σp n)) atTop (𝓝 Γp) ∧
      Tendsto (fun n ↦ (c (φ n)).comp (σq n)) atTop (𝓝 Γq) ∧
      ∀ s t, (Γp s, Γq t) ∈ closure {x : M × M | C.CausalLE x.1 x.2}) := by
  rcases exists_tendsto_isCausalPath_or_of_antitone C (fun _ ↦ hC) (fun _ ↦ antitone_const)
    (fun _ ↦ iInf_const.symm) hc hp hq hpq with h | ⟨φ, σp, σq, Γp, Γq, h₁, h₂, h₃, h₄, h₅, h₆,
      h₇, h₈, h₉, h₁₀, h₁₁⟩
  · exact Or.inl h
  · exact Or.inr ⟨φ, σp, σq, Γp, Γq, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀,
      fun s t ↦ mem_iInter.1 (h₁₁ s t) 0⟩

end Manifold.ConeStructure
