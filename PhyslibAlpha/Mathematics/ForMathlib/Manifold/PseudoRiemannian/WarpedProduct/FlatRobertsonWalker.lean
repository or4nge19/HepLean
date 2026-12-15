/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.CauchySlice
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.RobertsonWalkerCone
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullConvergence
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Flat
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.TimeOrientation

/-!
# Spatially flat Robertson–Walker spacetimes

The warped product on an open time set and a real inner product space, with the
spacetime signature `dt² - a² δ`.

## i. Overview

The time axis and the fibre carry the negatives
of the Robertson–Walker base metric and the Euclidean metric respectively.

## ii. Key results

* `flatTimeOrientation` orients the product by increasing cosmic time.
* `nullConvergence_flat` derives null convergence from log concavity of the scale.
* `isCauchyHypersurface_flatSlice` uses completeness of the fibre and the conformal
  distance bound to obtain the Cauchy property without compactness of the fibre.

## iii. Table of contents

- A. Spatially flat Robertson–Walker spacetimes

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.CauchySlice`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullConvergence`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Flat`
-/

/-!
## A. Spatially flat Robertson–Walker spacetimes
-/

public section

open Set Filter TopologicalSpace Module PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.RobertsonWalker

attribute [local instance] tangentPseudoInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : Opens ℝ} {a : ℝ → ℝ}

local notation "Iₜ" => 𝓘(ℝ, ℝ)
local notation "Iᵥ" => 𝓘(ℝ, V)
local notation "Iₘ" => (ModelWithCorners.prod Iₜ Iᵥ)
local notation "T" => liftB Iₜ Iᵥ (F := V) (unitTime J)

section Metric

variable [FiniteDimensional ℝ V]

variable (V) in
/-- The spatially flat Robertson–Walker metric in the signature of the causal API. -/
@[expose] noncomputable def flatMetric
    (ha : ∀ t ∈ J, ContDiffAt ℝ 2 a t) (ha₀ : ∀ t ∈ J, 0 < a t) :
    PseudoRiemannianMetric Iₘ 2 (J × V) :=
  letI := (base J).toPseudoInnerProductSpace
  letI := negMetric Iₜ J
  letI := negMetric 𝓘(ℝ, V) V
  warpedMetric Iₜ 𝓘(ℝ, V) V (a ∘ Subtype.val) (contMDiff_scale ha) fun b ↦ ha₀ b b.2

/-- The two factors of `flatMetric` have metrics `dt²` and `-δ`. -/
lemma isWarpedProduct_flatMetric (ha : ∀ t ∈ J, ContDiffAt ℝ 2 a t)
    (ha₀ : ∀ t ∈ J, 0 < a t) :
    letI := (base J).toPseudoInnerProductSpace
    letI := negMetric Iₜ J
    letI := negMetric Iᵥ V
    letI := (flatMetric V ha ha₀).toPseudoInnerProductSpace
    IsWarpedProduct Iₜ Iᵥ V (a ∘ (Subtype.val : J → ℝ)) :=
  letI := (base J).toPseudoInnerProductSpace
  letI := negMetric Iₜ J
  letI := negMetric Iᵥ V
  isWarpedProduct_warpedMetric Iₜ Iᵥ V (a ∘ Subtype.val) (contMDiff_scale ha)
    fun b ↦ ha₀ b b.2

end Metric

/-- The positive time metric in the chart of the time set. -/
lemma inner_negBase (b : J) (u v : TangentSpace Iₜ b) :
    letI := (base J).toPseudoInnerProductSpace
    letI := negMetric Iₜ J
    pseudoInner ℝ u v = tangentSpaceCastModel Iₜ b u * tangentSpaceCastModel Iₜ b v := by
  let _ := (base J).toPseudoInnerProductSpace
  rw [pseudoInner_rescale, inner_base, timeForm_apply, neg_one_mul, neg_neg]

/-- The fibre metric in the canonical trivialization. -/
lemma inner_negFiber (p : V) (u v : TangentSpace Iᵥ p) :
    letI := negMetric Iᵥ V
    pseudoInner ℝ u v = -inner ℝ (NormedSpace.fromTangentSpace p u)
      (NormedSpace.fromTangentSpace p v) := by
  rw [pseudoInner_rescale, neg_one_mul]
  rfl

/-- Projection of a flat slice onto a nontrivial spatial vector space is surjective,
so the slice cannot be compact. -/
lemma not_isCompact_flatSlice [Nontrivial V] (t : J) :
    ¬ IsCompact {p : J × V | p.1 = t} := by
  have := NormedSpace.noncompactSpace ℝ V
  intro h
  apply noncompact_univ V
  exact (h.image continuous_snd).of_isClosed_subset isClosed_univ
    fun y _ ↦ ⟨(t, y), rfl, rfl⟩

variable [∀ x : J × V, PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) x)]
  (hW : letI := (base J).toPseudoInnerProductSpace
    letI := negMetric 𝓘(ℝ, ℝ) J
    letI := negMetric 𝓘(ℝ, V) V
    IsWarpedProduct 𝓘(ℝ, ℝ) 𝓘(ℝ, V) V (a ∘ (Subtype.val : J → ℝ)))
include hW

/-- The warping function is positive throughout the time set. -/
lemma flatScale_pos (t : ℝ) (ht : t ∈ J) : 0 < a t := by
  let _ := (base J).toPseudoInnerProductSpace
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  exact hW.pos ⟨t, ht⟩

/-- The square of the cosmic time field is one. -/
lemma inner_flatUnitTime (x : J × V) : pseudoInner ℝ (T x) (T x) = 1 := by
  let _ := (base J).toPseudoInnerProductSpace
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  rw [liftB_apply, hW.inner_inlT_inlT, inner_negBase, unitTime,
    ContinuousLinearEquiv.apply_symm_apply, one_mul]

/-- Cosmic time gives a global time orientation, also on disconnected open time sets. -/
@[expose] noncomputable def flatTimeOrientation : TimeOrientation Iₘ (J × V) :=
  TimeOrientation.ofField T (contMDiff_liftB (contMDiff_unitTime J)).continuous
    (fun x ↦ zero_lt_one.trans_eq (inner_flatUnitTime hW x).symm)

/-- The time direction gives the unique positive square in the signature. -/
lemma isLorentzian_flat [FiniteDimensional ℝ V] : IsLorentzian Iₘ (J × V) := by
  let _ := (base J).toPseudoInnerProductSpace
  have ht (b : J) : PseudoRiemannian.index Iₜ b = 1 := by
    have h := index_eq_finrank_of_neg_of_pos (E := TangentSpace Iₜ b)
      (N := ⊤) (P := ⊥) (by
        intro v _ hv
        rw [inner_base, timeForm_apply, neg_lt_zero, ← sq]
        exact sq_pos_of_ne_zero (by simpa using hv))
      (by simp) (by simp)
    rw [finrank_top] at h
    exact h.trans (finrank_self ℝ)
  have hV (p : V) : (letI := negMetric Iᵥ V; PseudoRiemannian.coindex Iᵥ p) = 0 := by
    rw [coindex_negMetric, index_vectorSpace, index_eq_zero_of_innerProductSpace]
  have hB := isLorentzian_negMetric_iff.mpr ht
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  exact hW.isLorentzian hV

/-- Membership in the future cone is tested against cosmic time. -/
lemma mem_flatCone_iff [IsLorentzian Iₘ (J × V)] {x : J × V} {v : TangentSpace Iₘ x} :
    v ∈ (flatTimeOrientation hW).coneStructure.cone x ↔ IsFutureCausal (T x) v :=
  TimeOrientation.mem_coneStructure_ofField_cone

section Ricci

omit hW in
/-- The second logarithmic derivative on the positive locus of a twice smooth scale. -/
lemma deriv_deriv_log_scale {t : ℝ} (ha : ContDiffAt ℝ 2 a t) (ha₀ : 0 < a t) :
    deriv (deriv (Real.log ∘ a)) t =
      (deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2 := by
  have he : deriv (Real.log ∘ a) =ᶠ[𝓝 t] fun u ↦ deriv a u / a u := by
    filter_upwards [ha.eventually (by decide), ha.continuousAt.eventually (lt_mem_nhds ha₀)]
      with u hu hu₀ using deriv.log (hu.differentiableAt (by decide)) (ne_of_gt hu₀)
  have hd := (ha.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [he.deriv_eq, deriv_fun_div hd (ha.differentiableAt (by decide)) ha₀.ne', ← sq]

variable [FiniteDimensional ℝ V]
  [IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 2 (ℝ × V)
    (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) : J × V → Type _)]

/-- On a null vector the two Ricci blocks combine to
`-(dim V - 1) (log a)'' dt(v)²`, including at the zero vector. -/
lemma ricci_flat_null (ha : ∀ t ∈ J, ContDiffAt ℝ 2 a t) (x : J × V)
    (v : TangentSpace Iₘ x) (hv : pseudoInner ℝ v v = 0) :
    (pseudoLeviCivitaConnection Iₘ (J × V)).ricci x v v =
      (finrank ℝ V - 1 : ℝ) * -deriv (deriv (Real.log ∘ a)) x.1 *
        (tangentSpaceCastModel Iₜ x.1 (mfderiv Iₘ Iₜ Prod.fst x v)) ^ 2 := by
  let _ := (base J).toPseudoInnerProductSpace
  have hB := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection Iₜ (M := J)
  have he := hessian_unitTime J (inner_base J) hB x.1 (ha x.1 x.1.2)
  have hB' := (isPseudoLeviCivitaConnection_negMetric_iff _).mpr hB
  have hF := (isPseudoLeviCivitaConnection_negMetric_iff _).mpr
    (isPseudoLeviCivitaConnection_trivialTangent (V := V))
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  have hD := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection Iₘ (M := J × V)
  have hf := contMDiff_scale ha x.1
  have hu : pseudoInner ℝ (unitTime J x.1) (unitTime J x.1) = 1 := by
    rw [inner_negBase, unitTime, ContinuousLinearEquiv.apply_symm_apply, one_mul]
  have hu₀ : unitTime J x.1 ≠ 0 := by
    intro hz
    rw [hz, pseudoInner_zero_left] at hu
    exact zero_ne_one hu
  have ha₀ := flatScale_pos hW x.1 x.1.2
  have hV := (trivialTangent ℝ V).ricci_eq_zero_of_curvatureTensor_eq_zero
    (curvatureTensor_trivialTangent x.2)
  have hn := (hW.inner_eq x v v).symm.trans hv
  rw [inner_negBase] at hn
  rw [hW.ricci_apply_eq hD hB' hF hf, ricci_eq_zero_of_finrank_eq_one (finrank_self ℝ),
    hV, hW.inner_inrT_inrT, eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hn),
    ← hB'.divergence_gradient_eq_laplacian hf.mdifferentiableAt_gradient,
    hB'.isPseudoMetricCompatible.divergence_gradient_eq_of_finrank_eq_one
      (finrank_self ℝ) hf hu₀, inner_gradient_self_of_finrank_eq_one (finrank_self ℝ) _ hu₀,
    hessian_trivial_eq_smul_pseudoInnerSL_of_finrank_eq_one (finrank_self ℝ) hu₀,
    he, hu, mvfderiv_unitTime, deriv_deriv_log_scale (ha x.1 x.1.2) ha₀]
  simp only [zero_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  rw [pseudoInnerSL_apply, pseudoInnerSL_apply, hu, inner_negBase]
  field_simp
  ring

/-- Log concavity gives the null convergence condition on the whole product. -/
lemma nullConvergence_flat (ha : ∀ t ∈ J, ContDiffAt ℝ 2 a t)
    (hlog : ∀ t ∈ J, deriv (deriv (Real.log ∘ a)) t ≤ 0) : NullConvergence Iₘ (J × V) := by
  intro x v hv
  rcases subsingleton_or_nontrivial V with h | h
  · have hdim : finrank ℝ (ℝ × V) = 1 := by
      simp [finrank_prod, finrank_zero_of_subsingleton]
    rw [ricci_eq_zero_of_finrank_eq_one hdim]
    simp
  rw [ricci_flat_null hW ha x v hv]
  have hn : (1 : ℝ) ≤ finrank ℝ V := by exact_mod_cast finrank_pos (R := ℝ) (M := V)
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hn)
    (neg_nonneg.mpr (hlog x.1 x.1.2))) (sq_nonneg _)

end Ricci

section Causal

variable {η : ℝ → ℝ} (hη : ∀ b : J, HasDerivAt η (a b)⁻¹ b)
  (hηC : ContMDiff Iₜ 𝓘(ℝ) 1 (η ∘ (Subtype.val : J → ℝ)))
  {C : Manifold.ConeStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) (J × V)}
  (hC : ∀ x, ∀ v ∈ C.cone x, IsFutureCausal (liftB 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (unitTime J) x) v)

include hη hηC hC in
/-- Spatial displacement along the causal relation is bounded by the elapsed conformal
time. This holds for any subcone of the future causal cones. -/
lemma dist_le_of_causalLE_flat {p q : J × V} (hpq : C.CausalLE p q) :
    dist p.2 q.2 ≤ η q.1 - η p.1 := by
  let _ := (base J).toPseudoInnerProductSpace
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  obtain ⟨L, hL, he⟩ := exists_dual_vector'' ℝ (p.2 - q.2)
  have hF (y : V) (w : TangentSpace Iᵥ y) : pseudoInner ℝ w w ≤ 0 := by
    rw [inner_negFiber, neg_nonpos]
    exact real_inner_self_nonneg
  have hdL (y : V) (w : TangentSpace Iᵥ y) :
      mvfderiv Iᵥ L y w ^ 2 ≤ -pseudoInner ℝ w w := by
    rw [mvfderiv_eq_fderiv, L.fderiv, ContinuousLinearMap.comp_apply, inner_negFiber,
      neg_neg, real_inner_self_eq_norm_sq, ← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((L.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)) _
  have hdτ (b : J) (v : TangentSpace Iₜ b) (hv : IsFutureCausal (unitTime J b) v) :
      0 ≤ mvfderiv Iₜ (η ∘ Subtype.val) b v ∧
        pseudoInner ℝ v v ≤ a b ^ 2 * mvfderiv Iₜ (η ∘ Subtype.val) b v ^ 2 := by
    have ht := hv.2
    rw [inner_negBase, unitTime, ContinuousLinearEquiv.apply_symm_apply, mul_one] at ht
    have ha₀ := flatScale_pos hW b b.2
    rw [Opens.mvfderiv_comp_val, (hη b).hasFDerivAt.fderiv, inner_negBase]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact ⟨by positivity, le_of_eq (by field_simp)⟩
  have h := hW.causalLE_le (TB := unitTime J) hηC L.contMDiff hF hdL hdτ hC hpq
  have he' : L (p.2 - q.2) = ‖p.2 - q.2‖ := he
  rw [dist_eq_norm, ← he', map_sub]
  simp only [Function.comp_apply] at h
  linarith

omit hW in
/-- In a product with complete metric fibre, a conformal distance bound forces every
inextendible causal curve to cross each time slice exactly once. -/
lemma forall_existsUnique_slice_of_dist_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [MetricSpace X] [CompleteSpace X] [ChartedSpace H X]
    {D : Manifold.ConeStructure (ModelWithCorners.prod Iₜ I) (J × X)}
    (hJ : Convex ℝ (J : Set ℝ)) (hm : StrictMonoOn η (J : Set ℝ))
    (hc : ContinuousOn η J)
    (hd : ∀ {p q : J × X}, D.CausalLE p q → dist p.2 q.2 ≤ η q.1 - η p.1)
    (t : J) (γ : ℝ → J × X) (s : Set ℝ) (hγ : D.IsCausalCurveOn γ s)
    (hp : IsPastInextendibleOn γ s) (hf : IsFutureInextendibleOn γ s) :
    ∃! u, u ∈ s ∧ γ u ∈ {p : J × X | p.1 = t} := by
  have hle {p q : J × X} (h : D.CausalLE p q) : p.1 ≤ q.1 :=
    (hm.le_iff_le p.1.2 q.1.2).mp (sub_nonneg.mp (dist_nonneg.trans (hd h)))
  have heq {p q : J × X} (h : D.CausalLE p q) (e : p.1 = q.1) : p = q := by
    have h' := hd h
    rw [e, sub_self] at h'
    exact Prod.ext e (dist_le_zero.mp h')
  have hD : D.IsCausal := D.isCausal_iff_antisymm.mpr fun _ _ h h' ↦
    heq h ((hle h).antisymm (hle h'))
  have hS : D.IsAcausal {p : J × X | p.1 = t} := by
    intro p hp' q hq h
    have e := heq h.causalLE ((mem_ofPred_eq ▸ hp').trans (mem_ofPred_eq ▸ hq).symm)
    exact hD p (e.symm ▸ h)
  refine hS.existsUnique hγ ?_
  obtain ⟨u₀, hu₀⟩ := IsFutureInextendibleIn.nonempty hf ⟨γ 0, trivial⟩
  have : Nonempty s := ⟨⟨u₀, hu₀⟩⟩
  let τ : s → ℝ := fun u ↦ (γ u).1
  have hτ : Monotone τ := fun u v huv ↦ hle (hγ.causalLE_of_le u.2 v.2 huv)
  have hend (l : Filter s) [l.NeBot] (b : ℝ) (hb : b ∈ J) (hl : Tendsto τ l (𝓝 b)) :
      ∃ y : J × X, Tendsto (fun u : s ↦ γ u) l (𝓝 y) := by
    have hηl : Tendsto (fun u : s ↦ η (τ u)) l (𝓝 (η b)) :=
      (hc.continuousAt (J.isOpen.mem_nhds hb)).tendsto.comp hl
    have hxy (u v : s) (huv : u ≤ v) :
        dist (γ u).2 (γ v).2 ≤ η (τ v) - η (τ u) :=
      hd (hγ.causalLE_of_le u.2 v.2 huv)
    have hcy : Cauchy (map (fun u : s ↦ (γ u).2) l) := by
      refine Metric.cauchy_iff.mpr ⟨map_neBot, fun ε hε ↦ ?_⟩
      have hN := Metric.tendsto_nhds.mp hηl (ε / 2) (half_pos hε)
      refine ⟨_, image_mem_map hN, ?_⟩
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      simp only [mem_ofPred_eq, Real.dist_eq, abs_lt] at hu hv
      rcases le_total u v with h | h
      · exact (hxy u v h).trans_lt (by linarith)
      · rw [dist_comm]
        exact (hxy v u h).trans_lt (by linarith)
    obtain ⟨y, hy⟩ := CompleteSpace.complete hcy
    exact ⟨(⟨b, hb⟩, y), (tendsto_subtype_rng.2 hl).prodMk_nhds hy⟩
  have hleft : ∃ u ∈ s, (γ u).1 ≤ t := by
    by_contra! h
    have hb : BddBelow (range τ) := ⟨t, by rintro _ ⟨u, rfl⟩; exact (h u u.2).le⟩
    have hi : iInf τ ∈ J := hJ.ordConnected.out t.2 (γ u₀).1.2
      ⟨le_ciInf fun u ↦ (h u u.2).le, ciInf_le hb ⟨u₀, hu₀⟩⟩
    obtain ⟨y, hy⟩ := hend atBot _ hi (tendsto_atBot_ciInf hτ hb)
    exact hp y trivial hy
  have hright : ∃ u ∈ s, t ≤ (γ u).1 := by
    by_contra! h
    have hb : BddAbove (range τ) := ⟨t, by rintro _ ⟨u, rfl⟩; exact (h u u.2).le⟩
    have hi : iSup τ ∈ J := hJ.ordConnected.out (γ u₀).1.2 t.2
      ⟨le_ciSup hb ⟨u₀, hu₀⟩, ciSup_le fun u ↦ (h u u.2).le⟩
    obtain ⟨y, hy⟩ := hend atTop _ hi (tendsto_atTop_ciSup hτ hb)
    exact hf y trivial hy
  obtain ⟨u, hu, hut⟩ := hleft
  obtain ⟨v, hv, htv⟩ := hright
  have hcont : ContinuousOn (fun z ↦ ((γ z).1 : ℝ)) (uIcc u v) :=
    (continuous_subtype_val.comp continuous_fst).comp_continuousOn
      (hγ.continuousOn.mono (hγ.ordConnected.uIcc_subset hu hv))
  obtain ⟨z, hz, hzt⟩ := intermediate_value_uIcc hcont
    (mem_uIcc.2 (Or.inl ⟨Subtype.coe_le_coe.2 hut, Subtype.coe_le_coe.2 htv⟩))
  exact ⟨z, hγ.ordConnected.uIcc_subset hu hv hz, Subtype.ext hzt⟩

/-- Each slice of a spatially flat Robertson–Walker product with complete fibre is
a Cauchy hypersurface. Only continuity of the positive scale is needed. -/
lemma isCauchyHypersurface_flatSlice [CompleteSpace V] [IsLorentzian Iₘ (J × V)]
    (hJ : Convex ℝ (J : Set ℝ)) (ha : ContinuousOn a J) (t : J) :
    (flatTimeOrientation hW).coneStructure.IsCauchyHypersurface {p : J × V | p.1 = t} := by
  let χ : ℝ → ℝ := fun u ↦ ∫ z in (t : ℝ)..u, (a z)⁻¹
  have hχ (b : J) : HasDerivAt χ (a b)⁻¹ b :=
    hasDerivAt_conformalAngle hJ ha (flatScale_pos hW) t.2 b.2
  have hχC : ContDiffOn ℝ (0 + 1) χ J := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen J.isOpen).mpr ⟨fun u hu ↦
      (hχ ⟨u, hu⟩).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (ha.inv₀ fun u hu ↦ (flatScale_pos hW u hu).ne').congr
      fun u hu ↦ (hχ ⟨u, hu⟩).deriv
  rw [zero_add] at hχC
  have hχM := contMDiff_scale (J := J) (a := χ) (n := 1)
    (fun u hu ↦ hχC.contDiffAt (J.isOpen.mem_nhds hu))
  have hm := strictMonoOn_conformalParameter (f := a ∘ (Subtype.val : J → ℝ))
    (fun b ↦ flatScale_pos hW b b.2) hχ hJ
  exact Manifold.ConeStructure.isCauchyHypersurface_of_forall_existsUnique
    (forall_existsUnique_slice_of_dist_le hJ hm hχC.continuousOn
      (dist_le_of_causalLE_flat hW hχ hχM (fun _ _ hv ↦ (mem_flatCone_iff hW).mp hv)) t)

end Causal

end PseudoRiemannian.RobertsonWalker
