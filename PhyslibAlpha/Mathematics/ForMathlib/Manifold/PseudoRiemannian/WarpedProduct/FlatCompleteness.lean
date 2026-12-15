/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module


public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.SliceConvergence
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.IndexForm
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Velocity
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.GeodesicEscape

/-!
# Geodesic completeness for a spatially flat Robertson–Walker metric

Along an affinely parametrized geodesic the squared spatial momentum is
`a⁴ ‖x'‖²`.

## i. Overview

A positive lower bound for the scale bounds both component speeds
on the maximal interval. A finite endpoint would give limits for the two
components, contradicting maximality.

## ii. Key results

* `flat_speed_eq`
* `exists_flat_first_integrals`
* `flat_uniformContinuousOn`
* `geodesicDomain_eq_univ_flat`

## iii. Table of contents

- A. Geodesic completeness for a spatially flat Robertson–Walker metric

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.SliceConvergence`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.IndexForm`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Velocity`
-/

/-!
## A. Geodesic completeness for a spatially flat Robertson–Walker metric
-/

public section

open Set Filter TopologicalSpace Module PseudoInnerProductSpace CovariantDerivative Bundle
open scoped Manifold ContDiff Topology NNReal

namespace PseudoRiemannian.RobertsonWalker

attribute [local instance] tangentPseudoInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : Opens ℝ} {a : ℝ → ℝ}

local notation "Iₜ" => 𝓘(ℝ, ℝ)
local notation "Iᵥ" => 𝓘(ℝ, V)
local notation "Iₘ" => (ModelWithCorners.prod Iₜ Iᵥ)
local notation "T" => liftB Iₜ Iᵥ (F := V) (unitTime J)
local notation "D" => pseudoLeviCivitaConnection Iₘ (J × V)

variable [∀ x : J × V, PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) x)]
  (hW : letI := (base J).toPseudoInnerProductSpace
    letI := negMetric 𝓘(ℝ, ℝ) J
    letI := negMetric 𝓘(ℝ, V) V
    IsWarpedProduct 𝓘(ℝ, ℝ) 𝓘(ℝ, V) V (a ∘ (Subtype.val : J → ℝ)))
  {γ : ℝ → J × V} {s : Set ℝ}
include hW

local notation "τ" => (fun t ↦ (Subtype.val (Prod.fst (γ t)) : ℝ))
local notation "σ" => (Prod.snd ∘ γ)

/-- Cosmic speed is the pairing with the time field. The energy is the
difference of the squared cosmic and physical spatial speeds. -/
lemma flat_speed_eq {t : ℝ} (hc : MDifferentiableAt 𝓘(ℝ) Iₘ γ t) :
    let v : TangentSpace Iₘ (γ t) := (velocity Iₘ γ t).2
    pseudoInner ℝ (T (γ t)) v = deriv τ t ∧
      pseudoInner ℝ v v = deriv τ t ^ 2 - a (τ t) ^ 2 * ‖deriv σ t‖ ^ 2 := by
  let _ := (base J).toPseudoInnerProductSpace
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  have ht : DifferentiableAt ℝ τ t :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_subtypeVal_comp_iff J (Prod.fst ∘ γ) t).mpr
        (mdifferentiableAt_fst.comp t hc))
  have he := velocity_eq_smul_unitTime («τ» := Prod.fst ∘ γ) ht.hasDerivAt
  let y : TangentSpace Iᵥ (γ t).2 := (velocity Iᵥ σ t).2
  have hv : y = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t).2).symm (deriv σ t) := by
    unfold y
    rw [velocity_model_space]
    rfl
  let w : TangentSpace Iₘ (γ t) := (velocity Iₘ γ t).2
  have hw : w = inlT Iₜ Iᵥ (γ t) (deriv τ t • unitTime J (γ t).1) +
      inrT Iₜ Iᵥ (γ t) y :=
    (velocity_prod hc).trans (congrArg (fun z ↦ inlT Iₜ Iᵥ (γ t) z +
      inrT Iₜ Iᵥ (γ t) y) he)
  constructor
  · refine (congrArg (pseudoInner ℝ (T (γ t))) hw).trans ?_
    rw [liftB_apply, pseudoInner_add_right, hW.inner_inlT_inrT, add_zero,
      hW.inner_inlT_inlT, pseudoInner_smul_right, inner_negBase,
      unitTime, ContinuousLinearEquiv.apply_symm_apply, one_mul, mul_one]
  · refine (congrArg (fun z ↦ pseudoInner ℝ z z) hw).trans ?_
    rw [hW.inner_inlT_add_inrT, real_pseudoInner_smul_left, pseudoInner_smul_right,
      inner_negBase, unitTime, ContinuousLinearEquiv.apply_symm_apply, one_mul, mul_one,
      inner_negFiber, hv, ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq,
      mul_neg, ← sq, ← sub_eq_add_neg]
    rfl

variable [FiniteDimensional ℝ V]
  [IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 1 (ℝ × V)
    (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) : J × V → Type _)]

/-- The covariant derivative of cosmic time translation is the spatial
projection times the logarithmic derivative of the scale. -/
lemma cov_time_eq_spatial {x : J × V} (ha : DifferentiableAt ℝ a x.1)
    (v : TangentSpace Iₘ x) :
    D T x v = (deriv a x.1 / a x.1) • (v - pseudoInner ℝ (T x) v • T x) := by
  let _ := (base J).toPseudoInnerProductSpace
  have hB := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection Iₜ (M := J)
  have he := cov_unitTime (inner_base J) hB.isPseudoMetricCompatible x.1
  have hB' := (isPseudoLeviCivitaConnection_negMetric_iff _).mpr hB
  have hF := (isPseudoLeviCivitaConnection_negMetric_iff _).mpr
    (isPseudoLeviCivitaConnection_trivialTangent (V := V))
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  have hD := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection Iₘ (M := J × V)
  have hf : MDiffAt (a ∘ (Subtype.val : J → ℝ)) x.1 :=
    ha.mdifferentiableAt.comp _ ((contMDiff_subtype_val (n := 1) x.1).mdifferentiableAt one_ne_zero)
  have hT : MDiffAt (T% (unitTime J)) x.1 :=
    (contMDiff_unitTime J x.1).mdifferentiableAt (by simp)
  have hz (u : TangentSpace Iₜ x.1) :
      pseudoInner ℝ (unitTime J x.1) u • unitTime J x.1 = u := by
    apply (tangentSpaceCastModel Iₜ x.1).injective
    rw [map_smul, inner_negBase, unitTime, ContinuousLinearEquiv.apply_symm_apply,
      one_mul, smul_eq_mul, mul_one]
  rw [← inlT_add_inrT x v, map_add, hW.cov_liftB_inlT hD hB' hF hf hT,
    hW.cov_liftB_inrT hD hB' hF hf hT, he, zero_apply, map_zero,
    zero_add, mvfderiv_unitTime, liftB_apply, pseudoInner_add_right,
    hW.inner_inlT_inrT, add_zero, hW.inner_inlT_inlT, ← map_smul (inlT Iₜ Iᵥ x),
    hz, add_sub_cancel_left]
  rfl


/-- First integrals of all geodesics on an open interval. The constants
are the signed energy and the squared comoving momentum. -/
lemma exists_flat_first_integrals (ha : ∀ t ∈ J, DifferentiableAt ℝ a t)
    (hs : IsOpen s) (hsc : s.OrdConnected) (hg : (D).IsGeodesicOn γ s) :
    ∃ e p : ℝ, ∀ t ∈ s,
      deriv τ t ^ 2 - a (τ t) ^ 2 * ‖deriv σ t‖ ^ 2 = e ∧
        a (τ t) ^ 2 * (deriv τ t ^ 2 - e) = p := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, h₀⟩
  · exact ⟨0, 0, fun _ ht ↦ False.elim ht⟩
  let v : ∀ t, TangentSpace Iₘ (γ t) := fun t ↦ (velocityWithin Iₘ γ s t).2
  let e := pseudoInner ℝ (v t₀) (v t₀)
  let u := fun t ↦ pseudoInner ℝ (T (γ t)) (v t)
  let f := fun t ↦ a (τ t) ^ 2 * (u t ^ 2 - e)
  have hm := (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    Iₘ (M := J × V)).isPseudoMetricCompatible
  have hp := hg.isParallelOn_velocityWithin
  have he (t) (ht : t ∈ s) : pseudoInner ℝ (v t) (v t) = e :=
    hm.inner_eq_of_isParallelOn hsc hp hp h₀ ht
  have hc (t) (ht : t ∈ s) := (hg.mdifferentiableWithinAt ht).mdifferentiableAt
    (hs.mem_nhds ht)
  have hd (t) (ht : t ∈ s) : DifferentiableAt ℝ τ t :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_subtypeVal_comp_iff J (Prod.fst ∘ γ) t).mpr
        (mdifferentiableAt_fst.comp t (hc t ht)))
  have hu (t) (ht : t ∈ s) : u t = deriv τ t ∧
      e = deriv τ t ^ 2 - a (τ t) ^ 2 * ‖deriv σ t‖ ^ 2 := by
    have hw := flat_speed_eq hW (hc t ht)
    rw [← velocityWithin_of_mem_nhds (hs.mem_nhds ht)] at hw
    exact ⟨hw.1, (he t ht).symm.trans hw.2⟩
  have hf (t) (ht : t ∈ s) : HasDerivAt f 0 t := by
    have hT : MDiffAt (T% T) (γ t) :=
      (contMDiff_liftB (contMDiff_unitTime J) (γ t)).mdifferentiableAt (by simp)
    have hX := (hT.comp t (hc t ht)).mdifferentiableWithinAt (s := s)
    have hdu : DifferentiableWithinAt ℝ u s t :=
      mdifferentiableWithinAt_iff_differentiableWithinAt.mp
        (hX.pseudoInner_bundle (hp.1 t ht))
    have hcov : (D).covDerivWithin γ s (fun z ↦ T (γ z)) t = D T (γ t) (v t) := by
      unfold covDerivWithin
      rw [(D).pullbackWithin_comp (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
        (hs.uniqueDiffOn _ ht)) (hg.mdifferentiableWithinAt ht) hT]
      rfl
    have hdu' : derivWithin u s t = (deriv a (τ t) / a (τ t)) * (e - u t ^ 2) := by
      have hh := hm.derivWithin_inner_covDerivWithin («σ» := fun z ↦ T (γ z)) («τ» := v)
        (hs.uniqueDiffOn _ ht) hX (hp.1 t ht)
      rw [hcov, hp.2 t ht, pseudoInner_zero_right, add_zero,
        cov_time_eq_spatial hW (ha _ (γ t).1.2), real_pseudoInner_smul_left,
        pseudoInner_sub_left, he t ht, real_pseudoInner_smul_left, ← sq] at hh
      exact hh
    have hu' := hdu.hasDerivWithinAt.hasDerivAt (hs.mem_nhds ht)
    rw [hdu'] at hu'
    have h₁ := (ha (τ t) (γ t).1.2).hasDerivAt.comp (h := τ) t (hd t ht).hasDerivAt
    refine ((h₁.fun_pow 2).mul ((hu'.fun_pow 2).sub_const e)).congr_deriv ?_
    have hn : a (τ t) ≠ 0 := (flatScale_pos hW _ (γ t).1.2).ne'
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, ← (hu t ht).1]
    field_simp
    ring
  refine ⟨e, f t₀, fun t ht ↦ ⟨(hu t ht).2.symm, ?_⟩⟩
  rw [← (hu t ht).1]
  exact hs.is_const_of_deriv_eq_zero (f := f) hsc.isPreconnected
    (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hf z hz).deriv) ht h₀


/-- A uniform positive lower bound for the scale controls the two component
speeds, for spacelike as well as causal geodesics. -/
lemma flat_uniformContinuousOn (ha : ∀ t ∈ J, DifferentiableAt ℝ a t)
    {c : ℝ} (hc : 0 < c) (hl : ∀ t ∈ J, c ≤ a t)
    (hs : IsOpen s) (hsc : s.OrdConnected) (hg : (D).IsGeodesicOn γ s) :
    UniformContinuousOn τ s ∧ UniformContinuousOn σ s := by
  obtain ⟨e, p, h⟩ := exists_flat_first_integrals hW ha hs hsc hg
  have hb (t) (ht : t ∈ s) :
      ‖deriv τ t‖ ^ 2 ≤ e + p / c ^ 2 ∧ ‖deriv σ t‖ ^ 2 ≤ p / c ^ 2 / c ^ 2 := by
    obtain ⟨he, hp⟩ := h t ht
    have h₁ := pow_le_pow_left₀ hc.le (hl _ (γ t).1.2) 2
    have h₂ : deriv τ t ^ 2 - e = a (τ t) ^ 2 * ‖deriv σ t‖ ^ 2 := by linarith
    have h₃ : deriv τ t ^ 2 - e ≤ p / c ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hc), ← hp, mul_comm]
      exact mul_le_mul_of_nonneg_right h₁ (h₂.symm ▸ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [Real.norm_eq_abs, sq_abs]
    refine ⟨by linarith, (le_div_iff₀ (sq_pos_of_pos hc)).mpr ?_⟩
    rw [h₂] at h₃
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans h₃
  have hc' (t) (ht : t ∈ s) := (hg.mdifferentiableWithinAt ht).mdifferentiableAt
    (hs.mem_nhds ht)
  constructor
  · apply LipschitzOnWith.uniformContinuousOn (K := ⟨_, Real.sqrt_nonneg (e + p / c ^ 2)⟩)
    apply hsc.convex.lipschitzOnWith_of_nnNorm_deriv_le
    · exact fun t ht ↦ mdifferentiableAt_iff_differentiableAt.mp
        ((mdifferentiableAt_subtypeVal_comp_iff J (Prod.fst ∘ γ) t).mpr
          (mdifferentiableAt_fst.comp t (hc' t ht)))
    · exact fun t ht ↦ NNReal.coe_le_coe.mp (Real.le_sqrt_of_sq_le (hb t ht).1)
  · apply LipschitzOnWith.uniformContinuousOn (K := ⟨_, Real.sqrt_nonneg (p / c ^ 2 / c ^ 2)⟩)
    apply hsc.convex.lipschitzOnWith_of_nnNorm_deriv_le
    · exact fun t ht ↦ mdifferentiableAt_iff_differentiableAt.mp
        (mdifferentiableAt_snd.comp t (hc' t ht))
    · exact fun t ht ↦ NNReal.coe_le_coe.mp (Real.le_sqrt_of_sq_le (hb t ht).2)

variable [IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 2 (ℝ × V)
    (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) : J × V → Type _)]

/-- With cosmic time on the whole line and the scale bounded away from zero,
every affine geodesic extends to all real parameters. -/
lemma geodesicDomain_eq_univ_flat (hJ : (J : Set ℝ) = univ)
    (ha : ∀ t ∈ J, DifferentiableAt ℝ a t) {c : ℝ} (hc : 0 < c)
    (hl : ∀ t ∈ J, c ≤ a t) (v : TangentBundle Iₘ (J × V)) :
    (D).geodesicDomain v = univ := by
  have hall (z : TangentBundle Iₘ (J × V)) : (1 : ℝ) ∈ (D).geodesicDomain z := by
    by_contra hn
    obtain ⟨b, hb, he, -⟩ := (D).exists_geodesicDomain_endpoint_of_notMem zero_lt_one hn
    let s := (D).geodesicDomain z
    let γ := (D).maximalGeodesic z
    have hs : IsOpen s := (D).isOpen_geodesicDomain z
    have h₀ : (0 : ℝ) ∈ s := (D).zero_mem_geodesicDomain z
    have hnt : s.Nontrivial := by
      obtain ⟨u, h, h'⟩ := exists_between hb.1
      have hu : u ∈ s ∩ Ici 0 := he.symm ▸ mem_Ico.mpr ⟨h.le, h'⟩
      exact ⟨0, h₀, u, hu.1, h.ne⟩
    have hg : (D).IsGeodesicOn γ s := ((D).isGeodesicOn_maximalGeodesic z hnt).1
    obtain ⟨ht, hx⟩ := flat_uniformContinuousOn hW ha hc hl hs
      ((D).ordConnected_geodesicDomain z) hg
    have hm : s ∈ 𝓝[<] b := mem_of_superset (Ico_mem_nhdsLT hb.1)
      (by rw [← he]; exact inter_subset_left)
    have hC : Cauchy (𝓝[<] b) := cauchy_nhds.mono nhdsWithin_le_nhds
    have hL := le_principal_iff.mpr hm
    obtain ⟨t, ht'⟩ := CompleteSpace.complete (hC.map_of_le ht hL)
    obtain ⟨x, hx'⟩ := CompleteSpace.complete (hC.map_of_le hx hL)
    have htm : t ∈ (J : Set ℝ) := by rw [hJ]; exact mem_univ _
    let y : J × V := (⟨t, htm⟩, x)
    have htime : Tendsto (Prod.fst ∘ γ) (𝓝[<] b) (𝓝 y.1) := tendsto_subtype_rng.2 ht'
    have hspace : Tendsto (Prod.snd ∘ γ) (𝓝[<] b) (𝓝 y.2) := hx'
    have hym : Tendsto γ (𝓝[<] b) (𝓝 y) := htime.prodMk_nhds hspace
    have hmem : b ∈ s := (D).mem_geodesicDomain_of_tendsto_nhdsLT
      BoundarylessManifold.isInteriorPoint hm hym
    have hb' : b ∈ s ∩ Ici 0 := ⟨hmem, hb.1.le⟩
    rw [he] at hb'
    exact lt_irrefl _ hb'.2
  refine eq_univ_of_forall fun t ↦ ?_
  simpa using ((D).mem_geodesicDomain_smul (v := v) (a := t)).mp (hall _)

end PseudoRiemannian.RobertsonWalker
