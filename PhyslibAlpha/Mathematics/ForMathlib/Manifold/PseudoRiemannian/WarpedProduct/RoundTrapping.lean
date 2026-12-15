/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.FlatRobertsonWalker
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Penrose

/-!
# Round trapped surfaces in flat Robertson–Walker products

On a sphere of comoving radius `r` let `T` be cosmic time translation and `R` the
spatial position field.

## i. Overview

Both are normal. In tangential directions their covariant
derivatives act by `a'/a` and `1`. The two future null directions are represented
by `a r T ± R`, with expansions `m (r a' ± 1)` for a sphere of dimension `m`.

## ii. Key results

* `isFutureNullNormal_flatSphere_iff` describes all the future null normals.
* `nullExpansion_flatSphere` computes the expansion on the whole normal plane.
* `mem_normalizedFutureNullNormals_flatSphere` rescales each ray to expansion `-m`.
* `isClosedFutureTrappedSurface_flatSphere_iff` gives the strict threshold,
  including the failure of trapping at equality.
* `not_isFutureNullComplete_flatMetric` applies Penrose to a log-concave scale
  contracting at one time.

## iii. Table of contents

- A. Round trapped surfaces in flat Robertson–Walker products

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Penrose`
-/

/-!
## A. Round trapped surfaces in flat Robertson–Walker products
-/

public section

open Set TopologicalSpace Module PseudoInnerProductSpace CovariantDerivative Bundle
open scoped Manifold ContDiff

namespace PseudoRiemannian

namespace RobertsonWalker

attribute [local instance] tangentPseudoInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : Opens ℝ} {a : ℝ → ℝ}

local notation "Iₜ" => 𝓘(ℝ, ℝ)
local notation "Iᵥ" => 𝓘(ℝ, V)
local notation "Iₘ" => (ModelWithCorners.prod Iₜ Iᵥ)
local notation "T" => liftB Iₜ Iᵥ (F := V) (unitTime J)

section Spheres

local notation "P" =>
  (fun y : V ↦ ContinuousLinearEquiv.symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) y) y)
local notation "R" => liftF Iₜ Iᵥ (B := J) P
local notation "S" => Metric.sphere (0 : V) 1
variable {m : ℕ} [Fact (finrank ℝ V = m + 1)] {r : ℝ} {t : J}

/-- The round sphere of comoving radius `r` in the slice at time `t`. -/
noncomputable abbrev flatSphere (t : J) (r : ℝ) (p : Metric.sphere (0 : V) 1) :
    J × V := (t, r • (p : V))

local notation "φ" => (fun y : S ↦ r • (y : V))
local notation "ι" => (flatSphere (V := V) t r)

/-- The differential is vertical and agrees there with the scaled sphere differential. -/
lemma mfderiv_flatSphere (p : S) (u : TangentSpace (𝓡 m) p) :
    mfderiv (𝓡 m) Iₘ ι p u = inrT Iₜ Iᵥ (ι p) (mfderiv (𝓡 m) Iᵥ φ p u) := by
  have he : ι = (fun x : V ↦ (t, x)) ∘ φ := rfl
  have hd : MDifferentiableAt Iᵥ Iₘ (fun x : V ↦ (t, x)) (φ p) :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hφ : MDifferentiableAt (𝓡 m) Iᵥ φ p :=
    ((r • ContinuousLinearMap.id ℝ V).contMDiff.comp
      (contMDiff_coe_sphere (m := 1)) p).mdifferentiableAt one_ne_zero
  rw [he, mfderiv_comp p hd hφ,
    ContinuousLinearMap.comp_apply, mfderiv_prodMk_right_eq_inrT (IB := Iₜ) (IF := Iᵥ) (t, φ p)]
  rfl

variable [∀ x : J × V, PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) x)]
  (hW : letI := (base J).toPseudoInnerProductSpace
    letI := negMetric 𝓘(ℝ, ℝ) J
    letI := negMetric 𝓘(ℝ, V) V
    IsWarpedProduct 𝓘(ℝ, ℝ) 𝓘(ℝ, V) V (a ∘ (Subtype.val : J → ℝ)))
include hW

/-- Every nonzero radius gives a smooth spacelike immersion. -/
lemma isSpacelikeImmersion_flatSphere (t : J) (hr : r ≠ 0) :
    IsSpacelikeImmersion (𝓡 m) Iₘ ∞ (flatSphere (V := V) t r) := by
  have hQ := isQuadricImmersion_smul_coe_sphere (V := V) (n := m) hr
  refine isSpacelikeImmersion_iff.mpr ⟨contMDiff_const.prodMk hQ.contMDiff, ?_⟩
  intro p u hu
  have hne : mvfderiv (𝓡 m) φ p u ≠ 0 := fun h ↦ hu (hQ.injective p (h.trans (map_zero _).symm))
  let _ := (base J).toPseudoInnerProductSpace
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  rw [mfderiv_flatSphere, hW.inner_inrT_inrT, inner_negFiber]
  exact mul_neg_of_pos_of_neg (pow_pos (hW.pos _) 2)
    (neg_lt_zero.mpr (real_inner_self_pos.mpr hne))

/-- The cosmic time field is normal to a round sphere. -/
lemma flatSphere_time_normal (p : S) (u : TangentSpace (𝓡 m) p) :
    pseudoInner ℝ (T (ι p)) (mfderiv (𝓡 m) Iₘ ι p u) = 0 := by
  let _ := (base J).toPseudoInnerProductSpace
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  rw [mfderiv_flatSphere, liftB_apply, hW.inner_inlT_inrT]

/-- The spatial position field is normal to a round sphere. -/
lemma flatSphere_radial_normal (p : S) (u : TangentSpace (𝓡 m) p) :
    pseudoInner ℝ (R (ι p)) (mfderiv (𝓡 m) Iₘ ι p u) = 0 := by
  by_cases hr : r = 0
  · subst r
    rw [liftF_apply]
    simp [flatSphere, pseudoInner_zero_left]
  have hn := (isQuadricImmersion_smul_coe_sphere (V := V) (n := m) hr).inner_mvfderiv p u
  rw [pseudoInner_eq_inner] at hn
  let _ := (base J).toPseudoInnerProductSpace
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  rw [mfderiv_flatSphere, liftF_apply, hW.inner_inrT_inrT, inner_negFiber]
  exact mul_eq_zero_of_right _ (neg_eq_zero.mpr hn)

/-- The normal plane is spanned by the time and spatial position vectors. -/
lemma exists_eq_time_add_radial (hr : r ≠ 0) {p : S} {k : TangentSpace Iₘ (ι p)}
    (hk : ∀ u, pseudoInner ℝ k (mfderiv (𝓡 m) Iₘ ι p u) = 0) :
    ∃ d c : ℝ, k = d • T (ι p) + c • R (ι p) := by
  let b := mfderiv Iₘ Iₜ Prod.fst (ι p) k
  let w := mfderiv Iₘ Iᵥ Prod.snd (ι p) k
  let d := tangentSpaceCastModel Iₜ t b
  let c := pseudoInner ℝ (φ p) (NormedSpace.fromTangentSpace (φ p) w) / r ^ 2
  have hb : b = d • unitTime J t := by
    apply (tangentSpaceCastModel Iₜ t).injective
    rw [map_smul, unitTime, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  obtain ⟨u, hu⟩ := (isQuadricImmersion_smul_coe_sphere (V := V) (n := m) hr)
    |>.exists_eq_smul_add_mvfderiv p (NormedSpace.fromTangentSpace (φ p) w)
  have hw : w = c • P (φ p) + mfderiv (𝓡 m) Iᵥ φ p u := hu
  have he : k = d • T (ι p) + c • R (ι p) + mfderiv (𝓡 m) Iₘ ι p u := by
    calc
      _ = inlT Iₜ Iᵥ (ι p) b + inrT Iₜ Iᵥ (ι p) w := (inlT_add_inrT _ k).symm
      _ = _ := by
        rw [hb, hw, map_add, map_smul, map_smul, mfderiv_flatSphere, add_assoc]
        rfl
  have hu₀ : u = 0 := by
    by_contra hn
    have hh := hk u
    rw [he, pseudoInner_add_left, pseudoInner_add_left, real_pseudoInner_smul_left,
      real_pseudoInner_smul_left, flatSphere_time_normal hW,
      flatSphere_radial_normal hW, mul_zero, mul_zero, zero_add, zero_add] at hh
    exact ((isSpacelikeImmersion_flatSphere hW t hr).pseudoInner_mfderiv_neg hn).ne hh
  exact ⟨d, c, by simpa only [hu₀, map_zero, add_zero] using he⟩

/-- The metric on the normal plane has diagonal entries `1` and `-(a r)²`. -/
lemma inner_flatSphere_normal (p : S) (d c e b : ℝ) :
    pseudoInner ℝ (d • T (ι p) + c • R (ι p)) (e • T (ι p) + b • R (ι p)) =
      d * e - (a t * r) ^ 2 * c * b := by
  let _ := (base J).toPseudoInnerProductSpace
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  have hR : pseudoInner ℝ (R (ι p)) (R (ι p)) = -(a t * r) ^ 2 := by
    rw [liftF_apply, hW.inner_inrT_inrT, inner_negFiber]
    have hn : ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ p) (P (φ p))‖ = |r| := by
      exact (norm_smul r (p : V)).trans (by simp)
    rw [real_inner_self_eq_norm_sq, hn, sq_abs]
    simp only [Function.comp_apply]
    ring
  have htR : pseudoInner ℝ (T (ι p)) (R (ι p)) = 0 := by
    rw [liftB_apply, liftF_apply, hW.inner_inlT_inrT]
  have hRt := (real_pseudoInner_comm (T (ι p)) (R (ι p))).trans htR
  simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
    pseudoInner_smul_right, inner_flatUnitTime hW, htR, hRt, hR]
  ring

/-- A future null normal has positive temporal component and one of the two
radial components picked out by the null equation. -/
lemma isFutureNullNormal_flatSphere_iff [IsLorentzian Iₘ (J × V)]
    (hr : r ≠ 0) {p : S} {k : TangentSpace Iₘ (ι p)} :
    (flatTimeOrientation hW).IsFutureNullNormal (𝓡 m) ι p k ↔
      ∃ d c : ℝ, k = d • T (ι p) + c • R (ι p) ∧ 0 < d ∧ (a t * r * c) ^ 2 = d ^ 2 := by
  have ht (d c : ℝ) : pseudoInner ℝ (d • T (ι p) + c • R (ι p)) (T (ι p)) = d := by
    simpa using inner_flatSphere_normal hW (t := t) (r := r) p d c 1 0
  have hn (d c : ℝ) : pseudoInner ℝ (d • T (ι p) + c • R (ι p))
      (d • T (ι p) + c • R (ι p)) = 0 ↔ (a t * r * c) ^ 2 = d ^ 2 := by
    rw [inner_flatSphere_normal hW, sub_eq_zero, eq_comm, mul_pow _ c, sq d, sq c, mul_assoc]
  constructor
  · intro hk
    obtain ⟨d, c, he⟩ := exists_eq_time_add_radial hW hr
      (p := p) (t := t) (k := k) hk.pseudoInner_mfderiv
    have hc := (mem_flatCone_iff hW (v := k)).mp hk.mem_cone
    subst k
    exact ⟨d, c, rfl, (ht d c) ▸ hc.2, (hn d c).mp hk.pseudoInner_self⟩
  · rintro ⟨d, c, rfl, hd, he⟩
    have hz := (hn d c).mpr he
    have hpos := hd.trans_eq (ht d c).symm
    refine TimeOrientation.isFutureNullNormal_iff.mpr
      ⟨(mem_flatCone_iff hW).mpr ⟨⟨hz.ge, ?_⟩, hpos⟩, hz, fun u ↦ ?_⟩
    · intro hz'
      rw [hz', pseudoInner_zero_left] at hpos
      exact lt_irrefl _ hpos
    · have h : pseudoInner ℝ (d • T (ι p) + c • R (ι p)) (mfderiv (𝓡 m) Iₘ ι p u) = 0 := by
        rw [pseudoInner_add_left, real_pseudoInner_smul_left, real_pseudoInner_smul_left,
          flatSphere_time_normal hW, flatSphere_radial_normal hW, mul_zero,
          mul_zero, zero_add]
      exact h

variable [FiniteDimensional ℝ V]
  [IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 1 (ℝ × V)
    (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) : J × V → Type _)]

local notation "D" => pseudoLeviCivitaConnection Iₘ (J × V)

/-- The two normal fields act by scalars on the tangent bundle of the sphere. -/
lemma cov_flatSphere_normals (ha : DifferentiableAt ℝ a t)
    (p : S) (u : TangentSpace (𝓡 m) p) :
    D T (ι p) (mfderiv (𝓡 m) Iₘ ι p u) =
        (deriv a t / a t) • mfderiv (𝓡 m) Iₘ ι p u ∧
      D R (ι p) (mfderiv (𝓡 m) Iₘ ι p u) = mfderiv (𝓡 m) Iₘ ι p u := by
  let _ := (base J).toPseudoInnerProductSpace
  have hB := (isPseudoLeviCivitaConnection_negMetric_iff _).mpr
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection Iₜ (M := J))
  have hF := (isPseudoLeviCivitaConnection_negMetric_iff _).mpr
    (isPseudoLeviCivitaConnection_trivialTangent (V := V))
  let _ := negMetric Iₜ J
  let _ := negMetric Iᵥ V
  have hD := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection Iₘ (M := J × V)
  have hf : MDiffAt (a ∘ (Subtype.val : J → ℝ)) t :=
    ha.mdifferentiableAt.comp t ((contMDiff_subtype_val (n := 1) t).mdifferentiableAt one_ne_zero)
  have hT : MDiffAt (T% (unitTime J)) t := (contMDiff_unitTime J t).mdifferentiableAt (by simp)
  have hP : MDiffAt (T% P) (φ p) :=
    TangentBundle.mdifferentiableAt_section_model_space_iff.mpr differentiableAt_id
  have hP' (y : V) (w : TangentSpace Iᵥ y) : trivialTangent ℝ V P y w = w := by
    rw [trivialTangent_apply]
    have he : (fun z : V ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) z (P z)) = id := rfl
    rw [he, fderiv_id]
    rfl
  have hn := (real_pseudoInner_comm (R (ι p)) (mfderiv (𝓡 m) Iₘ ι p u)).trans
    (flatSphere_radial_normal hW p u)
  rw [mfderiv_flatSphere, liftF_apply] at hn
  rw [mfderiv_flatSphere, hW.cov_liftB_inrT hD hB hF (x := ι p) hf hT,
    mvfderiv_unitTime, hW.cov_liftF_inrT hD hB hF (x := ι p) hf hP, hn, zero_div,
    zero_smul, sub_zero, hP']
  exact ⟨rfl, rfl⟩

/-- Expansion on the full normal plane. At `d = a(t) r` and `c = ±1` this reads
`m (r a'(t) ± 1)`. The sign comes from the negative metric trace in `nullExpansion`. -/
lemma nullExpansion_flatSphere (ha : DifferentiableAt ℝ a t)
    (hi : IsSpacelikeImmersion (𝓡 m) Iₘ 2 ι) (p : S) (d c : ℝ) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    (hi.isIsometricImmersion one_le_two).nullExpansion D p (d • T (ι p) + c • R (ι p)) =
      (d * (deriv a t / a t) + c) * m := by
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  let h := hi.isIsometricImmersion one_le_two
  have hD := (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    Iₘ (M := J × V)).isPseudoMetricCompatible
  have hT : MDiffAt (T% T) (ι p) :=
    (contMDiff_liftB (contMDiff_unitTime J) (ι p)).mdifferentiableAt (by simp)
  have hP : MDiffAt (T% P) (φ p) :=
    TangentBundle.mdifferentiableAt_section_model_space_iff.mpr differentiableAt_id
  have hR : MDiffAt (T% R) (ι p) := mdifferentiableAt_liftF (x := ι p) hP
  have hd := cov_flatSphere_normals (m := m) (r := r) hW ha p
  have he := h.nullExpansion_of_cov_normal_eq_smul hD
    (Z := T) (flatSphere_time_normal hW) hT (fun u ↦ (hd u).1)
  have hf := h.nullExpansion_of_cov_normal_eq_smul hD
    (Z := R) (flatSphere_radial_normal hW) hR (c := 1)
    (fun u ↦ (hd u).2.trans (one_smul ℝ _).symm)
  let k : (ι *ᵖ (TangentSpace Iₘ : J × V → Type _)) p := T (ι p)
  let l : (ι *ᵖ (TangentSpace Iₘ : J × V → Type _)) p := R (ι p)
  calc
    _ = h.nullExpansion D p (d • k) + h.nullExpansion D p (c • l) :=
      h.nullExpansion_add D _ _
    _ = _ := by
      rw [h.nullExpansion_smul, h.nullExpansion_smul, he, hf, finrank_euclideanSpace_fin]
      ring

/-- For either sign, the future null normal with temporal coefficient `a r` has
expansion `m (r a' + ε)`. The outward sign gives the larger value if `m > 0`. -/
lemma flatSphere_radial_expansion [IsLorentzian Iₘ (J × V)]
    (hr : 0 < r) (ha : DifferentiableAt ℝ a t)
    (hi : IsSpacelikeImmersion (𝓡 m) Iₘ 2 ι) (p : S) {ε : ℝ} (hε : ε ^ 2 = 1) :
    let k : TangentSpace Iₘ (ι p) := (a t * r) • T (ι p) + ε • R (ι p)
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    (flatTimeOrientation hW).IsFutureNullNormal (𝓡 m) ι p k ∧
      (hi.isIsometricImmersion one_le_two).nullExpansion D p k =
        (r * deriv a t + ε) * m := by
  have ha₀ := flatScale_pos hW t t.2
  refine ⟨(isFutureNullNormal_flatSphere_iff hW hr.ne').mpr
    ⟨a t * r, ε, rfl, mul_pos ha₀ hr, by rw [mul_pow _ ε, hε, mul_one]⟩, ?_⟩
  refine (nullExpansion_flatSphere hW ha hi p (a t * r) ε).trans ?_
  have hs : a t * r * (deriv a t / a t) = r * deriv a t := by field_simp
  rw [hs]

/-- Explicit Penrose normalization of either radial direction whenever its expansion
factor is negative. At `a = 1`, `a' = -1`, `r = 2` the outward vector already has the
required expansion and the inward vector is divided by three. -/
lemma mem_normalizedFutureNullNormals_flatSphere [IsLorentzian Iₘ (J × V)]
    (hr : 0 < r) (ha : DifferentiableAt ℝ a t)
    (hi : IsSpacelikeImmersion (𝓡 m) Iₘ 2 ι) (p : S) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hneg : r * deriv a t + ε < 0) :
    let k : TangentSpace Iₘ (ι p) := (a t * r) • T (ι p) + ε • R (ι p)
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    (⟨p, (-(r * deriv a t + ε))⁻¹ • k⟩ :
      TotalSpace (ℝ × V) (ι *ᵖ (TangentSpace Iₘ : J × V → Type _))) ∈
        (flatTimeOrientation hW).normalizedFutureNullNormals
          (hi.isIsometricImmersion one_le_two) D := by
  let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
  let h := hi.isIsometricImmersion one_le_two
  let k : (ι *ᵖ (TangentSpace Iₘ : J × V → Type _)) p :=
    (a t * r) • T (ι p) + ε • R (ι p)
  obtain ⟨hk, hθ⟩ := flatSphere_radial_expansion hW hr ha hi p hε
  refine (TimeOrientation.mem_normalizedFutureNullNormals h D).mpr
    ⟨hk.smul (inv_pos.mpr (neg_pos.mpr hneg)), ?_⟩
  refine (h.nullExpansion_smul D (p := p) (-(r * deriv a t + ε))⁻¹ k).trans ?_
  rw [hθ, finrank_euclideanSpace_fin, inv_neg, neg_mul, ← mul_assoc,
    inv_mul_cancel₀ hneg.ne, one_mul]

/-- A positive-radius round sphere is future trapped exactly when its dimension
is positive and the contraction exceeds the outward radial term. At equality the
outward expansion vanishes. -/
lemma isClosedFutureTrappedSurface_flatSphere_iff [IsLorentzian Iₘ (J × V)]
    (hr : 0 < r) (ha : DifferentiableAt ℝ a t) :
    (flatTimeOrientation hW).IsClosedFutureTrappedSurface (𝓡 m) ι ↔
      0 < m ∧ r * deriv a t < -1 := by
  have ha₀ := flatScale_pos hW t t.2
  have har := mul_pos ha₀ hr
  have hdim := Fact.out (p := finrank ℝ V = m + 1)
  have hv : 0 < finrank ℝ V := by omega
  have : Nontrivial V := finrank_pos_iff.mp hv
  have hS : Nonempty S := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  have hi := (isSpacelikeImmersion_flatSphere (m := m) hW t hr.ne').of_le
    (s := 2) (by simp)
  constructor
  · intro h
    obtain ⟨p⟩ := hS
    obtain ⟨hk, hθ⟩ := flatSphere_radial_expansion hW hr ha hi p (one_pow 2)
    have he := hθ.symm.trans_lt (h.nullExpansion_neg hi hk)
    have hm : 0 < m := Nat.pos_of_ne_zero fun hm ↦ by simp [hm] at he
    refine ⟨hm, ?_⟩
    apply (mul_lt_mul_iff_left₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mp
    linarith
  · rintro ⟨hm, htr⟩
    have : ProperSpace V := FiniteDimensional.proper ℝ V
    refine ⟨hS, inferInstance, inferInstance, ?_, hi, ?_⟩
    · rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, hdim]
      omega
    · let _ := (hi.metric one_le_two).toPseudoInnerProductSpace
      intro p k hk
      obtain ⟨d, c, he, hd, hn⟩ :=
        (isFutureNullNormal_flatSphere_iff hW hr.ne' (p := p) (k := k)).mp hk
      have hb : a t * r * c ≤ d := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with h | h <;> linarith
      have hneg : d * (deriv a t / a t) + c < 0 := by
        apply (mul_lt_mul_iff_right₀ har).mp
        rw [mul_add, mul_zero]
        have e : a t * r * (d * (deriv a t / a t)) = d * (r * deriv a t) := by
          field_simp
        rw [e]
        linarith [mul_lt_mul_of_pos_left htr hd]
      subst k
      exact (nullExpansion_flatSphere hW ha hi p d c).trans_lt
        (mul_neg_of_neg_of_pos hneg (Nat.cast_pos.mpr hm))

/-- Some round sphere in a given time slice is future trapped exactly when the sphere
dimension is positive and the scale is contracting there. -/
lemma exists_trapped_flatSphere_iff [IsLorentzian Iₘ (J × V)]
    (ha : DifferentiableAt ℝ a t) :
    (∃ r : ℝ, 0 < r ∧ (flatTimeOrientation hW).IsClosedFutureTrappedSurface (𝓡 m)
      (flatSphere (V := V) t r)) ↔ 0 < m ∧ deriv a t < 0 := by
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨hm, hd⟩ := (isClosedFutureTrappedSurface_flatSphere_iff hW hr ha).mp h
    exact ⟨hm, lt_of_not_ge fun hn ↦ (mul_nonneg hr.le hn).not_gt (hd.trans (by norm_num))⟩
  · rintro ⟨hm, hd⟩
    have hr : 0 < 2 / -deriv a t := div_pos (by norm_num) (neg_pos.mpr hd)
    refine ⟨_, hr, (isClosedFutureTrappedSurface_flatSphere_iff hW hr ha).mpr ⟨hm, ?_⟩⟩
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hd.ne]
    norm_num

/-- At or below the critical product of radius and absolute contraction rate, the
sphere fails the expansion condition, including in an expanding time slice. -/
lemma not_trapped_flatSphere_of_mul_abs_le_one [IsLorentzian Iₘ (J × V)]
    (hr : 0 < r) (ha : DifferentiableAt ℝ a t) (hs : r * |deriv a t| ≤ 1) :
    ¬ (flatTimeOrientation hW).IsClosedFutureTrappedSurface (𝓡 m) ι := by
  intro h
  have hd := ((isClosedFutureTrappedSurface_flatSphere_iff hW hr ha).mp h).2
  linarith [mul_le_mul_of_nonneg_left (neg_le_abs (deriv a t)) hr.le]

end Spheres

/-- Penrose's theorem for any spatially flat Robertson–Walker metric with a positive
`C²` log-concave scale. Contraction at a single time suffices. -/
lemma not_isFutureNullComplete_flatMetric [FiniteDimensional ℝ V]
    (hdim : 2 ≤ finrank ℝ V) (hJ : Convex ℝ (J : Set ℝ))
    (ha : ∀ t ∈ J, ContDiffAt ℝ 2 a t) (ha₀ : ∀ t ∈ J, 0 < a t)
    (hlog : ∀ t ∈ J, deriv (deriv (Real.log ∘ a)) t ≤ 0)
    (hc : ∃ t ∈ J, deriv a t < 0) :
    letI := (flatMetric V ha ha₀).toPseudoInnerProductSpace
    let h := isWarpedProduct_flatMetric (V := V) ha ha₀
    letI := isLorentzian_flat h
    ¬ (flatTimeOrientation h).IsFutureNullComplete := by
  let _ := (flatMetric V ha ha₀).toPseudoInnerProductSpace
  have h := isWarpedProduct_flatMetric (V := V) ha ha₀
  let _ := isLorentzian_flat h
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ.isPreconnected
  have hv : 0 < finrank ℝ V := by omega
  have : Nontrivial V := finrank_pos_iff.mp hv
  let m := finrank ℝ V - 1
  let _ : Fact (finrank ℝ V = m + 1) := ⟨by unfold m; omega⟩
  obtain ⟨s, hs, hd⟩ := hc
  let t : J := ⟨s, hs⟩
  obtain ⟨r, _, hP⟩ := (exists_trapped_flatSphere_iff (m := m) (t := t) h
    ((ha s hs).differentiableAt two_ne_zero)).mpr ⟨by unfold m; omega, hd⟩
  have hS := isCauchyHypersurface_flatSlice h hJ
    (fun z hz ↦ (ha z hz).continuousAt.continuousWithinAt) t
  exact (flatTimeOrientation h).penrose hS (not_isCompact_flatSlice t) hP
    (fun y _ ↦ nullConvergence_flat h ha hlog y)

end RobertsonWalker

end PseudoRiemannian
