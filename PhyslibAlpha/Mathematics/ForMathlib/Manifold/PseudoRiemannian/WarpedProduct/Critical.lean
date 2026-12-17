/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.ZeroSet
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.CriticalPoints
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Mass

/-!
# The vacuum radius equation at and away from critical points

## i. Overview

On a two-dimensional base the horizontal vacuum equations above a fixed fibre
point are equivalent to a single Hessian equation. Its coefficient is half the
derivative of the Tangherlini lapse, with mass fixed by the initial data. This
equation retains information at a critical radius, where differentiating the
mass first integral alone would give a tautology.

At a critical point the radius is either locally constant or has a
nondegenerate isolated critical point. The balance equation
`scal_F(q) = 2 Λ f(b)²` selects the constant branch. No signature condition is needed.

## ii. Key results

* `horizontal_vacuum_iff_hessian` characterizes the horizontal vacuum equation.
* `critical_radius_of_horizontal_vacuum` classifies its critical points.
* `eqOn_of_critical_radius` propagates the constant branch on connected sets.
* `satisfiesEinstein_iff_of_critical_radius` recovers the full vacuum equation in this case.

## iii. Table of contents

- A. Recovering the mass from the Hessian
- B. Reduction of the horizontal equation
- C. Critical points

## iv. References

The normalization of the mass is that of `tangherliniMass`.
-/

public section

open Bundle Module Filter CovariantDerivative ContinuousLinearMap PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

/-!
## A. Recovering the mass from the Hessian
-/

/-- If the Hessian is half the radial derivative of the lapse times the metric,
the mass stays equal to its initial value. No assumption on the gradient or
dimension is needed. -/
lemma eventuallyEq_tangherliniMass_of_hessian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hc : cov.IsPseudoMetricCompatible) {f : M → ℝ} {p : M} {n : ℕ} {k Λ m : ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f p) (hr : f p ≠ 0)
    (hm : tangherliniMass n k Λ (f p) (pseudoInner ℝ (gradient I f p) (gradient I f p)) = m)
    (h : ∀ᶠ y in 𝓝 p, (cov.hessian (trivial I M ℝ) f y :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) =
        (n * m / f y ^ (n + 1) - 2 * Λ * f y / ((n + 1) * (n + 2))) • pseudoInnerSL) :
    ∀ᶠ y in 𝓝 p, tangherliniMass n k Λ (f y)
      (pseudoInner ℝ (gradient I f y) (gradient I f y)) = m := by
  let A := fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)
  let L := fun s : ℝ ↦ k - 2 * m / s ^ n - 2 * Λ * s ^ 2 / ((n + 1) * (n + 2))
  have hd := (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf
  have hd' := hd.mono fun _ hy ↦ hy.mdifferentiableAt two_ne_zero
  have hn := hf.continuousAt.eventually_ne hr
  have hA : ∀ᶠ y in 𝓝 p, MDiffAt A y := hd.mono fun _ hy ↦
    hy.mdifferentiableAt_gradient.pseudoInner_bundle hy.mdifferentiableAt_gradient
  have hL : ∀ᶠ y in 𝓝 p, MDiffAt (L ∘ f) y := by
    filter_upwards [hd', hn] with y hy hy'
    have hL' : DifferentiableAt ℝ L (f y) := by
      unfold L
      fun_prop (disch := first | apply pow_ne_zero; assumption | positivity)
    exact hL'.comp_mdifferentiableAt hy
  have he : ∀ᶠ y in 𝓝 p, tangherliniMass n k Λ (f y) ((L ∘ f) y) = m :=
    hn.mono fun _ hy ↦ (tangherliniMass_eq_iff hy).mpr rfl
  have hL' := (eventuallyEq_tangherliniMass_iff n k Λ hr hd' hL).mp
    (he.mono fun _ hy ↦ hy.trans he.self_of_nhds.symm)
  have heq : A - (L ∘ f) =ᶠ[𝓝 p] fun _ ↦ (A - (L ∘ f)) p := by
    apply eventuallyEq_of_mfderiv_eq_zero (I := I) ((hA.and hL).mono fun _ hy ↦ hy.1.sub hy.2)
    filter_upwards [hA, hL, hd, hn, hL', h, he] with y hy hy' hf' hn' hl hh hm'
    refine mvfderiv_eq_zero_iff.mp (ContinuousLinearMap.ext fun u ↦ ?_)
    rw [mvfderiv_sub hy hy', sub_apply, hl, zero_apply, sub_eq_zero]
    unfold A
    rw [hc.mvfderiv_gradient_sq_of_hessian hf' hh, ← hm', ← radial_trace_div_two_eq hn',
      mul_div_cancel₀ _ two_ne_zero]
  have h₀ : A p = (L ∘ f) p := (tangherliniMass_eq_iff hr).mp hm
  filter_upwards [heq, he] with y hy hy'
  simp only [Pi.sub_apply, h₀, sub_self, sub_eq_zero] at hy
  exact (congrArg (tangherliniMass n k Λ (f y)) hy).trans hy'

/-!
## B. Reduction of the horizontal equation
-/

namespace IsWarpedProduct

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB 2 B]
  [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [T2Space F] [IsManifold IF 2 F]
  [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffVectorBundle 2 (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _) (IB.prod IF)]
  [∀ b : B, PseudoInnerProductSpace ℝ (TangentSpace IB b)]
  [∀ p : F, PseudoInnerProductSpace ℝ (TangentSpace IF p)]
  [∀ x : B × F, PseudoInnerProductSpace ℝ (TangentSpace (IB.prod IF) x)]
  [IsContMDiffPseudoRiemannianBundle IB 1 EB (TangentSpace IB : B → Type _)]
  [IsContMDiffPseudoRiemannianBundle IF 1 EF (TangentSpace IF : F → Type _)]
  [IsContMDiffPseudoRiemannianBundle (IB.prod IF) 1 (EB × EF)
    (TangentSpace (IB.prod IF) : B × F → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection (IB.prod IF) (B × F)) 1]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IB B) 1]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IF F) 1]

local notation "D" => pseudoLeviCivitaConnection (IB.prod IF) (B × F)
local notation "DB" => pseudoLeviCivitaConnection IB B
local notation "DF" => pseudoLeviCivitaConnection IF F

variable [Fact (finrank ℝ EB = 2)]
  [IsContMDiffPseudoRiemannianBundle IB 2 EB (TangentSpace IB : B → Type _)]
  {f : B → ℝ} (hW : IsWarpedProduct IB IF F f) {b : B} {q : F} {n : ℕ} {Λ : ℝ}

include hW

/-- Above one fixed fibre point the horizontal equation is equivalent to an
autonomous Hessian equation. The mass on the right is fixed at the centre. -/
lemma horizontal_vacuum_iff_hessian (hd : finrank ℝ EF = n + 1)
    (hf : ContMDiffAt IB 𝓘(ℝ) 2 f b) :
    let k := (DF).scalarCurvature q / (n * (n + 1) : ℝ)
    let m := tangherliniMass n k Λ (f b) (pseudoInner ℝ (gradient IB f b) (gradient IB f b))
    (∀ᶠ y in 𝓝 b, ∀ u w : TangentSpace IB y,
      (D).einsteinTensor (y, q) (inlT IB IF (y, q) u) (inlT IB IF (y, q) w) +
        Λ * pseudoInner ℝ (inlT IB IF (y, q) u) (inlT IB IF (y, q) w) = 0) ↔
    ∀ᶠ y in 𝓝 b, ((DB).hessian (trivial IB B ℝ) f y :
      TangentSpace IB y →L[ℝ] TangentSpace IB y →L[ℝ] ℝ) =
        (n * m / f y ^ (n + 1) - 2 * Λ * f y / ((n + 1) * (n + 2))) • pseudoInnerSL := by
  intro k m
  let A := fun y ↦ pseudoInner ℝ (gradient IB f y) (gradient IB f y)
  have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := B) IB
  have hf' := (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf
  have : Nontrivial EF := Module.nontrivial_of_finrank_eq_succ hd
  have hF := (DF).scalarCurvature_eq_normalized hd q
  have he (y : B) (hy : ContMDiffAt IB 𝓘(ℝ) 2 f y) :=
    hW.einsteinTensor_inlT_add_smul_eq_zero_iff_of_finrank_eq_two
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (IB.prod IF))
      hc (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection IF)
      Fact.out (x := (y, q)) hF hy Λ
  constructor
  · intro h
    have hr := (hf'.and h).mono fun y hy ↦ (he y hy.1).mp hy.2
    have ha : ∀ᶠ y in 𝓝 b, MDiffAt A y := hf'.mono fun _ hy ↦
      hy.mdifferentiableAt_gradient.pseudoInner_bundle hy.mdifferentiableAt_gradient
    have hm : ∀ᶠ y in 𝓝 b, tangherliniMass n k Λ (f y) (A y) = m := by
      apply (eventuallyEq_tangherliniMass_iff n k Λ (hW.ne_zero b)
        (hf'.mono fun _ hy ↦ hy.mdifferentiableAt two_ne_zero) ha).mpr
      filter_upwards [hf', hr] with y hy hry
      intro u
      rw [hd] at hry
      unfold A
      rw [hc.isPseudoMetricCompatible.mvfderiv_gradient_sq_of_hessian hy hry.1, hry.2]
      push_cast
      ring
    filter_upwards [hr, hm] with y hy hm'
    rw [hd] at hy
    rw [hy.1, hy.2, ← hm', ← radial_trace_div_two_eq (hW.ne_zero y)]
    congr 1
    unfold A k
    push_cast
    ring
  · intro h
    have hm := eventuallyEq_tangherliniMass_of_hessian hc.isPseudoMetricCompatible hf
      (hW.ne_zero b) (n := n) (k := k) (Λ := Λ) rfl h
    filter_upwards [hf', h, hm] with y hy hh hm'
    have hl := hc.laplacian_eq_of_hessian_eq_smul hy hh
    rw [show finrank ℝ EB = 2 from Fact.out, Nat.cast_ofNat] at hl
    apply (he y hy).mpr
    refine ⟨by rw [hl, mul_div_cancel_left₀ _ two_ne_zero]; exact hh, ?_⟩
    rw [hl, hd]
    unfold m
    rw [← hm', ← radial_trace_div_two_eq (hW.ne_zero y)]
    unfold k
    push_cast
    ring

/-!
## C. Critical points
-/

/-- At a critical point the only obstruction to an isolated, nondegenerate
critical point is the constant-radius balance equation. In that case the radius
is constant throughout a neighbourhood. -/
lemma critical_radius_of_horizontal_vacuum
    (hd : finrank ℝ EF = n + 1) (hf : ContMDiffAt IB 𝓘(ℝ) 2 f b) (h₀ : mvfderiv IB f b = 0)
    (h : ∀ᶠ y in 𝓝 b, ∀ u w : TangentSpace IB y,
      (D).einsteinTensor (y, q) (inlT IB IF (y, q) u) (inlT IB IF (y, q) w) +
        Λ * pseudoInner ℝ (inlT IB IF (y, q) u) (inlT IB IF (y, q) w) = 0) :
    ((DB).hessian (trivial IB B ℝ) f b :
      TangentSpace IB b →L[ℝ] TangentSpace IB b →L[ℝ] ℝ) =
        (((DF).scalarCurvature q - 2 * Λ * f b ^ 2) / (2 * (n + 1) * f b)) • pseudoInnerSL ∧
    (((DF).scalarCurvature q ≠ 2 * Λ * f b ^ 2 ∧
        ∀ᶠ y in 𝓝[≠] b, mvfderiv IB f y ≠ 0) ∨
      ((DF).scalarCurvature q = 2 * Λ * f b ^ 2 ∧ f =ᶠ[𝓝 b] fun _ ↦ f b)) := by
  let k := (DF).scalarCurvature q / (n * (n + 1) : ℝ)
  let m := tangherliniMass n k Λ (f b) (pseudoInner ℝ (gradient IB f b) (gradient IB f b))
  let a := fun s : ℝ ↦ n * m / s ^ (n + 1) - 2 * Λ * s / ((n + 1) * (n + 2))
  have hr := hW.ne_zero b
  have ha : DifferentiableAt ℝ a (f b) := by
    unfold a
    fun_prop (disch := first | apply pow_ne_zero; assumption | positivity)
  have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := B) IB
  have : IsManifold IB (1 + 1) B := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) EB (TangentSpace IB : B → Type _) IB := by
    norm_num
    infer_instance
  have : ContMDiffCovariantDerivative (DB) 0 :=
    ContMDiffCovariantDerivative.of_le _ (n := 1) (by norm_num) (by norm_num)
  have hh := eventually_ne_zero_or_eventuallyEq_const_of_hessian hc.isPseudoMetricCompatible
    hf h₀ (a := a) (fun _ ↦ ha.isBigO_sub) ((hW.horizontal_vacuum_iff_hessian hd hf).mp h)
  have hfactor : a (f b) = ((DF).scalarCurvature q - 2 * Λ * f b ^ 2) /
      (2 * (n + 1) * f b) := by
    have : Nontrivial EF := Module.nontrivial_of_finrank_eq_succ hd
    have hs := (DF).scalarCurvature_eq_normalized hd q
    rw [hd, Nat.cast_add, Nat.cast_one] at hs
    unfold a m
    rw [← radial_trace_div_two_eq hr, gradient_eq_zero_iff.mpr h₀, pseudoInner_zero_left,
      sub_zero, hs]
    unfold k
    field_simp
  refine ⟨?_, ?_⟩
  · rw [← hfactor]
    exact ((hW.horizontal_vacuum_iff_hessian hd hf).mp h).self_of_nhds
  have he : a (f b) = 0 ↔ (DF).scalarCurvature q = 2 * Λ * f b ^ 2 := by
    rw [hfactor, div_eq_zero_iff, or_iff_left (mul_ne_zero (by positivity) hr), sub_eq_zero]
  exact hh.imp (fun ⟨hn, hu⟩ ↦ ⟨mt he.mpr hn, hu⟩) (fun ⟨hz, hu⟩ ↦ ⟨he.mp hz, hu⟩)

/-- A balanced critical point forces constant radius on every connected set
through it where the horizontal equation holds locally. The set need not be open. -/
lemma eqOn_of_critical_radius {s : Set B} (hs : IsPreconnected s) (hb : b ∈ s)
    (hd : finrank ℝ EF = n + 1) (hf : ∀ x ∈ s, ContMDiffAt IB 𝓘(ℝ) 2 f x)
    (h₀ : mvfderiv IB f b = 0) (he : (DF).scalarCurvature q = 2 * Λ * f b ^ 2)
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, ∀ u w : TangentSpace IB y,
      (D).einsteinTensor (y, q) (inlT IB IF (y, q) u) (inlT IB IF (y, q) w) +
        Λ * pseudoInner ℝ (inlT IB IF (y, q) u) (inlT IB IF (y, q) w) = 0) :
    Set.EqOn f (fun _ ↦ f b) s := by
  let P := fun y ↦ f y = f b ∧ gradient IB f y = 0
  have hp : P b := ⟨rfl, gradient_eq_zero_iff.mpr h₀⟩
  have hl (x : B) (hx : x ∈ s) : ∀ᶠ y in 𝓝[s] x, P x ↔ P y := by
    by_cases hpx : P x
    · have hcrit := hW.critical_radius_of_horizontal_vacuum hd (hf x hx)
        (gradient_eq_zero_iff.mp hpx.2) (h x hx)
      have he' : (DF).scalarCurvature q = 2 * Λ * f x ^ 2 := by rw [hpx.1, he]
      have hc := (hcrit.2.resolve_left fun hh ↦ hh.1 he').2
      filter_upwards [hc.eventually_nhds.filter_mono nhdsWithin_le_nhds] with y hy
      have hy' : f =ᶠ[𝓝 y] fun _ ↦ f x := hy
      refine iff_of_true hpx ⟨hy'.self_of_nhds.trans hpx.1, gradient_eq_zero_iff.mpr ?_⟩
      rw [hy'.mvfderiv_eq, mvfderiv_const]
    · have hn : ∀ᶠ y in 𝓝 x, ¬ P y := by
        by_contra hneg
        have hfreq : ∃ᶠ y in 𝓝 x, P y := hneg
        apply hpx
        have h₁ : f x = f b := by
          by_contra hne
          exact hfreq (((hf x hx).continuousAt.eventually_ne hne).mono fun _ hy hp' ↦ hy hp'.1)
        exact ⟨h₁, VectorBundle.eq_zero_of_frequently (s := gradient IB f) ℝ
          (hf x hx).mdifferentiableAt_gradient.continuousAt (hfreq.mono fun _ hy ↦ hy.2)⟩
      exact (hn.filter_mono nhdsWithin_le_nhds).mono fun _ hy ↦ iff_of_false hpx hy
  intro y hy
  exact ((hs.induction₂ (fun x z ↦ P x ↔ P z) hl
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h₁ ↦ h₁.symm) hb hy).mp hp).1

/-- On a connected base the vacuum equation with balanced critical initial data
is equivalent to a constant radius and the two Einstein equations on the factors.
The balance is tested at a single fibre point. -/
lemma satisfiesEinstein_iff_of_critical_radius [PreconnectedSpace B] [Nontrivial EF]
    (hf : ContMDiff IB 𝓘(ℝ) 2 f) (h₀ : mvfderiv IB f b = 0)
    (he : (DF).scalarCurvature q = 2 * Λ * f b ^ 2) (κ : ℝ) :
    let c := 2 * Λ / (finrank ℝ EF : ℝ)
    SatisfiesEinstein (IB.prod IF) (B × F) Λ κ 0 ↔
      f = (fun _ ↦ f b) ∧ IsEinstein IB B c ∧ IsEinstein IF F (c * f b ^ 2) := by
  intro c
  have : Nonempty B := ⟨b⟩
  have : Nonempty F := ⟨q⟩
  have hpos : 0 < finrank ℝ EF := Module.finrank_pos
  have hdim : finrank ℝ (EB × EF) = 2 + finrank ℝ EF := by
    rw [finrank_prod, (Fact.out : finrank ℝ EB = 2)]
  have heq : SatisfiesEinstein (IB.prod IF) (B × F) Λ κ 0 ↔
      IsEinstein (IB.prod IF) (B × F) c := by
    rw [satisfiesEinstein_zero_iff_isEinstein (by omega), hdim, Nat.cast_add, Nat.cast_ofNat,
      add_sub_cancel_left]
  constructor
  · intro h
    obtain ⟨n, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hconst : f = fun _ ↦ f b := by
      have hh := hW.eqOn_of_critical_radius isPreconnected_univ (Set.mem_univ b) hd
        (fun x _ ↦ hf x) h₀ he (fun _ _ ↦ Eventually.of_forall fun y u w ↦
          (h.apply (y, q) (inlT IB IF (y, q) u) (inlT IB IF (y, q) w)).trans (mul_zero κ))
      exact funext fun y ↦ hh (Set.mem_univ y)
    rw [hconst] at hW
    exact ⟨hconst, (hW.isEinstein_const_iff c).mp (heq.mp h)⟩
  · rintro ⟨hconst, hB, hF⟩
    rw [hconst] at hW
    exact heq.mpr ((hW.isEinstein_const_iff c).mpr ⟨hB, hF⟩)

end IsWarpedProduct

end PseudoRiemannian
