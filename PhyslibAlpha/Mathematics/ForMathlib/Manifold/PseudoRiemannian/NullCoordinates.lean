/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian.Function
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.InverseFunctionTheorem
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.VectorValued
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LocalPotential
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Surface

/-!
# Null coordinates adapted to a function on a Lorentzian surface

## i. Overview

Let R be the gradient of a function r with scalar Hessian. Near a regular point
choose a null field N with g(N,R) = 1. Its covariant derivative is symmetric, so N
is the gradient of a local function v. The pair (v,r) is a coordinate system in which
the metric is `dv ⊗ dr + dr ⊗ dv − g(R,R) dv ⊗ dv`. The construction works even
where R is null. It uses no global orientation.

## ii. Key results

* `exists_null_coordinates_iff_of_hessian` characterizes regular points.

## iii. Table of contents

- A. A null vector and a transverse vector
- B. A normalized null field
- C. The local coordinate system

## iv. References

The local integration step is `exists_local_gradient_of_symmetric`.
-/

public section

open Bundle Module Filter FiberBundle CovariantDerivative PseudoInnerProductSpace
  ContinuousLinearMap
open scoped Manifold ContDiff Topology

/-!
## A. A null vector and a transverse vector
-/

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V] {N R : V}

/-- The two pairings give a coframe even when both vectors are null. -/
lemma bijective_pairing_of_null (hd : finrank ℝ V = 2)
    (hn : pseudoInner ℝ N N = 0) (hr : pseudoInner ℝ N R ≠ 0) :
    Function.Bijective (fun u ↦ (pseudoInner ℝ N u, pseudoInner ℝ R u)) := by
  let L := (metricForm N).prod (metricForm R)
  have he : finrank ℝ V = finrank ℝ (ℝ × ℝ) := by
    rw [hd, finrank_prod, Module.finrank_self]
  have hs : Function.Surjective (fun u ↦ (pseudoInner ℝ N u, pseudoInner ℝ R u)) := by
    rintro ⟨a, b⟩
    let s := pseudoInner ℝ N R
    refine ⟨(a / s) • R + ((b - a / s * pseudoInner ℝ R R) / s) • N, ?_⟩
    simp only [pseudoInner_add_right, pseudoInner_smul_right, real_pseudoInner_comm N R,
      hn, Prod.mk.injEq, s]
    constructor <;> field_simp <;> ring
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he (f := L)).mpr hs, hs⟩

/-- The null form of a surface metric determines the entire Gram matrix of
the two dual vectors, even when the last coefficient vanishes. -/
lemma inner_eq_null_iff (hd : finrank ℝ V = 2) {t : ℝ} :
    (∀ u v : V, pseudoInner ℝ u v =
      pseudoInner ℝ N u * pseudoInner ℝ R v + pseudoInner ℝ R u * pseudoInner ℝ N v -
        t * (pseudoInner ℝ N u * pseudoInner ℝ N v)) ↔
      pseudoInner ℝ N N = 0 ∧ pseudoInner ℝ N R = 1 ∧ pseudoInner ℝ R R = t := by
  constructor
  · intro h
    let L := (metricForm N).prod (metricForm R)
    have he : finrank ℝ V = finrank ℝ (ℝ × ℝ) := by
      rw [hd, finrank_prod, Module.finrank_self]
    have hs : Function.Surjective (fun u ↦ (pseudoInner ℝ N u, pseudoInner ℝ R u)) := by
      apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he (f := L)).mp
      intro u v huv
      have hN : pseudoInner ℝ N u = pseudoInner ℝ N v := congrArg Prod.fst huv
      have hR : pseudoInner ℝ R u = pseudoInner ℝ R v := congrArg Prod.snd huv
      apply ext_pseudoInner_right (𝕜 := ℝ)
      intro w
      rw [h u, h v, hN, hR]
    obtain ⟨u, hu⟩ := hs (0, 1)
    obtain ⟨v, hv⟩ := hs (1, 0)
    simp only [Prod.mk.injEq] at hu hv
    have hu' := h N u
    have hv' := h N v
    have hw := h R v
    rw [hu.1, hu.2] at hu'
    rw [hv.1, hv.2] at hv' hw
    have hn : pseudoInner ℝ N N = 0 := by linarith
    have hr : pseudoInner ℝ N R = 1 := by
      rw [hn, real_pseudoInner_comm N R] at hv'
      linarith
    rw [hr] at hw
    exact ⟨hn, hr, by linarith⟩
  · rintro ⟨hn, hr, rfl⟩ u v
    have h : u = pseudoInner ℝ N u • R +
        (pseudoInner ℝ R u - pseudoInner ℝ N u * pseudoInner ℝ R R) • N := by
      apply (bijective_pairing_of_null hd hn (R := R) (hr.trans_ne one_ne_zero)).injective
      simp only [pseudoInner_add_right, pseudoInner_smul_right, real_pseudoInner_comm N R,
        hn, hr, Prod.mk.injEq]
      constructor <;> ring
    conv_lhs =>
      rw [h, pseudoInner_add_left, real_pseudoInner_smul_left, real_pseudoInner_smul_left]
    ring

end PseudoInnerProductSpace

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [Fact (finrank ℝ E = 2)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {N R : Π x : M, TangentSpace I x} {p : M}

/-!
## B. A normalized null field
-/

/-- Differentiating the two normalization conditions determines the full derivative
of N. The formula holds for every metric connection and every transverse field R. -/
lemma cov_null_of_pairing (hc : cov.IsPseudoMetricCompatible)
    (hn : MDiffAt (T% N) p) (hr : MDiffAt (T% R) p)
    (h : ∀ᶠ x in 𝓝 p, pseudoInner ℝ (N x) (N x) = 0 ∧ pseudoInner ℝ (N x) (R x) = 1)
    (u : TangentSpace I p) :
    cov N p u = -pseudoInner ℝ (N p) (cov R p u) • N p := by
  obtain ⟨h₀, h₁⟩ := h.self_of_nhds
  have hz : (fun y ↦ pseudoInner ℝ (N y) (N y)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    h.mono fun _ hy ↦ hy.1
  have ho : (fun y ↦ pseudoInner ℝ (N y) (R y)) =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) :=
    h.mono fun _ hy ↦ hy.2
  have hN := hc.mvfderiv_inner_eq (fun _ ↦ u) hn hn
  have hR := hc.mvfderiv_inner_eq (fun _ ↦ u) hn hr
  beta_reduce at hN hR
  rw [hz.mvfderiv_eq, mvfderiv_const, zero_apply,
    real_pseudoInner_comm (N p) (cov N p u)] at hN
  rw [ho.mvfderiv_eq, mvfderiv_const, zero_apply,
    real_pseudoInner_comm (R p) (cov N p u)] at hR
  have hd : finrank ℝ (TangentSpace I p) = 2 := (Fact.out : finrank ℝ E = 2)
  apply (bijective_pairing_of_null hd h₀ (R := R p) (h₁.trans_ne one_ne_zero)).injective
  simp only [Prod.mk.injEq, pseudoInner_smul_right, h₀, real_pseudoInner_comm (N p) (R p), h₁]
  constructor <;> linarith

private lemma exists_null_pairing
    (hi : PseudoInnerProductSpace.index (TangentSpace I p) = 1)
    (hr : CMDiffAt 1 (T% R) p) (hR : R p ≠ 0) :
    ∃ N : Π x : M, TangentSpace I x, ∀ᶠ x in 𝓝 p,
      CMDiffAt 1 (T% N) x ∧ pseudoInner ℝ (N x) (N x) = 0 ∧ pseudoInner ℝ (N x) (R x) = 1 := by
  obtain ⟨o, ho⟩ := Manifold.exists_isOrientationOn_extChartAt I (n := 2) p
  have hw : ∃ w, pseudoInner ℝ w (R p) ≠ 0 := by
    by_contra! h
    exact hR (ext_pseudoInner_left (𝕜 := ℝ) fun w ↦ by rw [h, pseudoInner_zero_right])
  obtain ⟨w, hw⟩ := hw
  obtain ⟨s, hs, hne⟩ : ∃ s : ℝ, s * s = 1 ∧
      pseudoInner ℝ w (R p) + s * pseudoInner ℝ (areaDual (o p) w) (R p) ≠ 0 := by
    by_cases h : pseudoInner ℝ w (R p) + pseudoInner ℝ (areaDual (o p) w) (R p) = 0
    · exact ⟨-1, by norm_num, by intro he; apply hw; linarith⟩
    · exact ⟨1, one_mul _, by simpa using h⟩
  let W := extend E w
  let Y : Π x : M, TangentSpace I x := fun x ↦ W x + s • areaDual (o x) (W x)
  have hy : ∀ᶠ x in 𝓝 p, CMDiffAt 1 (T% Y) x ∧ pseudoInner ℝ (Y x) (Y x) = 0 := by
    have hd : CMDiffAt 1 (T% W) p := contMDiffAt_extend I E w
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hd,
      extChartAt_source_mem_nhds (I := I) p,
      (isLocallyConstant_index I 1 E (TangentSpace I : M → Type _)).eventually_eq p]
      with x hx hx' hix
    have hJ := hx.areaDual ho (isOpen_extChartAt_source p) hx'
    refine ⟨hx.add_section ((contMDiffAt_const (c := s)).smul_section hJ), ?_⟩
    have hx₀ : PseudoInnerProductSpace.index (TangentSpace I x) = 1 := hix.trans hi
    simp only [Y, pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, real_pseudoInner_comm (areaDual (o x) (W x)) (W x),
      inner_areaDual_self, inner_areaDual_areaDual, hx₀, pow_one]
    linear_combination -(pseudoInner ℝ (W x) (W x)) * hs
  have hd := hy.self_of_nhds.1.pseudoInner_bundle hr
  have h₀ : pseudoInner ℝ (Y p) (R p) ≠ 0 := by
    simpa only [Y, W, extend_apply_self, pseudoInner_add_left, real_pseudoInner_smul_left]
      using hne
  refine ⟨fun x ↦ (pseudoInner ℝ (Y x) (R x))⁻¹ • Y x, ?_⟩
  filter_upwards [hy, (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hr,
    hd.continuousAt.eventually_ne h₀] with x hx hx' hn
  have hh := (hx.1.pseudoInner_bundle hx').inv₀ hn
  refine ⟨hh.smul_section hx.1, ?_, ?_⟩
  · rw [real_pseudoInner_smul_left, pseudoInner_smul_right, hx.2, mul_zero, mul_zero]
  · rw [real_pseudoInner_smul_left, inv_mul_cancel₀ hn]

/-!
## C. The local coordinate system
-/

omit [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- A null optical function and a function whose gradient pairs nontrivially with its
gradient form local coordinates on a surface. Only the pairings at the point matter. -/
lemma isLocalDiffeomorphAt_of_null_pair {v r : M → ℝ} (hp : I.IsInteriorPoint p)
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v p) (hr : ContMDiffAt I 𝓘(ℝ) 2 r p)
    (hn : pseudoInner ℝ (gradient I v p) (gradient I v p) = 0)
    (h : pseudoInner ℝ (gradient I v p) (gradient I r p) ≠ 0) :
    IsLocalDiffeomorphAt I 𝓘(ℝ, ℝ × ℝ) 2 (fun x ↦ (v x, r x)) p := by
  let f := fun x ↦ (v x, r x)
  have hf : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) 2 f p := hv.prodMk_space hr
  have he : finrank ℝ (TangentSpace I p) = 2 := (Fact.out : finrank ℝ E = 2)
  have hb : Function.Bijective (mvfderiv I f p) := by
    have H : ⇑(mvfderiv I f p) = fun u ↦
        (pseudoInner ℝ (gradient I v p) u, pseudoInner ℝ (gradient I r p) u) := by
      funext u
      rw [inner_gradient_left, inner_gradient_left]
      exact mvfderiv_prodMk_apply (hv.mdifferentiableAt two_ne_zero)
        (hr.mdifferentiableAt two_ne_zero) u
    rw [H]
    exact bijective_pairing_of_null he hn h
  have hi : (mfderiv I 𝓘(ℝ, ℝ × ℝ) f p).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (mvfderiv I f p).toLinearMap hb).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ ↦ rfl⟩
  obtain ⟨s, hs, hso, hps⟩ := mem_nhds_iff.mp
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf)
  exact isLocalDiffeomorphAt_of_isInvertible_mfderiv' hp hso hps
    (fun _ hx ↦ (hs hx).contMDiffWithinAt) hi two_ne_zero

/-- In a normalized null coframe `(dv, dr)`, the differential of the remaining
metric coefficient determines the whole Hessian of `r`. No division by the
squared length of its gradient is needed. -/
lemma hessian_eq_smul_of_null_gradient {v r : M → ℝ} (hc : cov.IsPseudoLeviCivitaConnection)
    (hv : CMDiffAt 2 v p) (hr : CMDiffAt 2 r p)
    (h : ∀ᶠ x in 𝓝 p, pseudoInner ℝ (gradient I v x) (gradient I v x) = 0 ∧
      pseudoInner ℝ (gradient I v x) (gradient I r x) = 1)
    {t : ℝ} (ha : ∀ u, mvfderiv I (fun x ↦ pseudoInner ℝ (gradient I r x) (gradient I r x)) p u =
      t * mvfderiv I r p u) :
    (cov.hessian (trivial I M ℝ) r p : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) =
      (t / 2) • pseudoInnerSL := by
  let N := gradient I v p
  let R := gradient I r p
  have hm := hc.isPseudoMetricCompatible
  obtain ⟨hn, hnr⟩ := h.self_of_nhds
  have hd := cov_null_of_pairing hm hv.mdifferentiableAt_gradient hr.mdifferentiableAt_gradient h
  have hR (u : TangentSpace I p) : pseudoInner ℝ R (cov (gradient I r) p u) =
      t / 2 * pseudoInner ℝ R u := by
    have he := ha u
    rw [hm.mvfderiv_gradient_sq hr, hm.hessian_eq_inner_cov_gradient hr,
      ← inner_gradient_left, real_pseudoInner_comm R (cov (gradient I r) p u)] at he
    linarith
  have hN (u : TangentSpace I p) : pseudoInner ℝ N (cov (gradient I r) p u) =
      t / 2 * pseudoInner ℝ N u := by
    have he := cov.hessian_trivial_symm hc.torsion hv u R
    rw [hm.hessian_eq_inner_cov_gradient hv, hm.hessian_eq_inner_cov_gradient hv, hd, hd,
      real_pseudoInner_smul_left, real_pseudoInner_smul_left, hnr] at he
    have hs := cov.hessian_trivial_symm hc.torsion hr R N
    rw [hm.hessian_eq_inner_cov_gradient hr, hm.hessian_eq_inner_cov_gradient hr,
      real_pseudoInner_comm N (cov (gradient I r) p R),
      real_pseudoInner_comm R (cov (gradient I r) p N), hR, real_pseudoInner_comm N R, hnr] at hs
    rw [hs] at he
    linarith
  ext u w
  have hdim : finrank ℝ (TangentSpace I p) = 2 := (Fact.out : finrank ℝ E = 2)
  have he : cov (gradient I r) p u = (t / 2) • u := by
    apply (bijective_pairing_of_null hdim hn (R := R) (hnr.trans_ne one_ne_zero)).injective
    exact Prod.ext ((hN u).trans (pseudoInner_smul_right _ _ _).symm)
      ((hR u).trans (pseudoInner_smul_right _ _ _).symm)
  rw [hm.hessian_eq_inner_cov_gradient hr, he, real_pseudoInner_smul_left]
  rfl

/-- A function with scalar Hessian on a Lorentzian surface admits an adapted null
coordinate near each regular interior point. A null gradient is allowed. -/
lemma exists_null_coordinates_iff_of_hessian {r : M → ℝ} (hc : cov.IsPseudoLeviCivitaConnection)
    (hp : I.IsInteriorPoint p) (hi : PseudoInnerProductSpace.index (TangentSpace I p) = 1)
    (hr : ContMDiffAt I 𝓘(ℝ) 2 r p)
    (h : ∀ᶠ x in 𝓝 p, ∃ c : ℝ, ∀ u v : TangentSpace I x,
      (cov.hessian (trivial I M ℝ) r x u v : ℝ) = c * pseudoInner ℝ u v) :
    mvfderiv I r p ≠ 0 ↔
    ∃ v : M → ℝ, IsLocalDiffeomorphAt I 𝓘(ℝ, ℝ × ℝ) 2 (fun x ↦ (v x, r x)) p ∧
      ∀ᶠ x in 𝓝 p, ∀ u w : TangentSpace I x,
        pseudoInner ℝ u w = mvfderiv I v x u * mvfderiv I r x w +
          mvfderiv I r x u * mvfderiv I v x w -
          pseudoInner ℝ (gradient I r x) (gradient I r x) *
            (mvfderiv I v x u * mvfderiv I v x w) := by
  refine ⟨fun hne ↦ ?_, fun ⟨_, hv, _⟩ ↦ hv.mvfderiv_snd_ne_zero two_ne_zero⟩
  have hf := (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hr
  obtain ⟨N, hN⟩ := exists_null_pairing (R := gradient I r) hi
    (hr.gradient (n := 1)) (mt gradient_eq_zero_iff.mp hne)
  have hs : ∀ᶠ x in 𝓝 p, MDiffAt (T% N) x ∧
      ∀ u v, pseudoInner ℝ (cov N x u) v = pseudoInner ℝ (cov N x v) u := by
    filter_upwards [hN, hN.eventually_nhds, hf, h] with x hx hx' hfx hh
    obtain ⟨c, hess⟩ := hh
    have hdx := hx.1.mdifferentiableAt one_ne_zero
    have hd := cov_null_of_pairing hc.isPseudoMetricCompatible hdx
      hfx.mdifferentiableAt_gradient (hx'.mono fun _ hy ↦ hy.2)
    have hg (u : TangentSpace I x) : pseudoInner ℝ (N x) (cov (gradient I r) x u) =
        c * pseudoInner ℝ (N x) u := by
      rw [real_pseudoInner_comm (cov (gradient I r) x u) (N x),
        ← hc.isPseudoMetricCompatible.hessian_eq_inner_cov_gradient hfx, hess,
        real_pseudoInner_comm (N x) u]
    refine ⟨hdx, fun u v ↦ ?_⟩
    rw [hd, hd, real_pseudoInner_smul_left, real_pseudoInner_smul_left, hg, hg]
    ring
  obtain ⟨v, -, hv, he⟩ := exists_local_gradient_of_symmetric hc hp hs
  have hp' := hN.self_of_nhds.2
  rw [← he.self_of_nhds] at hp'
  refine ⟨v, isLocalDiffeomorphAt_of_null_pair hp (hv hN.self_of_nhds.1) hr hp'.1
    (hp'.2.trans_ne one_ne_zero), ?_⟩
  filter_upwards [he, hN] with x hx hx'
  intro u w
  have hd : finrank ℝ (TangentSpace I x) = 2 := (Fact.out : finrank ℝ E = 2)
  simp only [← inner_gradient_left, hx]
  exact (inner_eq_null_iff hd).mpr ⟨hx'.2.1, hx'.2.2, rfl⟩ u w

end PseudoRiemannian
