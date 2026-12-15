/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.Gronwall
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.LocallyConstant
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.DivergenceIntegrals
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WaveEnergy.Slab

/-!
# Energy growth for the forced scalar wave equation

The integral form of Grönwall applies directly to a balance with nonnegative outgoing flux.

## i. Overview

The upper comparison function is an absolutely continuous primitive, even when the energy
itself has jumps. The square of the forcing enters with coefficient one.

## ii. Key results

* `le_exp_mul_add_integral_of_sub_le_integral`
* `exists_waveEnergy_le_of_balance`
* `eq_zero_of_wave_balance`
* `waveEnergy_le_exp_mul_add_bulk`

## iii. Table of contents

- A. Energy growth for the forced scalar wave equation

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.Gronwall`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.LocallyConstant`
* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.DivergenceIntegrals`
-/

/-!
## A. Energy growth for the forced scalar wave equation
-/

public section

open Set MeasureTheory Filter PseudoInnerProductSpace Metric Bundle
open scoped Manifold ContDiff Topology

/-- Grönwall for a one-sided integral balance with an integrable production rate.
No differentiability or even continuity of the quantity being bounded is required. -/
lemma le_exp_mul_add_integral_of_sub_le_integral {e p q : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hp : IntervalIntegrable p volume a b)
    (hq : IntervalIntegrable q volume a b) (hq₀ : ∀ t ∈ Ioo a b, 0 ≤ q t)
    (h : ∀ t ∈ Icc a b, e t - e a ≤ ∫ s in a..t, p s)
    (hbound : ∀ᵐ t, t ∈ Ioo a b → p t ≤ C * e t + q t) :
    e b ≤ Real.exp (C * (b - a)) * (e a + ∫ s in a..b, q s) := by
  let r (t : ℝ) := e a + ∫ s in a..t, p s
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ e a) a b :=
    (LipschitzWith.const (e a)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hr : AbsolutelyContinuousOnInterval r a b :=
    hc.add (hp.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have he (t : ℝ) (ht : t ∈ Icc a b) : e t ≤ r t := by
    unfold r
    linarith only [h t ht]
  have hdiff : ∀ᵐ t, t ∈ Ioo a b → deriv r t ≤ C * r t + q t := by
    filter_upwards [hp.ae_hasDerivAt_integral, hbound] with t hd ht hmem
    have hu : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hmem
    have hd' : HasDerivAt r (p t) t := (hd hu a left_mem_uIcc).const_add (e a)
    rw [hd'.deriv]
    exact (ht hmem).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (he t (Ioo_subset_Icc_self hmem)) hC) _)
  have hg := hr.le_exp_integral_mul_add_integral hab
    (intervalIntegrable_const (c := C)) hq hdiff
  have hw : (∫ t in a..b, Real.exp (-(∫ _ in a..t, C)) * q t) ≤ ∫ t in a..b, q t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab
      (hq.continuousOn_mul ?_) hq fun t ht ↦ ?_
    · simp only [intervalIntegral.integral_const, smul_eq_mul]
      fun_prop
    · refine mul_le_of_le_one_left (hq₀ t ht) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
      exact intervalIntegral.integral_nonneg_of_forall ht.1.le fun _ ↦ hC
  have ha : r a = e a := by simp [r]
  have hk : (∫ _ in a..b, C) = C * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [ha, hk] at hg
  exact (he b (right_mem_Icc.mpr hab)).trans
    (hg.trans (mul_le_mul_of_nonneg_left (by gcongr) (Real.exp_pos _).le))

/-- Uniform comparison of continuous homogeneous quadratic functions on a finite-dimensional
tangent bundle above a compact set. Only the denominator has to be positive definite. -/
lemma exists_mul_le_of_pos_tangentBundle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {K : Set M} (hK : IsCompact K) {P Q : TangentBundle I M → ℝ}
    (hP : ∀ v, v.proj ∈ K → ContinuousAt P v) (hQ : ∀ v, v.proj ∈ K → ContinuousAt Q v)
    (hp : ∀ x ∈ K, ∀ (v : TangentSpace I x) (r : ℝ), P ⟨x, r • v⟩ = r ^ 2 * P ⟨x, v⟩)
    (hq : ∀ x ∈ K, ∀ (v : TangentSpace I x) (r : ℝ), Q ⟨x, r • v⟩ = r ^ 2 * Q ⟨x, v⟩)
    (hpos : ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 → 0 < Q ⟨x, v⟩) :
    ∃ C > 0, ∀ x ∈ K, ∀ v : TangentSpace I x, P ⟨x, v⟩ ≤ C * Q ⟨x, v⟩ := by
  let R (c : ℝ) (x : M) := x ∈ K → ∀ v : TangentSpace I x, c * P ⟨x, v⟩ ≤ Q ⟨x, v⟩
  have he : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x ∈ K, R c x := by
    refine hK.eventually_forall_of_forall_eventually ?_
    intro x hx
    let e := trivializationAt E (TangentSpace I) x
    have hx' : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
    let σ : M × E → TangentBundle I M := fun q ↦ ⟨q.1, e.symm q.1 q.2⟩
    let S (z : ℝ × M) (w : E) := z.1 * P (σ (z.2, w)) < Q (σ (z.2, w))
    have hu : ∀ᶠ z in 𝓝 ((0 : ℝ), x), ∀ w ∈ Metric.sphere (0 : E) 1, S z w := by
      refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually ?_
      intro w hw
      have hc : ContinuousAt σ (x, w) := e.continuousOn_symm.continuousAt
        (prod_mem_nhds (e.open_baseSet.mem_nhds hx') univ_mem)
      have ht : Tendsto (fun z : (ℝ × M) × E ↦ σ (z.1.2, z.2)) (𝓝 ((0, x), w))
          (𝓝 (σ (x, w))) :=
        hc.tendsto.comp ((continuous_fst.snd.prodMk continuous_snd).tendsto _)
      have hv : e.symm x w ≠ 0 := by
        intro hz
        have hw' := congrArg Prod.snd (e.apply_mk_symm hx' w)
        rw [hz] at hw'
        have h0 : w = 0 := hw'.symm.trans (map_zero (e.continuousLinearEquivAt ℝ x hx'))
        simp [h0] at hw
      have hl := (continuous_fst.fst.tendsto (((0 : ℝ), x), w)).mul
        ((hP _ hx).tendsto.comp ht)
      exact hl.eventually_lt ((hQ _ hx).tendsto.comp ht)
        (by simpa only [zero_mul] using hpos x hx _ hv)
    filter_upwards [hu, continuous_snd.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hx')] with z hz hzb hy v
    rcases eq_or_ne v 0 with rfl | hv
    · have hp0 := hp z.2 hy 0 0
      have hq0 := hq z.2 hy 0 0
      simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul] at hp0 hq0
      rw [hp0, hq0, mul_zero]
    let L := e.continuousLinearMapAt ℝ z.2
    have hn : 0 < ‖L v‖ := by
      refine norm_pos_iff.mpr fun h ↦ hv ?_
      have heq : e.symmL ℝ z.2 (L v) = v := e.symmL_continuousLinearMapAt hzb v
      rw [h, map_zero] at heq
      exact heq.symm
    have hw : ‖L v‖⁻¹ • L v ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hs : e.symm z.2 (‖L v‖⁻¹ • L v) = ‖L v‖⁻¹ • v := by
      rw [← e.symmL_apply (R := ℝ) hzb, map_smul]
      exact congrArg _ (e.symmL_continuousLinearMapAt hzb v)
    have hlt := hz _ hw
    simp only [S, σ, hs, hp z.2 hy, hq z.2 hy] at hlt
    rw [mul_left_comm] at hlt
    exact (lt_of_mul_lt_mul_left hlt (sq_nonneg _)).le
  obtain ⟨c, hc, h⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c)
    (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨c⁻¹, inv_pos.mpr hc, fun x hx v ↦ (le_inv_mul_iff₀ hc).mpr (h x hx hx v)⟩

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {φ : M → ℝ} {X : Π x : M, TangentSpace I x} {x : M}

/-- The stress sees the trace reversal of the deformation on the gradient. -/
lemma metricInner_scalarFieldStress {V : ℝ → ℝ}
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    metricInner (scalarFieldStress I φ V x) B =
      B (gradient I φ x) (gradient I φ x) -
        (pseudoInner ℝ (gradient I φ x) (gradient I φ x) / 2 + V (φ x)) * metricTrace B := by
  rw [scalarFieldStress, metricInner_sub_left, metricInner_smulRight_left,
    metricInner_smul_left, metricInner_pseudoInnerSL_left]
  rfl

variable [IsLorentzian I M] {u v : TangentSpace I x}

/-- Control of the derivative in the multiplier direction by mixed energy.
The two vectors need neither be unit nor parallel. -/
lemma sq_mvfderiv_le_scalarFieldStress (hu : IsTimelike u) (hv : IsTimelike v)
    (huv : 0 < pseudoInner ℝ u v) :
    mvfderiv I φ x u ^ 2 ≤ 4 * pseudoInner ℝ u v / pseudoInner ℝ v v *
      scalarFieldStress I φ 0 x u v := by
  have h := wickForm_le_scalarFieldStress (φ := φ) (V := 0) hv hu
    (by rwa [real_pseudoInner_comm]) le_rfl
  rw [scalarFieldStress_apply_comm, real_pseudoInner_comm u v] at h
  have hs := sq_le_wickForm (coindex_eq_one x) (α := pseudoInnerSL (𝕜 := ℝ) u)
    (by rw [sharpL_pseudoInnerSL]; exact hu) (gradient I φ x)
  rw [pseudoInnerSL_apply, inner_gradient_right] at hs
  refine hs.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hv, mul_comm _ (pseudoInner ℝ v v)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (4 * _)] at h
  exact h

variable [IsManifold I 2 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- Pointwise inhomogeneous estimate. The deformation bound is a quadratic-form comparison
against the normal's Wick metric. The lapse enters twice in the Young term. -/
lemma wave_production_le {L D F : ℝ}
    (hu : IsTimelike (X x)) (hv : IsTimelike v) (huv : 0 < pseudoInner ℝ (X x) v)
    (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hd : ∀ p : TangentSpace I x, lieDerivativeMetric I X x p p -
      pseudoInner ℝ p p / 2 * metricTrace (lieDerivativeMetric I X x) ≤
        D * wickForm (pseudoInnerSL (𝕜 := ℝ) v) p p) :
    L * (F * mvfderiv I φ x (X x) +
      2⁻¹ * metricInner (scalarFieldStress I φ 0 x) (lieDerivativeMetric I X x)) ≤
      (L ^ 2 * pseudoInner ℝ (X x) v / pseudoInner ℝ v v +
        2 * L * D * pseudoInner ℝ (X x) v / pseudoInner ℝ (X x) (X x)) *
        scalarFieldStress I φ 0 x (X x) v + F ^ 2 := by
  have hs := sq_mvfderiv_le_scalarFieldStress (φ := φ) hu hv huv
  have hw := wickForm_le_scalarFieldStress (φ := φ) (V := 0) hu hv huv le_rfl
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hw
  have hwd := hd (gradient I φ x)
  have hw' := (le_div_iff₀' hu).mpr hw
  have hk := hwd.trans (mul_le_mul_of_nonneg_left hw' hD)
  rw [metricInner_scalarFieldStress, Pi.zero_apply, add_zero]
  simp only [div_eq_mul_inv] at hs hk ⊢
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg L), mul_le_mul_of_nonneg_left hk hL,
    sq_nonneg (2 * F - L * mvfderiv I φ x (X x))]

omit [IsLorentzian I M] in
/-- The trace of the deformation is twice the divergence, in any signature. -/
lemma metricTrace_lieDerivativeMetric
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hX : MDiffAt (T% X) x) :
    metricTrace (lieDerivativeMetric I X x) = 2 * cov.divergence X x := by
  let A := (pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) ∘L cov X x
  have ht : metricTrace (lieDerivativeMetric I X x - A) = metricTrace A := by
    refine metricTrace_eq_of_apply_eq fun u v ↦ ?_
    rw [sub_apply, sub_apply,
      lieDerivativeMetric_eq_cov hcov.isPseudoMetricCompatible hcov.torsion hX,
      real_pseudoInner_comm (cov X x v) u]
    exact add_sub_cancel_left _ _
  have he : (sharpL (TangentSpace I x)).comp A = cov X x := by
    ext v
    exact sharpL_pseudoInnerSL _
  rw [metricTrace_sub, metricTrace_eq_trace_sharpL A, he] at ht
  rw [CovariantDerivative.divergence_apply]
  linarith

/-- On a compact set the trace-reversed deformation is bounded above by a multiple of the
Wick form of any continuous timelike observer. No differentiability of the observer is used. -/
lemma exists_le_wickForm_lieDerivativeMetric [T2Space M]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) {K : Set M} (hK : IsCompact K)
    (hX : ∀ x ∈ K, CMDiffAt 1 (T% X) x) {N : Π x : M, TangentSpace I x}
    (hN : ∀ x ∈ K, CMDiffAt 0 (T% N) x) (ht : ∀ x ∈ K, IsTimelike (N x)) :
    ∃ D > 0, ∀ x ∈ K, ∀ p : TangentSpace I x, lieDerivativeMetric I X x p p -
      pseudoInner ℝ p p / 2 * metricTrace (lieDerivativeMetric I X x) ≤
        D * wickForm (pseudoInnerSL (𝕜 := ℝ) (N x)) p p := by
  let P (p : TangentBundle I M) := 2 * pseudoInner ℝ (cov X p.1 p.2) p.2 -
    pseudoInner ℝ p.2 p.2 * cov.divergence X p.1
  let Q (p : TangentBundle I M) := wickForm (pseudoInnerSL (𝕜 := ℝ) (N p.1)) p.2 p.2
  have : IsManifold I (0 + 2) M := by rw [zero_add]; infer_instance
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) := by
    rw [zero_add]; infer_instance
  have : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
    rw [zero_add]; infer_instance
  have : CovariantDerivative.ContMDiffCovariantDerivative cov 0 := hcov.contMDiffCovariantDerivative
  have hc := FiberBundle.continuous_proj E (TangentSpace I : M → Type _)
  have hg := continuous_pseudoInner_self_tangentBundle (I := I) (M := M)
  have hP (p : TangentBundle I M) (hp : p.proj ∈ K) : ContinuousAt P p := by
    have hA := cov.contMDiffAt (n := 0) (hX _ hp) (by simp)
    have hD := cov.contMDiffAt_divergence (n := 0) (hX _ hp) (by simp)
    have hb : ContMDiffAt I.tangent I 0 (fun q : TangentBundle I M ↦ q.1) p :=
      (contMDiff_zero_iff.mpr hc).contMDiffAt
    have hB := ContMDiffAt.clm_bundle_apply (b := fun q : TangentBundle I M ↦ q.1)
      (v := fun q ↦ q.2) (ϕ := fun q ↦ cov X q.1) (hA.comp p hb) contMDiffAt_id
    have hG := ContMDiffAt.pseudoInner_bundle (IB := I) (b := fun q : TangentBundle I M ↦ q.1)
      (w := fun q ↦ q.2) (v := fun q ↦ cov X q.1 q.2) hB contMDiffAt_id
    exact (continuousAt_const.mul hG.continuousAt).sub
      (hg.continuousAt.mul (hD.continuousAt.comp hc.continuousAt))
  have hQ (p : TangentBundle I M) (hp : p.proj ∈ K) : ContinuousAt Q p := by
    have hN' : ContMDiffAt I.tangent I.tangent 0
        (fun q : TangentBundle I M ↦ (⟨q.1, N q.1⟩ : TangentBundle I M)) p :=
      (hN _ hp).comp p (contMDiff_zero_iff.mpr hc).contMDiffAt
    have hG := ContMDiffAt.pseudoInner_bundle (IB := I) (b := fun q : TangentBundle I M ↦ q.1)
      (w := fun q ↦ q.2) (v := fun q ↦ N q.1) hN' contMDiffAt_id
    have hNN := hg.continuousAt.comp hN'.continuousAt
    simp only [Q, wickForm_apply, sharpL_pseudoInnerSL]
    exact (hNN.neg.mul hg.continuousAt).add
      (continuousAt_const.mul (hG.continuousAt.mul hG.continuousAt))
  obtain ⟨D, hD, h⟩ := exists_mul_le_of_pos_tangentBundle hK hP hQ
    (fun x _ v r ↦ by
      simp only [P, map_smul, real_pseudoInner_smul_left, pseudoInner_smul_right]
      ring)
    (fun x _ v r ↦ by simp only [Q, map_smul, smul_apply, smul_eq_mul]; ring)
    (fun x hx v hv ↦ wickForm_pos (coindex_eq_one x)
      (by rw [sharpL_pseudoInnerSL]; exact ht x hx) hv)
  refine ⟨D, hD, fun x hx p ↦ ?_⟩
  have hd := (hX x hx).mdifferentiableAt one_ne_zero
  rw [metricTrace_lieDerivativeMetric hcov hd,
    lieDerivativeMetric_eq_cov hcov.isPseudoMetricCompatible hcov.torsion hd,
    real_pseudoInner_comm (cov X x p) p]
  have hh := h x hx p
  dsimp only [P, Q] at hh
  linarith only [hh]

/-- Uniform production bound for every scalar field and every source on a compact set.
The constant depends only on the deformation, the observer, the lapse and the multiplier. -/
lemma exists_wave_production_le [T2Space M]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) {K : Set M} (hK : IsCompact K)
    (hX : ∀ x ∈ K, CMDiffAt 1 (T% X) x) {N : Π x : M, TangentSpace I x}
    (hN : ∀ x ∈ K, CMDiffAt 0 (T% N) x) (ht : ∀ x ∈ K, IsTimelike (N x))
    (hu : ∀ x ∈ K, IsFutureTimelike (N x) (X x))
    {L : M → ℝ} (hL : ContinuousOn L K) (hL₀ : ∀ x ∈ K, 0 ≤ L x) :
    ∃ C ≥ 0, ∀ x ∈ K, ∀ (ψ : M → ℝ) (F : ℝ),
      L x * (F * mvfderiv I ψ x (X x) +
        2⁻¹ * metricInner (scalarFieldStress I ψ 0 x) (lieDerivativeMetric I X x)) ≤
        C * scalarFieldStress I ψ 0 x (X x) (N x) + F ^ 2 := by
  obtain ⟨D, hD, hd⟩ := exists_le_wickForm_lieDerivativeMetric hcov hK hX hN ht
  have hc : ContinuousOn (T% X) K := fun x hx ↦ (hX x hx).continuousAt.continuousWithinAt
  have hn : ContinuousOn (T% N) K := fun x hx ↦ (hN x hx).continuousAt.continuousWithinAt
  have hx := continuousOn_pseudoInner_field hn hc
  have h₁ := ((hL.pow 2).mul hx).div (continuousOn_pseudoInner_field hn hn)
    (fun x hx ↦ (ht x hx).ne')
  have h₂ := ((((continuousOn_const (c := (2 : ℝ))).mul hL).mul
    (continuousOn_const (c := D))).mul hx).div (continuousOn_pseudoInner_field hc hc)
      (fun x hx ↦ (hu x hx).1.ne')
  obtain ⟨B, hB⟩ := hK.bddAbove_image (h₁.add h₂)
  refine ⟨max B 0, le_max_right _ _, fun x hx ψ F ↦ ?_⟩
  have h := hu x hx
  have he : 0 ≤ scalarFieldStress I ψ 0 x (X x) (N x) :=
    nonnegOnTimelikePairs_scalarFieldStress le_rfl _ _ h.1 (ht x hx) h.2
  exact (wave_production_le (φ := ψ) (F := F) h.1 (ht x hx) h.2 (hL₀ x hx) hD.le
    (hd x hx)).trans (add_le_add_left (mul_le_mul_of_nonneg_right
      ((hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)) he) _)

omit [IsLorentzian I M] in
/-- The exponentially weighted multiplier absorbs the deformation and the mixed source term.
Here `L` is the lapse, so `L grad τ` is the normal. -/
lemma wave_production_exp_le
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hφ : CMDiffAt 2 φ x)
    (hX : CMDiffAt 1 (T% X) x) {τ : M → ℝ} (hτ : CMDiffAt 1 τ x)
    {C a b F L : ℝ} (hC : 0 ≤ C) (ha : a ≤ τ x) (hL : 0 < L)
    (hwave : laplacian I φ x = F)
    (hp : L * (F * mvfderiv I φ x (X x) +
        2⁻¹ * metricInner (scalarFieldStress I φ 0 x) (lieDerivativeMetric I X x)) ≤
      C * scalarFieldStress I φ 0 x (X x) (L • gradient I τ x) + F ^ 2) :
    let Y := (fun z ↦ Real.exp (C * (b - τ z))) • X
    F * mvfderiv I φ x (Y x) +
      2⁻¹ * metricInner (scalarFieldStress I φ 0 x) (lieDerivativeMetric I Y x) ≤
      Real.exp (C * (b - a)) * (F ^ 2 / L) := by
  let w (s : ℝ) := Real.exp (C * (b - s))
  let W := w ∘ τ
  let J := waveCurrent I φ 0 X
  have hd : HasDerivAt w (w (τ x) * (-C)) (τ x) := by
    simpa [w] using (((hasDerivAt_id' (τ x)).const_sub b).const_mul C).exp
  have hW : MDiffAt W x := hd.differentiableAt.comp_mdifferentiableAt
    (hτ.mdifferentiableAt one_ne_zero)
  have he : waveCurrent I φ 0 (W • X) = W • J := by
    funext y
    have h₁ : (W • X) y = W y • X y := rfl
    have h₂ : (W • J) y = W y • J y := rfl
    rw [h₂, waveCurrent, h₁, map_smul, map_smul]
    rfl
  have hJ : MDiffAt (T% J) x :=
    (contMDiffAt_waveCurrent hφ (V := 0) contMDiffAt_const hX).mdifferentiableAt one_ne_zero
  have hdJ := divergence_waveCurrent hcov hφ (V := 0) (by fun_prop)
    (hW.smul_section (hX.mdifferentiableAt one_ne_zero))
  have hdW : mvfderiv I W x (J x) =
      W x * (-C) * scalarFieldStress I φ 0 x (X x) (gradient I τ x) := by
    have hh := mvfderiv_comp_apply_eq_deriv_mul hd.differentiableAt
      (hτ.mdifferentiableAt one_ne_zero) (J x)
    rw [hd.deriv, ← inner_gradient_right τ x (J x), inner_waveCurrent_left] at hh
    exact hh
  rw [he, cov.divergence_smul hJ hW, hdW, hwave] at hdJ
  have hd₀ := divergence_waveCurrent hcov hφ (V := 0) (by fun_prop)
    (hX.mdifferentiableAt one_ne_zero)
  rw [hwave] at hd₀
  simp only [deriv_zero, Pi.zero_apply, sub_zero] at hdJ hd₀
  rw [map_smul, smul_eq_mul] at hp
  have hw : W x ≤ Real.exp (C * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left ha b) hC)
  have hw₀ : 0 ≤ W x := (Real.exp_pos _).le
  refine le_trans (le_of_eq hdJ.symm) ?_
  unfold J
  rw [hd₀, ← mul_div_assoc, le_div_iff₀ hL]
  linarith only [mul_le_mul_of_nonneg_left hp hw₀, mul_le_mul_of_nonneg_right hw (sq_nonneg F)]

section Slices

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {k : ℕ} [Fact (Module.finrank ℝ E₀ = k)] {a b : ℝ}
  {f : ℝ → M₀ → M} {N : Π x : M, TangentSpace I x} {F L : M → ℝ}
  {σ : ℝ → Π y : M₀, Module.AbsDensity ℝ (TangentSpace I₀ y) ℝ (Fin k)}

local notation "energyFor" ψ:max t:max =>
  waveEnergy I I₀ ψ 0 X (f t) (fun y ↦ N (f t y)) (σ t)
local notation "rateFor" ψ:max G:max t:max => fun y ↦
  (L (f t y) * (G (f t y) * mvfderiv I ψ (f t y) (X (f t y)) +
    2⁻¹ * metricInner (scalarFieldStress I ψ 0 (f t y)) (lieDerivativeMetric I X (f t y)))) •
      σ t y
local notation "sourceFor" G:max t:max => fun y ↦ (G (f t y) ^ 2) • σ t y

omit [IsLorentzian I M] in
/-- Grönwall estimate from the slice balance, allowing a nonnegative outgoing loss.
The time integral of the forcing uses the slice measure without the lapse. -/
lemma waveEnergy_le_of_balance
    {C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Ioo a b, ∀ y, ∀ (ψ : M → ℝ) (G : ℝ),
      L (f t y) * (G * mvfderiv I ψ (f t y) (X (f t y)) +
        2⁻¹ * metricInner (scalarFieldStress I ψ 0 (f t y)) (lieDerivativeMetric I X (f t y))) ≤
        C * scalarFieldStress I ψ 0 (f t y) (X (f t y)) (N (f t y)) + G ^ 2)
    (hσ : ∀ t ∈ Ioo a b, ∀ y w, 0 ≤ σ t y w)
    (he : ∀ t ∈ Ioo a b, Manifold.DensityIntegrable I₀
      (waveEnergyDensity I φ 0 X (f t) (fun y ↦ N (f t y)) (σ t)))
    (hp : ∀ t ∈ Ioo a b, Manifold.DensityIntegrable I₀ (rateFor φ F t))
    (hq : ∀ t ∈ Ioo a b, Manifold.DensityIntegrable I₀ (sourceFor F t))
    (hpi : IntervalIntegrable (fun t ↦ Manifold.densityIntegral I₀ (rateFor φ F t)) volume a b)
    (hqi : IntervalIntegrable (fun t ↦ Manifold.densityIntegral I₀ (sourceFor F t)) volume a b)
    {loss : ℝ → ℝ} (hloss : ∀ t ∈ Icc a b, 0 ≤ loss t)
    (hbal : ∀ t ∈ Icc a b, energyFor φ t - energyFor φ a + loss t =
      ∫ s in a..t, Manifold.densityIntegral I₀ (rateFor φ F s)) :
    energyFor φ b ≤ Real.exp (C * (b - a)) *
      (energyFor φ a + ∫ s in a..b, Manifold.densityIntegral I₀ (sourceFor F s)) := by
  refine le_exp_mul_add_integral_of_sub_le_integral (e := fun t ↦ energyFor φ t)
    hab hC hpi hqi (fun t ht ↦ Manifold.densityIntegral_nonneg I₀ fun y w ↦ ?_)
      (fun t ht ↦ (le_add_of_nonneg_right (hloss t ht)).trans_eq (hbal t ht))
      (Eventually.of_forall fun t ht ↦ ?_)
  · rw [Module.Density.smul_apply, smul_eq_mul]
    exact mul_nonneg (sq_nonneg _) (hσ t ht y w)
  · obtain ⟨hi, ha⟩ := Manifold.densityIntegrable_add_and_densityIntegral_add I₀
      ((he t ht).const_smul I₀ C) (hq t ht)
    rw [Manifold.densityIntegral_const_smul, smul_eq_mul] at ha
    unfold waveEnergy
    rw [← ha]
    refine Manifold.densityIntegral_mono I₀ (hp t ht) hi fun y w ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, waveEnergyDensity, Module.Density.smul_apply,
      Module.Density.add_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hbound t ht y φ (F (f t y))) (hσ t ht y w)).trans_eq
      (by ring)

/-- A compact slab admits one growth constant for all balanced fields, sources,
nonnegative outgoing losses and intermediate times. The choice of constant uses only
the ambient geometry, the lapse, the observer and the multiplier. -/
lemma exists_waveEnergy_le_of_balance [T2Space M]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) {K : Set M} (hK : IsCompact K)
    (hX : ∀ x ∈ K, CMDiffAt 1 (T% X) x) (hN : ∀ x ∈ K, CMDiffAt 0 (T% N) x)
    (ht : ∀ x ∈ K, IsTimelike (N x)) (hu : ∀ x ∈ K, IsFutureTimelike (N x) (X x))
    (hL : ContinuousOn L K) (hL₀ : ∀ x ∈ K, 0 ≤ L x)
    (hf : ∀ t ∈ Ioo a b, ∀ y, f t y ∈ K)
    (hab : a ≤ b) :
    ∃ C ≥ 0, ∀ (ψ G : M → ℝ) (loss : ℝ → ℝ),
      (∀ t ∈ Ioo a b, ∀ y w, 0 ≤ σ t y w) →
      (∀ t ∈ Ioo a b, Manifold.DensityIntegrable I₀
        (waveEnergyDensity I ψ 0 X (f t) (fun y ↦ N (f t y)) (σ t))) →
      (∀ t ∈ Ioo a b, Manifold.DensityIntegrable I₀ (rateFor ψ G t)) →
      (∀ t ∈ Ioo a b, Manifold.DensityIntegrable I₀ (sourceFor G t)) →
      (IntervalIntegrable (fun t ↦ Manifold.densityIntegral I₀ (rateFor ψ G t)) volume a b) →
      (IntervalIntegrable (fun t ↦ Manifold.densityIntegral I₀ (sourceFor G t)) volume a b) →
      (∀ t ∈ Icc a b, 0 ≤ loss t) →
      (∀ t ∈ Icc a b, energyFor ψ t - energyFor ψ a + loss t =
        ∫ s in a..t, Manifold.densityIntegral I₀ (rateFor ψ G s)) →
      ∀ t ∈ Icc a b, energyFor ψ t ≤ Real.exp (C * (t - a)) *
        (energyFor ψ a + ∫ s in a..t, Manifold.densityIntegral I₀ (sourceFor G s)) := by
  obtain ⟨C, hC, hbound⟩ := exists_wave_production_le hcov hK hX hN ht hu hL hL₀
  refine ⟨C, hC, ?_⟩
  intro ψ G loss hσ he hp hq hpi hqi hloss hbal t ht'
  have hs : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht'.2
  have hs' : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht'.2
  have hi : uIcc a t ⊆ uIcc a b := by rw [uIcc_of_le ht'.1, uIcc_of_le hab]; exact hs'
  exact waveEnergy_le_of_balance (F := G) (X := X) (φ := ψ) (f := f) (N := N)
    (L := L) (σ := σ) (loss := loss) ht'.1 hC
    (fun s hst w ↦ hbound _ (hf s (hs hst) w)) (fun s hst ↦ hσ s (hs hst))
    (fun s hst ↦ he s (hs hst)) (fun s hst ↦ hp s (hs hst)) (fun s hst ↦ hq s (hs hst))
    (hpi.mono_set hi) (hqi.mono_set hi)
    (fun s hst ↦ hloss s (hs' hst)) (fun s hst ↦ hbal s (hs' hst))

/-- Zero initial differential and zero source force constancy on each preconnected open
region covered by the slices of a balance with nonnegative outgoing loss. One point of
zero trace in its closure fixes the constant. -/
lemma eq_zero_of_wave_balance [T2Space M]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsPseudoLeviCivitaConnection) {K U : Set M} (hK : IsCompact K)
    (hX : ∀ x ∈ K, CMDiffAt 1 (T% X) x) (hN : ∀ x ∈ K, CMDiffAt 0 (T% N) x)
    (ht : ∀ x ∈ K, IsTimelike (N x)) (hu : ∀ x ∈ K, IsFutureTimelike (N x) (X x))
    (hL : ContinuousOn L K) (hL₀ : ∀ x ∈ K, 0 ≤ L x)
    (hf : ∀ t ∈ Ioo a b, ∀ y, f t y ∈ K)
    (hσ : ∀ t ∈ Ioo a b, ∀ y w, 0 ≤ σ t y w)
    (he : ∀ t ∈ Ioo a b, Manifold.DensityIntegrable I₀
      (waveEnergyDensity I φ 0 X (f t) (fun y ↦ N (f t y)) (σ t)))
    (hzero : F = 0)
    (hp : ∀ t ∈ Ioo a b, Manifold.DensityIntegrable I₀ (rateFor φ F t))
    (hpi : IntervalIntegrable (fun t ↦ Manifold.densityIntegral I₀ (rateFor φ F t)) volume a b)
    {loss : ℝ → ℝ} (hloss : ∀ t ∈ Icc a b, 0 ≤ loss t)
    (hbal : ∀ t ∈ Icc a b, energyFor φ t - energyFor φ a + loss t =
      ∫ s in a..t, Manifold.densityIntegral I₀ (rateFor φ F s))
    (hd : ∀ y, mvfderiv I φ (f a y) = 0) (hU : IsOpen U) (hc : IsPreconnected U)
    (hφ : MDifferentiableOn I 𝓘(ℝ) φ U)
    (hcover : ∀ x ∈ U, ∃ t ∈ Ioo a b, ∃ y, f t y = x ∧ σ t y ≠ 0 ∧
      ContinuousWithinAt (Manifold.chartDensity I₀
        (waveEnergyDensity I φ 0 X (f t) (fun z ↦ N (f t z)) (σ t)) y)
        (range I₀) (extChartAt I₀ y y))
    {z : M₀} (hz : f a z ∈ closure U) (hcont : ContinuousAt φ (f a z)) (hz₀ : φ (f a z) = 0) :
    ∀ x ∈ U, φ x = 0 := by
  subst F
  have hinit : energyFor φ a = 0 := by
    have h : waveEnergyDensity I φ 0 X (f a) (fun y ↦ N (f a y)) (σ a) = 0 := by
      funext y
      simp [waveEnergyDensity, scalarFieldStress_apply, hd, gradient_eq_zero_iff.mpr (hd y)]
    rw [waveEnergy, h, Manifold.densityIntegral_zero]
  have hq (s : ℝ) : (fun y ↦ ((0 : M → ℝ) (f s y) ^ 2) • σ s y) = 0 := by
    funext y
    simp
  have hder : ∀ x ∈ U, mfderiv I 𝓘(ℝ) φ x = 0 := by
    intro x hx
    obtain ⟨t, htab, y, rfl, hy, hcy⟩ := hcover x hx
    obtain ⟨C, _, hest⟩ := exists_waveEnergy_le_of_balance (σ := σ) hcov hK hX hN ht hu
      hL hL₀ hf (htab.1.trans htab.2).le
    have h := hest φ 0 loss hσ he hp
      (by intro s _; rw [hq]; exact Manifold.densityIntegrable_zero I₀) hpi
      (by simp only [hq, Manifold.densityIntegral_zero]; exact intervalIntegrable_const)
      hloss hbal t (Ioo_subset_Icc_self htab)
    have hle : energyFor φ t ≤ 0 := by
      simp only [hq, Manifold.densityIntegral_zero, hinit] at h
      simpa using h
    exact mvfderiv_eq_zero_iff.mp (mvfderiv_eq_zero_of_waveEnergy_nonpos
      (fun _ ↦ le_rfl) (fun w ↦ ht _ (hf t htab w)) (fun w ↦ hu _ (hf t htab w))
      (hσ t htab) (he t htab) hle hy hcy)
  obtain ⟨c, hconst⟩ := hU.exists_is_const_of_mfderiv_eq_zero hc hφ hder
  have : NeBot (𝓝[U] (f a z)) := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hcz : φ (f a z) = c :=
    tendsto_nhds_unique (hcont.continuousWithinAt (s := U)).tendsto
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ (hconst y hy).symm))
  exact fun x hx ↦ (hconst x hx).trans (hcz.symm.trans hz₀)

end Slices

section CompactSlab

open Classical Module

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [BoundarylessManifold I M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {A K Z : Set M} {f : M₀ → M} {n : Π y : M₀, TangentSpace I (f y)}
  {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
  {o : M₀ → Orientation ℝ E₀ (Fin k)} {S₀ S₁ : Set M₀}
  {τ L : M → ℝ} {a b : ℝ}

local notation "dvol" => Manifold.volumeDensity (n := k + 1) I
  (fun x ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x))
local notation "face" S:max => fun y ↦
  ite (y ∈ S) (hypersurfaceDensity (k := k) I I₀ f y) 0
local notation "bulk" G:max => fun x ↦ ite (x ∈ A) (((G x) ^ 2 / L x) • dvol x) 0

/-- Slab estimate directly from the wave equation, using the integrating factor on spacetime.
The support of the differential misses the lateral face. The constant is chosen before
the field and forcing. With lapse `L` the bulk measure is `dvol / L`. -/
lemma waveEnergy_le_exp_mul_add_bulk (hcov : cov.IsPseudoLeviCivitaConnection)
    (hK : IsClosed K)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, MeasureTheory.Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hX : ∀ x ∈ A ∩ K, CMDiffAt 1 (T% X) x)
    (hτ : ∀ x ∈ A ∩ K, CMDiffAt 1 τ x)
    (hL : ∀ x ∈ A ∩ K, CMDiffAt 0 L x) (hL₀ : ∀ x ∈ A, 0 < L x)
    (ht : ∀ x ∈ A ∩ K, IsTimelike (L x • gradient I τ x))
    (hu : ∀ x ∈ A ∩ K, IsFutureTimelike (L x • gradient I τ x) (X x))
    (ha : ∀ x ∈ A ∩ K, a ≤ τ x) (ha₀ : ∀ y ∈ S₀, τ (f y) = a)
    (hb₁ : ∀ y ∈ S₁, τ (f y) = b)
    (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcover : ∀ x₀ : M, MeasureTheory.Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, MeasureTheory.Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (hdis : Disjoint S₀ S₁)
    (hn : ∀ y ∈ S₀ ∪ S₁, pseudoInner ℝ (n y) (n y) = 1)
    (hperp : ∀ y ∈ S₀ ∪ S₁, ∀ w, pseudoInner ℝ (n y) (mfderiv I₀ I f y w) = 0)
    (hs : ∀ y ∈ S₀ ∪ S₁, ∀ w : Fin k → E₀, (o y).frameSign w =
      (if y ∈ S₀ then (-1 : ℝ) else 1) * (ĩ y (o y)).frameSign
        (Fin.cons (n y) fun i ↦ mfderiv I₀ I f y (w i)))
    (hlat : ∀ y ∉ S₀ ∪ S₁, f y ∉ K) :
    ∃ C ≥ 0, ∀ (ψ F : M → ℝ), (∀ x ∉ K, mvfderiv I ψ x = 0) →
      (∀ x ∈ A ∩ K, CMDiffAt 2 ψ x) → (∀ x ∈ A ∩ K, laplacian I ψ x = F x) →
      Manifold.DensityIntegrable I₀ (waveEnergyDensity I ψ 0 X f n (face S₀)) →
      Manifold.DensityIntegrable I₀ (waveEnergyDensity I ψ 0 X f n (face S₁)) →
      Manifold.DensityIntegrable I (bulk F) →
      waveEnergy I I₀ ψ 0 X f n (face S₁) ≤ Real.exp (C * (b - a)) *
        (waveEnergy I I₀ ψ 0 X f n (face S₀) + Manifold.densityIntegral I (bulk F)) := by
  let N := L • gradient I τ
  have hn' (x : M) (hx : x ∈ A ∩ K) : CMDiffAt 0 (T% N) x := by
    have hg : CMDiffAt 0 (T% (gradient I τ)) x := (hτ x hx).gradient (n := 0)
    exact (hL x hx).smul_section hg
  obtain ⟨C, hC, hbound⟩ := exists_wave_production_le hcov hc hX hn' ht hu
    (L := L) (fun x hx ↦ (hL x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hL₀ x hx.1).le)
  refine ⟨C, hC, ?_⟩
  intro ψ F hψK hψ hwave h₀ h₁ hF
  let W (x : M) := Real.exp (C * (b - τ x))
  let B := Real.exp (C * (b - a))
  let Y := W • X
  have hY (x : M) (hx : x ∈ A ∩ K) : CMDiffAt 1 (T% Y) x := by
    have hw : ContDiffAt ℝ 1 (fun t ↦ Real.exp (C * (b - t))) (τ x) := by fun_prop
    exact (hw.comp_contMDiffAt (hτ x hx)).smul_section (hX x hx)
  have he (S : Set M₀) (c : ℝ) (hs : ∀ y ∈ S, W (f y) = c) :
      waveEnergyDensity I ψ 0 Y f n (face S) = c • waveEnergyDensity I ψ 0 X f n (face S) := by
    funext y
    by_cases hy : y ∈ S
    · have hY' : Y (f y) = W (f y) • X (f y) := rfl
      rw [waveEnergyDensity, Pi.smul_apply, waveEnergyDensity, hY', hs y hy,
        map_smul, smul_apply, smul_eq_mul, smul_smul]
    · simp [waveEnergyDensity, hy]
  have he₀ := he S₀ B fun y hy ↦ by simp [W, B, ha₀ y hy]
  have he₁ := he S₁ 1 fun y hy ↦ by simp [W, hb₁ y hy]
  rw [one_smul] at he₁
  have hz : (fun y ↦ if y ∈ S₀ ∪ S₁ then 0 else
      fluxDensity I I₀ (waveCurrent I ψ 0 Y) f ĩ o y) = 0 := by
    funext y
    by_cases hy : y ∈ S₀ ∪ S₁
    · rw [ite_eq_left hy]; rfl
    have hd := hψK (f y) (hlat y hy)
    have hJ : waveCurrent I ψ 0 Y (f y) = 0 := by
      have ht' : scalarFieldStress I ψ 0 (f y) (Y (f y)) = 0 := by
        ext u
        simp [scalarFieldStress_apply, hd, gradient_eq_zero_iff.mpr hd]
      rw [waveCurrent, ht', map_zero]
    rw [ite_eq_right hy]
    refine Module.Density.ext fun w ↦ ?_
    rw [fluxDensity, DifferentialForm.orientedDensity_apply]
    simp only [DifferentialForm.pullback, hJ]
    have hη : ContinuousAlternatingMap.curryLeft (E := E) (F := ℝ)
        (DifferentialForm.ofDensity I dvol (f y) (ĩ y (o y))) (0 : TangentSpace I (f y)) =
        0 := map_zero _
    rw [hη]
    exact smul_zero _
  have hbal := waveEnergy_sub_add_flux (X := Y) (F := F) (o := o) (n := n) hcov hK hψK
    hA hc hZ hψ hY hf hfi hfr hcover hout hdis hn hperp hs
    (by rw [he₀]; exact h₀.const_smul I₀ B) (by rw [he₁]; exact h₁)
    (by rw [hz]; exact Manifold.densityIntegrable_zero I₀) hwave
  unfold waveEnergy at hbal ⊢
  rw [he₁, he₀, hz, Manifold.densityIntegral_zero, add_zero,
    Manifold.densityIntegral_const_smul, smul_eq_mul] at hbal
  rw [mul_add, add_comm, ← sub_le_iff_le_add, hbal]
  let ρ : Π x : M, AbsDensity ℝ (TangentSpace I x) ℝ (Fin (k + 1)) := fun x ↦
    if x ∈ A then
    (F x * mvfderiv I ψ x (Y x) +
      2⁻¹ * metricInner (scalarFieldStress I ψ 0 x) (lieDerivativeMetric I Y x)) • dvol x else 0
  have hpos (x : M) (w : Fin (k + 1) → TangentSpace I x) : 0 ≤ (bulk F) x w := by
    dsimp only
    split_ifs with hx
    · rw [Module.Density.smul_apply, smul_eq_mul]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (hL₀ _ hx).le)
        (Manifold.volumeDensity_nonneg I _ x w)
    exact le_rfl
  by_cases hi : Manifold.DensityIntegrable I ρ
  · rw [← smul_eq_mul, ← Manifold.densityIntegral_const_smul]
    refine Manifold.densityIntegral_mono I hi (hF.const_smul I B) fun x w ↦ ?_
    simp only [Pi.smul_apply]
    split_ifs with hx
    · by_cases hk : x ∈ K
      · have hx' : x ∈ A ∩ K := ⟨hx, hk⟩
        rw [Module.Density.smul_apply, smul_smul, Module.Density.smul_apply, smul_eq_mul,
          smul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (wave_production_exp_le (b := b) hcov (hψ x hx') (hX x hx') (hτ x hx') hC
            (ha x hx') (hL₀ x hx) (hwave x hx') (hbound x hx' ψ (F x)))
          (Manifold.volumeDensity_nonneg I _ x w)
      · have hd := hψK x hk
        have hzero : scalarFieldStress I ψ 0 x = 0 := by
          ext u v
          simp [scalarFieldStress_apply, hd, gradient_eq_zero_iff.mpr hd]
        rw [hd, hzero, metricInner_zero_left, zero_apply, mul_zero, mul_zero, add_zero,
          Module.Density.smul_apply, smul_eq_mul, zero_mul,
          Module.Density.smul_apply, smul_eq_mul]
        have h := hpos x w
        dsimp only at h
        rw [ite_eq_left hx] at h
        exact mul_nonneg (Real.exp_pos _).le h
    · rw [smul_zero]
  · have hz' : Manifold.densityIntegral I ρ = 0 := by
      rw [Manifold.densityIntegral, dite_eq_right hi]
    rw [hz']
    exact mul_nonneg (Real.exp_pos _).le (Manifold.densityIntegral_nonneg I hpos)

end CompactSlab

end PseudoRiemannian
