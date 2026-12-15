/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Deriv.MeanValue
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NormalCoordinates
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LengthComparison

/-!
# Proper time in normal neighbourhoods

Let `p` be a point of coindex one and `Φ` be `exp_p` restricted to a ball around `0` in `T_pM` on
which it is a partial diffeomorphism.

## i. Overview

A `C¹` curve `γ` from `p` in the image of `Φ`, timelike at
its start and causal afterwards, stays timelike in normal coordinates: `Φ⁻¹ ∘ γ` is timelike after
the start (O'Neill, Lemma 5.33). Its Lorentzian length is at most `√⟪w, w⟫`, the length of the
radial geodesic to its endpoint `Φ w` (the inequality of O'Neill, Proposition 5.34). This
includes every timelike curve, and no time orientation is used.

The containment is proved rather than assumed: the signed squared radius is initially positive,
and an interior maximum above zero would contradict the nonzero pairing of a timelike gradient
with a causal velocity.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`.

**Implementation notes**

O'Neill proves Lemma 5.33 and Proposition 5.34 for piecewise smooth timelike curves in any normal
neighbourhood, and Proposition 5.34 includes the uniqueness of the longest curve up to
reparametrization. Here the curves are `C¹`, the neighbourhood is the image of a ball, and only the
inequality is proved; on the other hand the curve need only be timelike at its start and causal
afterwards.

## ii. Key results

* `IsPseudoLeviCivitaConnection.exists_partialDiffeomorph_exp_length_le_of_isTimelike`: the radial
  geodesic is at least as long as every initially timelike causal curve from `p` in the image of
  the ball.

## iii. Table of contents

- A. Proper time in normal neighbourhoods

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 5.33 and Proposition 5.34.
-/

/-!
## A. Proper time in normal neighbourhoods
-/

open Set Filter Metric ContinuousLinearMap NormedSpace PseudoRiemannian
open scoped Manifold ContDiff Topology

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [BoundarylessManifold I M] [IsManifold I 2 M]
  {n : ℕ∞} [IsManifold I (n + 2) M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [cov.ContMDiffCovariantDerivative n]

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

/-- Proper time in a normal neighbourhood (O'Neill, Lemma 5.33 and the inequality of
Proposition 5.34, for `C¹` curves on a ball). `exp_p` is a partial diffeomorphism `Φ` on some
`ball 0 r`, the radial geodesic `t ↦ Φ (t w)` has length `√⟪w, w⟫`, and a `C¹` curve `γ` from
`p` in the image of `Φ`, timelike at `a` and causal on `(a, b)`, has `Φ⁻¹ (γ s)` timelike for
`s ∈ (a, b]` and is no longer than the radial geodesic to `γ b`. -/
lemma exists_partialDiffeomorph_exp_length_le_of_isTimelike
    (hcov : cov.IsPseudoLeviCivitaConnection) (hn : 1 ≤ n) (p : M)
    (hp : PseudoInnerProductSpace.coindex (TangentSpace I p) = 1) :
    ∃ r > (0 : ℝ), ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M n,
      Φ.source = ball 0 r ∧ (Φ : E → M) = (fun w : E ↦ cov.exp ⟨p, w⟩) ∧
      (∀ w ∈ Φ.source, lorentzianLength I (fun t : ℝ ↦ Φ (t • w)) 0 1 =
        √(pseudoInner ℝ (show TangentSpace I p from w) (show TangentSpace I p from w))) ∧
      ∀ (γ : ℝ → M) (a b : ℝ), a < b → ContMDiff 𝓘(ℝ) I 1 γ → γ a = p →
        MapsTo γ (Icc a b) Φ.target →
        PseudoInnerProductSpace.IsTimelike (velocity I γ a).2 →
        (∀ s ∈ Ioo a b, PseudoInnerProductSpace.IsCausal (velocity I γ s).2) →
        (∀ s ∈ Ioc a b,
          PseudoInnerProductSpace.IsTimelike (show TangentSpace I p from Φ.symm (γ s))) ∧
        lorentzianLength I γ a b ≤
          lorentzianLength I (fun t : ℝ ↦ Φ (t • Φ.symm (γ b))) 0 1 := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one hn1).ne'
  have : IsManifold I 3 M := IsManifold.of_le (n := n + 2)
    (calc
      (3 : ℕ∞ω) = 2 + 1 := by norm_num
      _ ≤ 2 + n := add_le_add_right hn1 2
      _ = n + 2 := add_comm _ _)
  obtain ⟨r, hr, Φ, hΦs, hΦ, hQn, hgrad⟩ :=
    hcov.exists_partialDiffeomorph_exp_gradient hn p
  have : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := n + 2) (add_le_add_right (show (1 : ℕ∞ω) ≤ 2 by norm_num) _)
  have : IsManifold I (n + 1 + 1) M := by rw [add_assoc, one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : cov.ContMDiffCovariantDerivative 1 :=
    CovariantDerivative.ContMDiffCovariantDerivative.of_le cov hn1 (by simp)
  have h0 : (0 : E) ∈ Φ.source := by rw [hΦs]; exact mem_ball_self hr
  have hΦ0 : Φ 0 = p := (congrFun hΦ 0).trans (cov.exp_zero p)
  have hψp : Φ.symm p = 0 := hΦ0 ▸ Φ.left_inv h0
  -- The Gauss identity makes the radial speed constant, including null rays.
  have hL (w : E) (hw : w ∈ Φ.source) :
      lorentzianLength I (fun t : ℝ ↦ Φ (t • w)) 0 1 =
        √(pseudoInner ℝ (show TangentSpace I p from w) (show TangentSpace I p from w)) := by
    unfold lorentzianLength
    calc
      _ = ∫ _ in (0 : ℝ)..1,
          √(pseudoInner ℝ (show TangentSpace I p from w) (show TangentSpace I p from w)) := by
        apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro t ht
        have htw : t • w ∈ Φ.source := by
          rw [hΦs, mem_ball_zero_iff] at hw ⊢
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg w) ht.2.le).trans_lt hw
        let D : E →L[ℝ] TangentSpace I (Φ (t • w)) := mfderiv 𝓘(ℝ, E) I Φ (t • w)
        have hg := (hgrad (t • w) htw).2.1
        rw [(hgrad (t • w) htw).1] at hg
        change pseudoInner ℝ (2 • D (t • w)) (2 • D (t • w)) =
          4 * pseudoInner ℝ (show TangentSpace I p from Φ.symm (Φ (t • w)))
            (show TangentSpace I p from Φ.symm (Φ (t • w))) at hg
        have hlog := congrArg (fun u : E ↦ pseudoInner ℝ (show TangentSpace I p from u)
          (show TangentSpace I p from u)) (Φ.left_inv htw)
        replace hg := hg.trans (congrArg (fun z : ℝ ↦ 4 * z) hlog)
        simp only [map_smul, pseudoInner_smul_left,
          pseudoInner_smul_right] at hg
        have hscale : pseudoInner ℝ (show TangentSpace I p from t • w)
            (show TangentSpace I p from t • w) =
            t * (t * pseudoInner ℝ (show TangentSpace I p from w)
              (show TangentSpace I p from w)) := by
          change pseudoInner ℝ (t • (show TangentSpace I p from w))
            (t • (show TangentSpace I p from w)) = _
          rw [pseudoInner_smul_left, pseudoInner_smul_right]
          rfl
        replace hg := hg.trans (congrArg (fun z : ℝ ↦ 4 * z) hscale)
        have hpair : pseudoInner ℝ (D w) (D w) =
            pseudoInner ℝ (show TangentSpace I p from w) (show TangentSpace I p from w) := by
          apply mul_left_cancel₀ ht.1.ne'
          apply mul_left_cancel₀ ht.1.ne'
          apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by norm_num)
          change 2 * (t * (2 * (t * pseudoInner ℝ (D w) (D w)))) =
            4 * (t * (t * pseudoInner ℝ (show TangentSpace I p from w)
              (show TangentSpace I p from w))) at hg
          linear_combination hg
        have hl := (hasDerivAt_id t).smul_const w
        have hv := velocity_comp_left (Φ.mdifferentiableAt hn0 htw)
          hl.differentiableAt.mdifferentiableAt
        rw [velocity_model_space, hl.deriv] at hv
        simp only [Function.comp_def, id_eq, one_smul] at hv
        change (velocity I (fun s : ℝ ↦ Φ (s • w)) t).2 = D w at hv
        exact (congrArg (fun u : TangentSpace I (Φ (t • w)) ↦ √(pseudoInner ℝ u u)) hv).trans
          (congrArg (fun z : ℝ ↦ √z) hpair)
      _ = _ := by simp
  refine ⟨r, hr, Φ, hΦs, hΦ, hL, ?_⟩
  intro γ a b hab hγ hγa hγU ht hc
  cases hγa
  let Q : M → ℝ := fun q ↦
    pseudoInner ℝ (show TangentSpace I (γ a) from Φ.symm q)
      (show TangentSpace I (γ a) from Φ.symm q)
  have hQa : Q (γ a) = 0 :=
    (congrArg (fun u : E ↦ pseudoInner ℝ (show TangentSpace I (γ a) from u)
      (show TangentSpace I (γ a) from u)) hψp).trans
        (pseudoInner_zero_left (0 : TangentSpace I (γ a)))
  have hQd (s : ℝ) (hs : s ∈ Icc a b) : MDifferentiableAt I 𝓘(ℝ) Q (γ s) :=
    (hQn.contMDiffAt (Φ.open_target.mem_nhds (hγU hs))).mdifferentiableAt hn0
  have hd (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (Q ∘ γ) (mvfderiv I Q (γ s) (velocity I γ s).2) s :=
    hasDerivAt_comp_velocity (hQd s hs) ((hγ s).mdifferentiableAt one_ne_zero)
  have hidx (s : ℝ) : PseudoInnerProductSpace.coindex (TangentSpace I (γ s)) = 1 := by
    have he := ((isLocallyConstant_coindex (I := I) 1).comp_continuous
      hγ.continuous).apply_eq_of_preconnectedSpace s a
    exact he.trans hp
  have hgn (q : M) (hq : q ∈ Φ.target) :
      pseudoInner ℝ (gradient I Q q) (gradient I Q q) = 4 * Q q := by
    have hg := (hgrad (Φ.symm q) (Φ.map_target hq)).2.1
    rwa [show Φ (Φ.symm q) = q from Φ.right_inv hq] at hg
  let B := metricInChart I (γ a) (extChartAt I (γ a) (γ a))
  have hB (u w : E) :
      B u w = pseudoInner ℝ (show TangentSpace I (γ a) from u)
        (show TangentSpace I (γ a) from w) := by
    rw [inner_eq_metricInChart (mem_chart_source H (γ a))]
    have hT (z : E) :
        (trivializationAt E (TangentSpace I) (γ a)).continuousLinearMapAt ℝ (γ a)
          (show TangentSpace I (γ a) from z) = z := by
      rw [(trivializationAt E (TangentSpace I) (γ a)).continuousLinearMapAt_apply_of_mem
        (R := ℝ) (by simp)]
      exact TangentBundle.trivializationAt_mk_self_snd (I := I) (γ a) z
    rw [hT, hT]
  let v : ℝ → E := Φ.symm ∘ γ
  have hva : v a = 0 := hψp
  have hψd := Φ.symm.mdifferentiableAt hn0 (hγU (left_mem_Icc.mpr hab.le))
  -- The inverse exponential chart preserves the initial velocity at its centre.
  have hψder (w : E) : mvfderiv I Φ.symm (γ a) w = w := by
    have he : Φ.symm ∘ Φ =ᶠ[𝓝 (0 : E)] id := by
      filter_upwards [Φ.open_source.mem_nhds h0] with u hu
      exact Φ.left_inv hu
    have hΦder : mfderiv 𝓘(ℝ, E) I Φ 0 = ContinuousLinearMap.id ℝ E := by
      rw [hΦ]
      exact (cov.hasMFDerivAt_exp_zero (p := γ a) BoundarylessManifold.isInteriorPoint).mfderiv
    have hcomp := mvfderiv_comp_apply (g := Φ.symm) (f := Φ) 0
      (hΦ0.symm ▸ hψd) (Φ.mdifferentiableAt hn0 h0) w
    rw [mvfderiv_eq_fderiv, he.fderiv_eq, fderiv_id, hΦder] at hcomp
    change w = mvfderiv I Φ.symm (Φ 0) w at hcomp
    rw [hΦ0] at hcomp
    exact hcomp.symm
  have hvd : HasDerivAt v (show E from (velocity I γ a).2) a := by
    have hv := hasDerivAt_comp_velocity hψd ((hγ a).mdifferentiableAt one_ne_zero)
    exact hv.congr_deriv (hψder (show E from (velocity I γ a).2))
  have hnear : ∀ᶠ s in 𝓝[>] a, 0 < Q (γ s) := by
    have hlim := ((B.contDiff (n := 0)).clm_apply contDiff_id).continuous.continuousAt.tendsto.comp
      (hvd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a))
    have hBt : 0 < B (show E from (velocity I γ a).2) (show E from (velocity I γ a).2) := by
      rw [hB]
      exact ht
    filter_upwards [hlim.eventually (lt_mem_nhds hBt), self_mem_nhdsWithin] with s hs hsa
    change 0 < B (slope v a s) (slope v a s) at hs
    have he : B (slope v a s) (slope v a s) =
        (s - a)⁻¹ * ((s - a)⁻¹ * Q (γ s)) := by
      simp only [slope_def_module, hva, sub_zero, map_smul, smul_apply, smul_eq_mul, hB]
      rfl
    rw [he] at hs
    have hi : 0 < (s - a)⁻¹ := inv_pos.mpr (sub_pos.mpr hsa)
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hs hi.le) hi.le
  -- Timelike entry and the absence of critical points force the squared radius to increase.
  have hmono : StrictMonoOn (Q ∘ γ) (Icc a b) := by
    apply strictMonoOn_of_deriv_ne_zero_of_frequently_gt
      (f' := fun s ↦ mvfderiv I Q (γ s) (velocity I γ s).2)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (by simpa only [Function.comp_apply, hQa] using hnear.frequently)
    intro s hs hpos
    refine ⟨hd s (Ioo_subset_Icc_self hs), ?_⟩
    rw [Function.comp_apply, Function.comp_apply, hQa] at hpos
    have hg : PseudoInnerProductSpace.IsTimelike (gradient I Q (γ s)) := by
      rw [PseudoInnerProductSpace.IsTimelike, hgn _ (hγU (Ioo_subset_Icc_self hs))]
      linarith
    exact fun he ↦ hg.inner_ne_zero (hidx s) (hc s hs)
      ((inner_gradient_left Q (γ s) (velocity I γ s).2).trans he)
  have hpos (s : ℝ) (hs : s ∈ Ioc a b) : 0 < Q (γ s) := by
    simpa only [Function.comp_apply, hQa] using
      hmono (left_mem_Icc.mpr hab.le) (Ioc_subset_Icc_self hs) hs.1
  refine ⟨hpos, ?_⟩
  refine le_trans (b := √(Q (γ b))) ?_
    (le_of_eq (hL _ (Φ.map_target (hγU (right_mem_Icc.mpr hab.le)))).symm)
  -- The square root is continuous at the centre and has a unit timelike gradient off it.
  let ρ : M → ℝ := fun q ↦ √(Q q)
  have hρd (s : ℝ) (hs : s ∈ Ioo a b) : MDifferentiableAt I 𝓘(ℝ) ρ (γ s) :=
    (Real.hasDerivAt_sqrt (hpos s ⟨hs.1, hs.2.le⟩).ne').differentiableAt.mdifferentiableAt.comp
      (γ s) (hQd s (Ioo_subset_Icc_self hs))
  have hρgrad (s : ℝ) (hs : s ∈ Ioo a b) :
      gradient I ρ (γ s) = (2 * √(Q (γ s)))⁻¹ • gradient I Q (γ s) := by
    have hg := gradient_comp (f := Q) (Real.hasDerivAt_sqrt (hpos s ⟨hs.1, hs.2.le⟩).ne')
      (hQd s (Ioo_subset_Icc_self hs))
    simpa only [one_div, Function.comp_def] using hg
  have hQc : ContinuousOn (Q ∘ γ) (Icc a b) :=
    fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
  have hρc : ContinuousOn (ρ ∘ γ) (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn hQc
  have hlength := lorentzianLength_le_sub_of_gradient hab.le hγ hρc hρd
    (fun s _ ↦ hidx s) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · simpa only [ρ, hQa, Real.sqrt_zero, sub_zero] using hlength
  · rw [hρgrad s hs, pseudoInner_smul_left,
      pseudoInner_smul_right, hgn _ (hγU (Ioo_subset_Icc_self hs))]
    have hrpos := Real.sqrt_pos.mpr (hpos s ⟨hs.1, hs.2.le⟩)
    have hsq := Real.sq_sqrt (hpos s ⟨hs.1, hs.2.le⟩).le
    apply le_of_eq
    change 1 = (2 * √(Q (γ s)))⁻¹ * ((2 * √(Q (γ s)))⁻¹ * (4 * Q (γ s)))
    field_simp
    nlinarith
  · let V : TangentSpace I (γ s) := (velocity I γ s).2
    change 0 ≤ mvfderiv I ρ (γ s) V
    rw [← inner_gradient_left ρ (γ s) V, hρgrad s hs,
      pseudoInner_smul_left, inner_gradient_left]
    have hder : 0 ≤ mvfderiv I Q (γ s) (velocity I γ s).2 := by
      rw [← (hd s (Ioo_subset_Icc_self hs)).deriv,
        ← derivWithin_of_isOpen (isOpen_Ioo) hs]
      exact (hmono.monotoneOn.mono Ioo_subset_Icc_self).derivWithin_nonneg
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) hder

end CovariantDerivative.IsPseudoLeviCivitaConnection
