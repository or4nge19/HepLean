/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.LocalFlow
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.ParameterDependence

/-!
# The flow of a quadratic spray on any time interval

For a field `Γ : E → E →L E →L E` of bilinear maps on an open subset `U` of a Banach space, the
_quadratic spray_ is the vector field `(z, w) ↦ (w, -Γ(z)(w, w))` on `U × E`; its integral curves
are the solutions of the second-order system `z'' = -Γ(z)(z', z')`, the geodesic equation in a chart
when `Γ` is a connection's coefficients. Since `Γ` is quadratic in `w`, a solution from `(z, w)`
rescales: `t ↦ (z(c t), c w(c t))` solves the system from `(z, c w)`. Hence the local flow of the
spray (`ContDiffOn.exists_contDiffOn_isIntegralCurveOn`), defined for small times, gives a local
flow in the same sense, defined on any prescribed time interval `(-T, T)` near the zero velocity,
jointly `C^n` in time and initial data (`ContDiffOn.exists_contDiffOn_spray_flow`). This is the
analytic input of the exponential map of a connection.

## i. Overview

For `C¹` coefficients the time-one position `w ↦ Φ (1, (z₀, w)).1` need not be `C²`, but its
derivative is differentiable at the zero velocity (`ODE.differentiableAt_fderiv_spray_flow`): the
derivative of the spray is differentiable along the zero section
(`ContDiffAt.differentiableAt_fderiv_spray`), the derivative of the flow is the solution of the
variational equation (`ODE.hasFDerivWithinAt_of_solutions`), and that solution depends smoothly on
its coefficient (`ODE.contDiff_linearSolution`). This is the analytic input of O'Neill,
Proposition 3.33 (2), at a `C¹` connection.

## ii. Key results

* `ContDiffOn.exists_contDiffOn_spray_flow`: **the flow of a quadratic spray on `(-T, T)`**.
* `ContDiffAt.differentiableAt_fderiv_spray`, `ODE.differentiableAt_fderiv_spray_flow`: second
  derivatives at the zero velocity for `C¹` coefficients.

## iii. Table of contents

- A. The flow of a quadratic spray on any time interval

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.LocalFlow`
* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.ParameterDependence`
-/

/-!
## A. The flow of a quadratic spray on any time interval
-/

public section

open Set Filter Topology Metric Asymptotics
open scoped ContDiff

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The flow of a quadratic spray on a prescribed time interval: for `Γ` of class `C^n`
(`1 ≤ n`) on an open `U ∋ z₀` and any `T > 0`, there are an open `V ∋ (z₀, 0)` and a map `Φ`,
jointly `C^n` on `(-T, T) × V`, such that `t ↦ Φ (t, q)` solves `z' = w`, `w' = -Γ(z)(w, w)` on
`(-T, T)` from `Φ (0, q) = q`, with position in `U`. It is the local flow of the spray, run at the
speed `c = ε / T` from the initial velocity divided by `c`. -/
lemma ContDiffOn.exists_contDiffOn_spray_flow {n : ℕ∞} (hn : 1 ≤ n)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (hU : IsOpen U) (hΓ : ContDiffOn ℝ n Γ U)
    {z₀ : E} (hz₀ : z₀ ∈ U) {T : ℝ} (hT : 0 < T) :
    ∃ V : Set (E × E), IsOpen V ∧ (z₀, 0) ∈ V ∧ ∃ Φ : ℝ × (E × E) → E × E,
      ContDiffOn ℝ n Φ (Ioo (-T) T ×ˢ V) ∧ (∀ p ∈ Ioo (-T) T ×ˢ V, (Φ p).1 ∈ U) ∧
      (∀ q ∈ V, Φ (0, q) = q) ∧
      ∀ q ∈ V, ∀ t ∈ Ioo (-T) T, HasDerivAt (fun t ↦ Φ (t, q))
        ((Φ (t, q)).2, -Γ (Φ (t, q)).1 (Φ (t, q)).2 (Φ (t, q)).2) t := by
  set f : E × E → E × E := fun p ↦ (p.2, -Γ p.1 p.2 p.2) with hfdef
  have hf : ContDiffOn ℝ n f (U ×ˢ univ) :=
    contDiffOn_snd.prodMk ((((hΓ.comp contDiffOn_fst fun _ hp ↦ (mem_prod.1 hp).1).clm_apply
      contDiffOn_snd).clm_apply contDiffOn_snd).neg)
  obtain ⟨ε, hε, V₀, hV₀, hq₀, F, hF, hFU, hF0, hFc⟩ :=
    hf.exists_contDiffOn_isIntegralCurveOn hn (hU.prod isOpen_univ) (x₀ := (z₀, 0))
      ⟨hz₀, mem_univ _⟩
  set c : ℝ := ε / T with hc
  have hc0 : 0 < c := div_pos hε hT
  -- rescale the initial velocity by `c⁻¹` and the time by `c`
  set L : E × E → E × E := fun q ↦ (q.1, c⁻¹ • q.2) with hL
  have hLc : Continuous L := continuous_fst.prodMk (continuous_snd.const_smul _)
  set S : ℝ × (E × E) → ℝ × (E × E) := fun p ↦ (c * p.1, L p.2) with hS
  set Φ : ℝ × (E × E) → E × E := fun p ↦ ((F (S p)).1, c • (F (S p)).2) with hΦ
  have hSmaps : MapsTo S (Ioo (-T) T ×ˢ (L ⁻¹' V₀)) (Ioo (-ε) ε ×ˢ V₀) := by
    rintro ⟨t, q⟩ ⟨ht, hq⟩
    refine ⟨⟨?_, ?_⟩, hq⟩
    · have : c * -T = -ε := by rw [hc, mul_neg, div_mul_cancel₀ _ hT.ne']
      nlinarith [ht.1]
    · have : c * T = ε := by rw [hc, div_mul_cancel₀ _ hT.ne']
      nlinarith [ht.2]
  refine ⟨L ⁻¹' V₀, hV₀.preimage hLc, by simpa [hL] using hq₀, Φ, ?_, ?_, ?_, ?_⟩
  · have hSd : ContDiff ℝ n S :=
      (contDiff_const.mul contDiff_fst).prodMk
        (contDiff_fst.comp contDiff_snd |>.prodMk ((contDiff_snd.comp contDiff_snd).const_smul _))
    have hFS := hF.comp hSd.contDiffOn hSmaps
    exact (contDiff_fst.contDiffOn.comp hFS (mapsTo_univ _ _)).prodMk
      ((contDiff_snd.contDiffOn.comp hFS (mapsTo_univ _ _)).const_smul c)
  · intro p hp
    exact (hFU (hSmaps hp)).1
  · intro q hq
    have h0 : F (0, L q) = L q := hF0 _ hq
    change ((F (c * 0, L q)).1, c • (F (c * 0, L q)).2) = q
    rw [mul_zero, h0]
    simp [hL, smul_smul, mul_inv_cancel₀ hc0.ne']
  · intro q hq t ht
    have hst := hSmaps (show (t, q) ∈ Ioo (-T) T ×ˢ (L ⁻¹' V₀) from ⟨ht, hq⟩)
    have hcurve : HasDerivAt (fun s ↦ F (s, L q)) (f (F (c * t, L q))) (c * t) :=
      (hFc _ hq _ hst.1).hasDerivAt (isOpen_Ioo.mem_nhds hst.1)
    have hcomp : HasDerivAt (fun t ↦ F (c * t, L q)) (c • f (F (c * t, L q))) t := by
      have h := hcurve.scomp t ((hasDerivAt_id t).const_mul c)
      simpa [Function.comp_def] using h
    have hlin : HasDerivAt (fun t ↦ Φ (t, q))
        ((c • f (F (c * t, L q))).1, c • (c • f (F (c * t, L q))).2) t := by
      have h := ((ContinuousLinearMap.fst ℝ E E).prod
        (c • ContinuousLinearMap.snd ℝ E E)).hasFDerivAt.comp_hasDerivAt t hcomp
      simpa [hΦ, hS, Function.comp_def] using h
    convert hlin using 1
    simp only [hfdef, hΦ, hS, Prod.smul_mk, map_smul, smul_apply, smul_neg,
      smul_smul]

end Flow

section Spray

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The derivative of the quadratic spray `(z, v) ↦ (v, -Γ z v v)` of a `C¹` field `Γ` of
bilinear maps is differentiable at the zero velocity `(z₀, 0)`: the derivative of `Γ` enters it
only through a term quadratic in the velocity. -/
lemma ContDiffAt.differentiableAt_fderiv_spray {Γ : E → E →L[𝕜] E →L[𝕜] E} {z₀ : E}
    (hΓ : ContDiffAt 𝕜 1 Γ z₀) :
    DifferentiableAt 𝕜 (fderiv 𝕜 fun p : E × E ↦ (p.2, -Γ p.1 p.2 p.2)) (z₀, 0) := by
  obtain ⟨Γ', u, hu, hΓ'c, hΓ'⟩ := contDiffAt_one_iff.1 hΓ
  -- the part of the derivative carrying `Γ'`, quadratic in the velocity
  set B : E × E → E × E →L[𝕜] E := fun p ↦
    (((Γ' p.1).flip p.2).flip p.2).comp (ContinuousLinearMap.fst 𝕜 E E) with hBdef
  set A : E × E → E × E →L[𝕜] E := fun p ↦
    (Γ p.1 p.2).comp (ContinuousLinearMap.snd 𝕜 E E) +
      ((Γ p.1).flip p.2).comp (ContinuousLinearMap.snd 𝕜 E E) with hAdef
  have hderiv (p : E × E) (hp : p.1 ∈ u) : HasFDerivAt (fun p : E × E ↦ (p.2, -Γ p.1 p.2 p.2))
      ((ContinuousLinearMap.inl 𝕜 E E).comp (ContinuousLinearMap.snd 𝕜 E E) +
        (ContinuousLinearMap.inr 𝕜 E E).comp (-(A p + B p))) p := by
    have h1 : HasFDerivAt (fun p : E × E ↦ Γ p.1)
        ((Γ' p.1).comp (ContinuousLinearMap.fst 𝕜 E E)) p :=
      (hΓ' p.1 hp).comp p hasFDerivAt_fst
    refine (hasFDerivAt_snd.prodMk
      ((h1.clm_apply hasFDerivAt_snd).clm_apply hasFDerivAt_snd).neg).congr_fderiv ?_
    ext w <;> simp [hAdef, hBdef, add_assoc]
  have hΓ₀ : DifferentiableAt 𝕜 (fun p : E × E ↦ Γ p.1) (z₀, 0) :=
    (hΓ' z₀ (mem_of_mem_nhds hu)).differentiableAt.comp _ differentiableAt_fst
  have hflip : DifferentiableAt 𝕜 (fun p : E × E ↦ (Γ p.1).flip) (z₀, 0) :=
    (ContinuousLinearMap.flipₗᵢ 𝕜 E E E).differentiableAt.comp _ hΓ₀
  have hA : DifferentiableAt 𝕜 A (z₀, 0) :=
    ((hΓ₀.clm_apply differentiableAt_snd).clm_comp (differentiableAt_const _)).add
      ((hflip.clm_apply differentiableAt_snd).clm_comp (differentiableAt_const _))
  have hBO : B =O[𝓝 (z₀, 0)] fun p ↦ ‖p - (z₀, 0)‖ ^ 2 := by
    have hc : ContinuousAt (fun p : E × E ↦ Γ' p.1) (z₀, 0) :=
      (hΓ'c.continuousAt hu).comp continuousAt_fst
    refine IsBigO.of_bound (‖Γ' z₀‖ + 1) ?_
    filter_upwards [hc.norm.eventually (gt_mem_nhds (lt_add_one ‖Γ' z₀‖))] with p hp
    have h2 : ‖p.2‖ ≤ ‖p - (z₀, 0)‖ :=
      calc ‖p.2‖ = ‖(p - (z₀, 0)).2‖ := by rw [Prod.snd_sub, sub_zero]
        _ ≤ _ := norm_snd_le _
    have hBp : ‖B p‖ ≤ ‖Γ' p.1‖ * ‖p.2‖ * ‖p.2‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
        simp only [hBdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.coe_fst']
        calc ‖Γ' p.1 w.1 p.2 p.2‖ ≤ ‖Γ' p.1 w.1 p.2‖ * ‖p.2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖Γ' p.1 w.1‖ * ‖p.2‖ * ‖p.2‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖Γ' p.1‖ * ‖w.1‖ * ‖p.2‖ * ‖p.2‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖Γ' p.1‖ * ‖w‖ * ‖p.2‖ * ‖p.2‖ := by gcongr; exact norm_fst_le w
          _ = ‖Γ' p.1‖ * ‖p.2‖ * ‖p.2‖ * ‖w‖ := by ring
    calc ‖B p‖ ≤ ‖Γ' p.1‖ * ‖p.2‖ * ‖p.2‖ := hBp
      _ ≤ (‖Γ' z₀‖ + 1) * ‖p - (z₀, 0)‖ * ‖p - (z₀, 0)‖ := by gcongr
      _ = (‖Γ' z₀‖ + 1) * ‖‖p - (z₀, 0)‖ ^ 2‖ := by rw [norm_pow, norm_norm]; ring
  have hB : HasFDerivAt B (0 : E × E →L[𝕜] E × E →L[𝕜] E) (z₀, 0) := by
    refine HasFDerivAt.of_isLittleO ?_
    have hB0 : B (z₀, 0) = 0 := by simp [hBdef]
    simpa [hB0] using hBO.trans_isLittleO (isLittleO_pow_sub_sub ((z₀, 0) : E × E) one_lt_two)
  have hev : fderiv 𝕜 (fun p : E × E ↦ (p.2, -Γ p.1 p.2 p.2)) =ᶠ[𝓝 (z₀, 0)] fun p ↦
      (ContinuousLinearMap.inl 𝕜 E E).comp (ContinuousLinearMap.snd 𝕜 E E) +
        (ContinuousLinearMap.inr 𝕜 E E).comp (-(A p + B p)) := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds hu] with p hp using (hderiv p hp).fderiv
  exact ((differentiableAt_const _).add ((differentiableAt_const _).clm_comp
    (hA.add hB.differentiableAt).neg)).congr_of_eventuallyEq hev

end Spray

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The exponential map of a quadratic spray with `C¹` coefficients `Γ`, read in a chart as
`w ↦ (Φ (1, (z₀, w))).1` for the flow `Φ` of the spray, has a derivative that is differentiable
at the zero velocity, although the map itself need not be `C²`. The derivative is the variational
solution along the constant geodesic at `z₀`, which depends smoothly on the derivative of the
spray along the geodesic; the latter is differentiable at the zero velocity
(`ContDiffAt.differentiableAt_fderiv_spray`). -/
lemma differentiableAt_fderiv_spray_flow {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hΓ : ContDiffOn ℝ 1 Γ U) {z₀ : E}
    {V : Set (E × E)} (hV : IsOpen V) (hV0 : (z₀, 0) ∈ V) {T : ℝ} (hT : 1 < T)
    {Φ : ℝ × (E × E) → E × E}
    (hΦU : ∀ p ∈ Ioo (-T) T ×ˢ V, (Φ p).1 ∈ U) (hΦ0 : ∀ q ∈ V, Φ (0, q) = q)
    (hΦd : ∀ q ∈ V, ∀ t ∈ Ioo (-T) T, HasDerivAt (fun t ↦ Φ (t, q))
      ((Φ (t, q)).2, -Γ (Φ (t, q)).1 (Φ (t, q)).2 (Φ (t, q)).2) t) :
    DifferentiableAt ℝ (fderiv ℝ fun w : E ↦ (Φ (1, (z₀, w))).1) 0 := by
  classical
  have hz₀ : z₀ ∈ U := by
    have h := hΦU (0, (z₀, 0)) ⟨⟨by linarith, by linarith⟩, hV0⟩
    rwa [hΦ0 _ hV0] at h
  set f : E × E → E × E := fun p ↦ (p.2, -Γ p.1 p.2 p.2) with hfdef
  have hUV : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  have hf₁ : ContDiffOn ℝ 1 f (U ×ˢ univ) :=
    contDiffOn_snd.prodMk ((((hΓ.comp contDiffOn_fst fun _ hp ↦ (mem_prod.1 hp).1).clm_apply
      contDiffOn_snd).clm_apply contDiffOn_snd).neg)
  have hf : ContDiffOn ℝ 1 f (univ ∩ U ×ˢ univ) := by rwa [univ_inter]
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  set t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 h01⟩
  set t₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 h01⟩
  have hIcc : Icc (0 : ℝ) 1 ⊆ Ioo (-T) T := Icc_subset_Ioo (by linarith) hT
  set s : Set E := {w | (z₀, w) ∈ V}
  have hs : IsOpen s := hV.preimage (continuous_const.prodMk continuous_id)
  have hcont (u : E) (hu : u ∈ s) : ContinuousOn (fun t ↦ Φ (t, (z₀, u))) (Icc 0 1) :=
    fun t ht ↦ (hΦd (z₀, u) hu t (hIcc ht)).continuousAt.continuousWithinAt
  -- the solutions from `(z₀, u)`, as curves on `[0, 1]`
  set z : E → C(Icc (0 : ℝ) 1, E × E) := fun u ↦
    if h : ContinuousOn (fun t ↦ Φ (t, (z₀, u))) (Icc 0 1) then
      ⟨(Icc 0 1).domRestrict fun t ↦ Φ (t, (z₀, u)), h.domRestrict⟩ else 0
  have hzw (u : E) (hu : u ∈ s) (τ : Icc (0 : ℝ) 1) : z u τ = Φ (τ, (z₀, u)) := by
    simp [z, hcont u hu]
  have hz : ∀ u ∈ s, range (z u) ⊆ univ ∩ U ×ˢ univ ∧ z u t₀ = (z₀, u) ∧
      ∀ t : Icc (0 : ℝ) 1, HasDerivWithinAt (fun τ ↦ z u (projIcc 0 1 h01 τ)) (f (z u t))
        (Icc 0 1) t := by
    intro u hu
    refine ⟨?_, by rw [hzw u hu]; exact hΦ0 _ hu, fun t ↦ ?_⟩
    · rintro _ ⟨τ, rfl⟩
      rw [hzw u hu]
      exact ⟨mem_univ _, hΦU _ ⟨hIcc τ.2, hu⟩, mem_univ _⟩
    · rw [hzw u hu]
      exact (hΦd (z₀, u) hu t (hIcc t.2)).hasDerivWithinAt.congr
        (fun σ hσ ↦ by rw [hzw u hu, projIcc_of_mem _ hσ]) (by rw [hzw u hu, projIcc_val])
  -- their derivative in `u`: the variational solutions
  have hD (u : E) (hu : u ∈ s) : HasFDerivAt z
      ((linearSolution t₀ (ContinuousMap.nemytskii (fderiv ℝ f) (z u))).comp
        (ContinuousLinearMap.inr ℝ E E)) u := by
    have h := hasFDerivWithinAt_of_solutions t₀ convex_univ uniqueDiffOn_univ hUV hf hz
      (hasFDerivAt_prodMk_right z₀ u).hasFDerivWithinAt hu
    rw [fderivWithin_univ] at h
    exact h.hasFDerivAt (hs.mem_nhds hu)
  set Ψ : C(Icc (0 : ℝ) 1, E × E →L[ℝ] E × E) → E →L[ℝ] E := fun g ↦
    ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousMap.evalCLM ℝ t₁)).comp
      ((linearSolution t₀ g).comp (ContinuousLinearMap.inr ℝ E E))
  have hΨ : ContDiff ℝ 1 Ψ :=
    contDiff_const.clm_comp ((contDiff_linearSolution t₀).clm_comp contDiff_const)
  have hG : fderiv ℝ (fun w : E ↦ (Φ (1, (z₀, w))).1) =ᶠ[𝓝 0]
      fun u ↦ Ψ (ContinuousMap.nemytskii (fderiv ℝ f) (z u)) := by
    filter_upwards [hs.mem_nhds hV0] with u hu
    refine ((((ContinuousLinearMap.fst ℝ E E).comp
      (ContinuousMap.evalCLM ℝ t₁)).hasFDerivAt.comp u (hD u hu)).congr_of_eventuallyEq ?_).fderiv
    filter_upwards [hs.mem_nhds hu] with w hw
    exact congrArg Prod.fst (hzw w hw t₁).symm
  -- the solution from `(z₀, 0)` is constant, by uniqueness
  have hf0 : f (z₀, 0) = 0 := by simp [hfdef]
  have hc (t : Icc (0 : ℝ) 1) : HasDerivWithinAt
      (fun τ ↦ ContinuousMap.const (Icc (0 : ℝ) 1) (z₀, (0 : E)) (projIcc 0 1 h01 τ))
      (f (ContinuousMap.const (Icc (0 : ℝ) 1) (z₀, (0 : E)) t)) (Icc 0 1) t := by
    simpa [hf0] using hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) 1) (z₀, (0 : E))
  obtain ⟨δ, hδ, C, hC⟩ := exists_forall_norm_sub_le_of_hasDerivWithinAt t₀ convex_univ
    uniqueDiffOn_univ hUV hf (γ₀ := ContinuousMap.const _ (z₀, (0 : E)))
    (by rintro _ ⟨t, rfl⟩; exact ⟨mem_univ _, hz₀, mem_univ _⟩) hc
  have h := hC (z 0) (hz 0 hV0).1 (hz 0 hV0).2.2
    (by rw [(hz 0 hV0).2.1, ContinuousMap.const_apply, sub_self, norm_zero]; exact hδ)
  rw [(hz 0 hV0).2.1, ContinuousMap.const_apply, sub_self, norm_zero, mul_zero] at h
  have hz0 : z 0 = ContinuousMap.const _ (z₀, (0 : E)) := sub_eq_zero.1 (norm_le_zero_iff.1 h)
  have hN : DifferentiableAt ℝ (ContinuousMap.nemytskii (fderiv ℝ f)) (z 0) := by
    rw [hz0]
    exact (ContinuousMap.hasFDerivAt_nemytskii_const (hUV.mem_nhds ⟨hz₀, mem_univ _⟩)
      (hf₁.continuousOn_fderiv_of_isOpen hUV le_rfl)
      (hΓ.contDiffAt (hU.mem_nhds hz₀)).differentiableAt_fderiv_spray.hasFDerivAt).differentiableAt
  exact ((hΨ.differentiable one_ne_zero).differentiableAt.comp 0
    (hN.comp 0 (hD 0 hV0).differentiableAt)).congr_of_eventuallyEq hG

end ODE
