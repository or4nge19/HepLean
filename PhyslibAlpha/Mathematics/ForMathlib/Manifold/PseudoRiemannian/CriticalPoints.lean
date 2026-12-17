/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.ODE.Gronwall
import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hessian

/-!
# Critical points of functions with Hessian proportional to the metric

## i. Overview

Suppose that the Hessian is `a(f) g` near a critical point. If the
factor is nonzero there, the derivative of the gradient is a nonzero multiple
of the identity. If the factor vanishes, a linear bound on its growth at the
critical value suffices for local constancy. The proof applies Grönwall's
inequality to the pair consisting of the displacement from the critical value
and the gradient in a chart. It works in any signature and dimension, also at the boundary.

## ii. Key results

* `eventually_ne_zero_or_eventuallyEq_const_of_hessian` separates the isolated
  and locally constant cases.

## iii. Table of contents

- A. Uniqueness at an equilibrium
- B. The critical point alternative

## iv. References

The uniqueness argument uses Mathlib's Grönwall inequality on a line segment.
-/

public section

open Set Bundle Filter FiberBundle CovariantDerivative ContinuousLinearMap PseudoInnerProductSpace
open scoped Manifold ContDiff Topology Asymptotics

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-!
## A. Uniqueness at an equilibrium
-/

private lemma eventuallyEq_zero_of_norm_fderiv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : E → F} {p : E} {C : ℝ} {s : Set E} (hs : Convex ℝ s) (hps : p ∈ s)
    (hp : v p = 0) (h : ∀ᶠ z in 𝓝[s] p, DifferentiableWithinAt ℝ v s z ∧
      ∀ u, ‖fderivWithin ℝ v s z u‖ ≤ C * ‖v z‖ * ‖u‖) : v =ᶠ[𝓝[s] p] fun _ ↦ 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hε),
    self_mem_nhdsWithin] with y hy hys
  let γ : ℝ → E := fun t ↦ p + t • (y - p)
  have hγ : MapsTo γ (Icc 0 1) (Metric.ball p ε ∩ s) := by
    intro t ht
    apply ((convex_ball p ε).inter hs).segment_subset ⟨Metric.mem_ball_self hε, hps⟩ ⟨hy, hys⟩
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      DifferentiableWithinAt ℝ v s (γ t) ∧
        ∀ u, ‖fderivWithin ℝ v s (γ t) u‖ ≤ C * ‖v (γ t)‖ * ‖u‖ := hb (hγ ht)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (v ∘ γ) (fderivWithin ℝ v s (γ t) (y - p)) (Icc 0 1) t := by
    have hg' : HasDerivAt γ (y - p) t :=
      (((hasDerivAt_id' t).smul_const (y - p)).const_add p).congr_deriv (by simp)
    exact (hg t ht).1.hasFDerivWithinAt.comp_hasDerivWithinAt t hg'.hasDerivWithinAt
      (fun _ hu ↦ (hγ hu).2)
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := v ∘ γ) (f' := fun t ↦ fderivWithin ℝ v s (γ t) (y - p)) (K := C * ‖y - p‖)
    (a := 0) (b := 1) (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (by simp [γ, hp]) (fun t ht ↦ by
      rw [mul_right_comm]
      exact (hg t (Ico_subset_Icc_self ht)).2 _) 1 ⟨zero_le_one, le_rfl⟩
  simpa [γ] using hz

omit [NormedSpace ℝ E] in
private lemma eventually_norm_lt {F : Type*} [NormedAddCommGroup F] {s : Set E}
    {g : E → F} {p : E} (h : ContinuousWithinAt g s p) :
    ∀ᶠ z in 𝓝[s] p, ‖g z‖ < ‖g p‖ + 1 := h.norm.eventually (gt_mem_nhds (lt_add_one _))

private lemma eventuallyEq_of_system {p : E} {r : E → ℝ} {w : E → E}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {a : ℝ → ℝ} {s : Set E} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hg : ContinuousWithinAt g s p) (hΓ : ContinuousWithinAt Γ s p)
    (hw : w p = 0) (ha : a (r p) = 0)
    (hd : (a · - a (r p)) =O[𝓝 (r p)] (· - r p))
    (h : ∀ᶠ z in 𝓝[s] p, DifferentiableWithinAt ℝ r s z ∧ DifferentiableWithinAt ℝ w s z ∧
      (∀ u, fderivWithin ℝ r s z u = g z (w z) u) ∧
      ∀ u, fderivWithin ℝ w s z u = a (r z) • u - Γ z u (w z)) :
    r =ᶠ[𝓝[s] p] fun _ ↦ r p := by
  obtain ⟨c, hc, he⟩ := hd.exists_nonneg
  have hb := (h.self_of_nhdsWithin hp).1.continuousWithinAt.eventually he.bound
  let v : E → ℝ × E := fun z ↦ (r z - r p, w z)
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let G : ℝ := ‖g p‖ + 1
  let K := ‖Γ p‖ + 1
  have hg' : ∀ᶠ z in 𝓝[s] p, ‖g z‖ < G := eventually_norm_lt hg
  have hΓ' : ∀ᶠ z in 𝓝[s] p, ‖Γ z‖ < K := eventually_norm_lt hΓ
  suffices v =ᶠ[𝓝[s] p] fun _ ↦ 0 by
    filter_upwards [this] with z hz
    exact sub_eq_zero.mp (congrArg Prod.fst hz)
  apply eventuallyEq_zero_of_norm_fderiv_le (C := max G (c + K)) hs hp (by simp [v, hw])
  filter_upwards [h, hb, hg', hΓ', self_mem_nhdsWithin] with z hz hcz hgz hKz hzs
  obtain ⟨hr, hw', hd₁, hd₂⟩ := hz
  have hr' := hr.sub_const (r p)
  refine ⟨hr'.prodMk hw', fun u ↦ ?_⟩
  have h₁ : ‖r z - r p‖ ≤ ‖v z‖ := le_max_left _ _
  have h₂ : ‖w z‖ ≤ ‖v z‖ := le_max_right _ _
  simp only [ha, sub_zero] at hcz
  unfold v
  rw [hr'.fderivWithin_prodMk hw' (hu z hzs), fderivWithin_sub_const,
    ContinuousLinearMap.prod_apply, hd₁, hd₂,
    Prod.norm_def]
  apply max_le
  · exact ((g z).le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hgz.le.trans (le_max_left _ _)) h₂ (norm_nonneg _)
        ((norm_nonneg _).trans (hgz.le.trans (le_max_left _ _)))) (norm_nonneg _))
  · calc
      _ ≤ ‖a (r z) • u‖ + ‖Γ z u (w z)‖ := norm_sub_le _ _
      _ ≤ c * ‖v z‖ * ‖u‖ + K * ‖u‖ * ‖v z‖ := by
        rw [norm_smul]
        gcongr
        · exact hcz.trans (mul_le_mul_of_nonneg_left h₁ hc)
        · exact ((Γ z).le_opNorm₂ _ _).trans (by gcongr)
      _ = (c + K) * ‖v z‖ * ‖u‖ := by ring
      _ ≤ max G (c + K) * ‖v z‖ * ‖u‖ := by gcongr; exact le_max_right _ _

/-!
## B. The critical point alternative
-/

variable [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {f : M → ℝ} {a : ℝ → ℝ} {p : M}

private lemma fderiv_gradient_system (hc : cov.IsPseudoMetricCompatible) {z : E}
    (hz : z ∈ (extChartAt I p).target)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f ((extChartAt I p).symm z))
    (h : let x := (extChartAt I p).symm z
         (cov.hessian (trivial I M ℝ) f x :
           TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = a (f x) • pseudoInnerSL) :
    let e := extChartAt I p
    let r := f ∘ e.symm
    let w := fun y ↦ (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ
      (e.symm y) (gradient I f (e.symm y))
    DifferentiableWithinAt ℝ r (range I) z ∧ DifferentiableWithinAt ℝ w (range I) z ∧
      (∀ u, fderivWithin ℝ r (range I) z u = metricInChart I p z (w z) u) ∧
        ∀ u, fderivWithin ℝ w (range I) z u = a (r z) • u - cov.connectionCoeff p z u (w z) := by
  intro e r w
  let t := trivializationAt E (TangentSpace I) p
  let x := e.symm z
  have hx : x ∈ (chartAt H p).source := by simpa [x, e] using e.map_target hz
  have ht : x ∈ t.baseSet := hx
  have he : e x = z := e.right_inv hz
  have hs := mdifferentiableWithinAt_extChartAt_symm hz
  have hr := (hf.mdifferentiableAt two_ne_zero).comp_mdifferentiableWithinAt z hs
  have hw := (t.mdifferentiableAt_continuousLinearMapAt_section ht
    hf.mdifferentiableAt_gradient).comp_mdifferentiableWithinAt z hs
  refine ⟨mdifferentiableWithinAt_iff_differentiableWithinAt.mp hr,
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp hw, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hh := fderivWithin_comp_extChartAt_symm hz (hf.mdifferentiableAt two_ne_zero)
      (t.symmL ℝ x u)
    rw [← inner_gradient_left, inner_eq_metricInChart hx, t.continuousLinearMapAt_symmL ht,
      he] at hh
    exact hh
  · have hh := cov.continuousLinearMapAt_apply_eq_connectionCoeffWithin
      hx ht hf.mdifferentiableAt_gradient (t.symmL ℝ x u)
    rw [hc.cov_gradient hf, h, comp_apply, smul_apply, map_smul, sharpL_pseudoInnerSL,
      map_smul, t.continuousLinearMapAt_symmL ht, he] at hh
    exact eq_sub_of_add_eq hh.symm

/-- At a critical point of a solution of `Hess f = a(f) g`, either the factor
is nonzero and the point is isolated among the critical points,
or the factor vanishes and the solution is constant near the point. A one-point
growth bound on `a` suffices, for instance `DifferentiableAt.isBigO_sub`. -/
lemma eventually_ne_zero_or_eventuallyEq_const_of_hessian [T2Space M]
    [ContMDiffCovariantDerivative cov 0]
    (hc : cov.IsPseudoMetricCompatible)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f p) (h₀ : mvfderiv I f p = 0)
    (ha : a (f p) = 0 → (a · - a (f p)) =O[𝓝 (f p)] (· - f p))
    (h : ∀ᶠ y in 𝓝 p, (cov.hessian (trivial I M ℝ) f y :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) = a (f y) • pseudoInnerSL) :
    (a (f p) ≠ 0 ∧ ∀ᶠ y in 𝓝[≠] p, mvfderiv I f y ≠ 0) ∨
      (a (f p) = 0 ∧ f =ᶠ[𝓝 p] fun _ ↦ f p) := by
  let e := extChartAt I p
  let t := trivializationAt E (TangentSpace I) p
  let r := f ∘ e.symm
  let w := fun z ↦ t.continuousLinearMapAt ℝ (e.symm z) (gradient I f (e.symm z))
  have hs : p ∈ e.source := mem_extChartAt_source p
  have hp : e p ∈ range I := mem_range_self _
  have ht : e.target ∈ 𝓝[range I] (e p) := extChartAt_target_mem_nhdsWithin p
  have hi : Tendsto e.symm (𝓝[range I] (e p)) (𝓝 p) :=
    fun _ hu ↦ mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds hu)
  have hd := (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf
  have hd' := ((eventually_mem_set.mpr ht).and
    (hi.eventually (hd.and h))).mono fun _ hz ↦
      fderiv_gradient_system hc hz.1 hz.2.1 hz.2.2
  have hr : r (e p) = f p := congrArg f (e.left_inv hs)
  have hw : w (e p) = 0 := by
    unfold w
    rw [e.left_inv hs, gradient_eq_zero_iff.mpr h₀, map_zero]
  have he : Tendsto e (𝓝 p) (𝓝 (e p)) := (continuousAt_extChartAt p).tendsto
  have he' : Tendsto e (𝓝 p) (𝓝[range I] (e p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he, Eventually.of_forall fun _ ↦ mem_range_self _⟩
  by_cases h₁ : a (f p) = 0
  · refine Or.inr ⟨h₁, ?_⟩
    have : IsManifold I (1 + 1) M := by norm_num; infer_instance
    have : IsManifold I (0 + 1) M := by norm_num; infer_instance
    have : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
      norm_num
      infer_instance
    have hg : ContinuousWithinAt (metricInChart I p) (range I) (e p) :=
      (contDiffOn_metricInChart (I := I) (n := 1) p).continuousOn.continuousWithinAt
        (mem_extChartAt_target p) |>.mono_of_mem_nhdsWithin ht
    have hb : (e.target ∩ e.symm ⁻¹' t.baseSet) ∈ 𝓝[range I] (e p) :=
      inter_mem ht (hi (t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)))
    have hΓ := (cov.contDiffOn_connectionCoeff (n := 0) (by simp) p).continuousOn
    have hΓ' := (hΓ _ (mem_of_mem_nhdsWithin hp hb)).mono_of_mem_nhdsWithin hb
    have hc' := eventuallyEq_of_system (r := r) (a := a) I.convex_range
      I.uniqueDiffOn hp hg hΓ' hw
      (by rwa [hr]) (by rw [hr]; exact ha h₁) hd'
    filter_upwards [he'.eventually hc', (isOpen_extChartAt_source p).mem_nhds hs] with y hy hys
    simpa only [hr, r, Function.comp_apply, e.left_inv hys, e.left_inv hs] using hy
  · refine Or.inl ⟨h₁, eventually_nhdsWithin_iff.mpr ?_⟩
    have hw' (u : E) : fderivWithin ℝ w (range I) (e p) u = a (f p) • u := by
      have hh : fderivWithin ℝ w (range I) (e p) u =
          a (r (e p)) • u - cov.connectionCoeff p (e p) u (w (e p)) :=
        (hd'.self_of_nhdsWithin hp).2.2.2 u
      rw [hh, hw, map_zero, sub_zero, hr]
    have hinj : Function.Injective (fderivWithin ℝ w (range I) (e p)) := by
      intro u v huv
      rw [hw', hw'] at huv
      exact smul_right_injective E h₁ huv
    obtain ⟨K, _, hK⟩ :=
      (fderivWithin ℝ w (range I) (e p)).toLinearMap.injective_iff_antilipschitz.mp hinj
    have hw'' : DifferentiableWithinAt ℝ w (range I) (e p) := (hd'.self_of_nhdsWithin hp).2.1
    have hne := hw''.hasFDerivWithinAt.eventually_ne (c := 0) ⟨K, hK⟩
    filter_upwards [he.eventually (eventually_nhdsWithin_iff.mp hne),
      (isOpen_extChartAt_source p).mem_nhds hs] with y hy hys
    intro hy' hdy
    apply hy ⟨mem_range_self _, fun h' ↦ hy' (e.injOn hys hs h')⟩
    unfold w
    rw [e.left_inv hys, gradient_eq_zero_iff.mpr hdy, map_zero]

end PseudoRiemannian
