/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.LocalFlow
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.BumpFunction
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.ExtChartAt

/-!
# The smooth local flow of a vector field on a manifold

A vector field `v` of class `C^n` (`1 ≤ n ≤ ∞`) near an interior point `x₀` of a manifold with
corners modelled on a Banach space has a local flow which is `C^n` jointly in time and initial point
(`exists_contMDiffOn_isMIntegralCurveOn`): there are `ε > 0`, an open `U ∋ x₀` and
`F : ℝ × M → M`, `C^n` on `(-ε, ε) × U`, with `F (0, ·) = id` and `t ↦ F (t, y)` an integral curve
of `v` on `(-ε, ε)` for `y ∈ U`. It is the chart transfer of the model-space flow
`ContDiffOn.exists_contDiffOn_isIntegralCurveOn` of the chart field
`VectorField.writtenInExtChartAt I x₀ v`, carried back to `M` by
`isMIntegralCurveOn_extChartAt_symm_comp`; `v` need not be complete.

## i. Overview

On a finite-dimensional Hausdorff manifold, a bump function in time and space globalizes it
(`exists_contMDiff_isMIntegralCurveOn`): `F` can be taken `C^n` on all of `ℝ × M`, still with
`F (0, ·) = id` and still a flow of `v` on `(-ε, ε) × U`.

**Implementation notes**

The globalized form is the one the families of `PseudoRiemannian.IsKilling.isIsometricAt_slice`
need, since their pullback connections are defined along `C¹` maps of the whole product.

## ii. Key results

* `IsMIntegralCurveOn.congr`: integral curves are local in the curve.
* `exists_contMDiffOn_isMIntegralCurveOn`: the smooth local flow.
* `exists_contMDiff_isMIntegralCurveOn`: the smooth local flow, globalized by a bump function.

## iii. Table of contents

- A. The smooth local flow of a vector field on a manifold

## iv. References

* Serge Lang, *Differential and Riemannian Manifolds*, Springer (1995), Chapter IV, §2
  (Theorem 2.6).
-/

/-!
## A. The smooth local flow of a vector field on a manifold
-/

public section

open Set Function Filter
open scoped Manifold Topology ContDiff

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

omit [IsManifold I 1 M] in
/-- A curve agreeing on `s` with an integral curve of `v` on `s` is one. -/
lemma IsMIntegralCurveOn.congr {γ γ' : ℝ → M} {s : Set ℝ} (h : IsMIntegralCurveOn γ v s)
    (hγ : EqOn γ' γ s) : IsMIntegralCurveOn γ' v s := fun t ht ↦ by
  rw [hγ ht]
  exact (h t ht).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hγ) (hγ ht)

/-- The smooth local flow of a vector field of class `C^n` (`1 ≤ n ≤ ∞`) near an interior point
`x₀` of a manifold with corners modelled on a Banach space: there are `ε > 0`, an open `U ∋ x₀`
and `F : ℝ × M → M`, `C^n` on `(-ε, ε) × U`, with `F (0, ·) = id` and `t ↦ F (t, y)` an integral
curve of `v` on `(-ε, ε)` for every `y ∈ U`. The chart transfer of the model-space flow of the
chart field; no completeness is assumed. -/
lemma exists_contMDiffOn_isMIntegralCurveOn [CompleteSpace E] {n : ℕ∞} [IsManifold I n M]
    (hn : 1 ≤ n) {x₀ : M} (hx₀ : I.IsInteriorPoint x₀)
    (hv : ∀ᶠ y in 𝓝 x₀, CMDiffAt n (T% v) y) :
    ∃ ε > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ F : ℝ × M → M,
      ContMDiffOn (𝓘(ℝ).prod I) I n F (Ioo (-ε) ε ×ˢ U) ∧ (∀ y, F (0, y) = y) ∧
      ∀ y ∈ U, IsMIntegralCurveOn (fun t ↦ F (t, y)) v (Ioo (-ε) ε) := by
  -- the chart field is `C^n` on an open set `U₀` around `c x₀` inside the chart target
  have hint : extChartAt I x₀ x₀ ∈ interior (extChartAt I x₀).target :=
    I.isInteriorPoint_iff.mp hx₀
  obtain ⟨U₀, hU₀sub, hU₀o, hU₀m⟩ := mem_nhds_iff.1
    ((VectorField.eventually_contDiffAt_writtenInExtChartAt hx₀ hv).and
      (isOpen_interior.mem_nhds hint))
  have hfU₀ : ContDiffOn ℝ n (VectorField.writtenInExtChartAt I x₀ v) U₀ :=
    fun z hz ↦ (hU₀sub hz).1.contDiffWithinAt
  -- the model-space flow of the chart field
  obtain ⟨ε, hε, V, hVo, hVm, Φ, hΦ, hΦU₀, hΦ0, hΦc⟩ :=
    hfU₀.exists_contDiffOn_isIntegralCurveOn hn hU₀o hU₀m
  set c := extChartAt I x₀ with hc
  set U : Set M := c.source ∩ c ⁻¹' V with hU
  have hUo : IsOpen U := isOpen_extChartAt_preimage' x₀ hVo
  have hx₀U : x₀ ∈ U := ⟨mem_extChartAt_source x₀, hVm⟩
  set F₁ : ℝ × M → M := fun q ↦ c.symm (Φ (q.1, c q.2)) with hF₁
  have hF₁0 {y : M} (hy : y ∈ U) : F₁ (0, y) = y := by
    simp only [hF₁, hΦ0 _ hy.2]
    exact c.left_inv hy.1
  refine ⟨ε, hε, U, hUo, hx₀U, fun q ↦ if q.1 = 0 then q.2 else F₁ q, ?_, fun y ↦ by simp,
    fun y hy ↦ ?_⟩
  · -- smoothness: chart, model-space flow, inverse chart
    refine ContMDiffOn.congr (f := F₁) (fun q hq ↦ ?_) fun q hq ↦ ?_
    · have hq₂ : c q.2 ∈ V := hq.2.2
      have hmem : (q.1, c q.2) ∈ Ioo (-ε) ε ×ˢ V := ⟨hq.1, hq₂⟩
      have h1 : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × E) n (fun q : ℝ × M ↦ (q.1, c q.2)) q :=
        contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt'
          (by rw [← extChartAt_source (I := I)]; exact hq.2.1)).comp q contMDiffAt_snd)
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) n Φ (q.1, c q.2) :=
        (hΦ.contDiffAt ((isOpen_Ioo.prod hVo).mem_nhds hmem)).contMDiffAt
      have h3 : ContMDiffAt 𝓘(ℝ, E) I n c.symm (Φ (q.1, c q.2)) :=
        (contMDiffOn_extChartAt_symm x₀).contMDiffAt
          (mem_interior_iff_mem_nhds.mp (hU₀sub (hΦU₀ hmem)).2)
      exact (h3.comp q (h2.comp q h1)).contMDiffWithinAt
    · by_cases h : q.1 = 0
      · simp only [h, ↓reduceIte]
        have hq0 : q = (0, q.2) := Prod.ext h rfl
        rw [hq0]
        exact (hF₁0 hq.2).symm
      · simp only [h, ↓reduceIte]
  · -- the orbits are chart preimages of chart solutions
    have heq : EqOn (fun t ↦ if ((t, y) : ℝ × M).1 = 0 then ((t, y) : ℝ × M).2 else F₁ (t, y))
        (c.symm ∘ fun t ↦ Φ (t, c y)) (Ioo (-ε) ε) := fun t _ ↦ by
      by_cases h : t = 0
      · simp only [h, ↓reduceIte]
        exact (hF₁0 hy).symm
      · simp only [h, ↓reduceIte, hF₁, comp_apply]
    refine IsMIntegralCurveOn.congr ?_ heq
    refine isMIntegralCurveOn_extChartAt_symm_comp (fun t ht ↦ ?_) fun t ht ↦
      (hU₀sub (hΦU₀ (show (t, c y) ∈ Ioo (-ε) ε ×ˢ V from ⟨ht, hy.2⟩))).2
    have h := (hΦc _ hy.2 t ht).hasDerivAt (isOpen_Ioo.mem_nhds ht)
    exact h

/-- The smooth local flow, globalized: on a finite-dimensional Hausdorff boundaryless
manifold, a vector field of class `C^n` (`1 ≤ n ≤ ∞`) near `x₀` has a family `F : ℝ × M → M`,
`C^n` on all of `ℝ × M`, with `F (0, ·) = id`, which is a flow of `v` on `(-ε, ε) × U` for some
`ε > 0` and open `U ∋ x₀`. It is `(t, y) ↦ φ (b (t, y) t, y)` for the local flow `φ` and a bump
function `b` around `(0, x₀)` supported in the domain of `φ`. -/
lemma exists_contMDiff_isMIntegralCurveOn [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n) {x₀ : M}
    (hv : ∀ᶠ y in 𝓝 x₀, CMDiffAt n (T% v) y) :
    ∃ ε > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ F : ℝ × M → M,
      ContMDiff (𝓘(ℝ).prod I) I n F ∧ (∀ y, F (0, y) = y) ∧
      ∀ y ∈ U, IsMIntegralCurveOn (fun t ↦ F (t, y)) v (Ioo (-ε) ε) := by
  obtain ⟨ε, hε, U, hUo, hx₀U, F₀, hF₀, hF₀0, hF₀c⟩ :=
    exists_contMDiffOn_isMIntegralCurveOn hn BoundarylessManifold.isInteriorPoint hv
  set D : Set (ℝ × M) := Ioo (-ε) ε ×ˢ U with hD
  have hDo : IsOpen D := isOpen_Ioo.prod hUo
  have h0D : ((0 : ℝ), x₀) ∈ D := ⟨⟨by linarith, hε⟩, hx₀U⟩
  -- a bump function around `(0, x₀)` supported in `D`
  obtain ⟨b, -, hbD⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ).prod I)
    ((0 : ℝ), x₀)).mem_iff.1 (hDo.mem_nhds h0D)
  have hb : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ) n b := b.contMDiff_of_le (by exact_mod_cast le_top)
  set F : ℝ × M → M := fun q ↦ F₀ (b q • q.1, q.2) with hF
  have hF₀D : ∀ q ∈ D, ContMDiffAt (𝓘(ℝ).prod I) I n F₀ q := fun q hq ↦
    hF₀.contMDiffAt (hDo.mem_nhds hq)
  -- on a neighbourhood of `(0, x₀)` the bump is `1`
  obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1 b.eventuallyEq_one
  obtain ⟨ε', hε', hε'u⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨U', hU'w, hU'o, hx₀U'⟩ := mem_nhds_iff.1 hw
  refine ⟨min ε ε', lt_min hε hε', U ∩ U', hUo.inter hU'o, ⟨hx₀U, hx₀U'⟩, F, fun q ↦ ?_,
    fun y ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hq : q ∈ tsupport b
    · have hqD := hbD hq
      have hmem : (b q • q.1, q.2) ∈ D := by
        refine ⟨?_, hqD.2⟩
        have h1 : |b q • q.1| ≤ |q.1| := by
          rw [smul_eq_mul, abs_mul, abs_of_nonneg b.nonneg]
          exact mul_le_of_le_one_left (abs_nonneg _) b.le_one
        have h2 : |q.1| < ε := abs_lt.2 ⟨hqD.1.1, hqD.1.2⟩
        exact abs_lt.1 (h1.trans_lt h2)
      have hlin : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) n
          (fun q : ℝ × M ↦ (b q • q.1, q.2)) q :=
        (hb.contMDiffAt.smul contMDiffAt_fst).prodMk contMDiffAt_snd
      exact (hF₀D _ hmem).comp q hlin
    · have h0 : b =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.1 hq
      refine contMDiffAt_snd.congr_of_eventuallyEq (h0.mono fun q' hq' ↦ ?_)
      simp only [hF, hq', Pi.zero_apply, zero_smul, hF₀0]
  · simp only [hF, smul_zero, hF₀0]
  · -- near `(t, y)` with `|t| < min ε ε'`, `y ∈ U ∩ U'`, the bump is `1`
    refine (hF₀c y hy.1).mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
      |>.congr fun t ht ↦ ?_
    have htu : t ∈ u := hε'u (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact abs_lt.2 ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
        lt_of_lt_of_le ht.2 (min_le_right _ _)⟩)
    have hb1 : b (t, y) = 1 := huw ⟨htu, hU'w hy.2⟩
    simp only [hF, hb1, one_smul]
