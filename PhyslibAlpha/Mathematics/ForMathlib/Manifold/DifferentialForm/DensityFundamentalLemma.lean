/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.BumpFunction
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.DensityPositivity
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.VolumeDensity

/-!
# The fundamental lemma of the calculus of variations, integral form

On a Hausdorff manifold, a density with values in a Banach space whose product with every
compactly supported `C^r` test function, `r ≤ ∞`, is integrable with vanishing integral has a
chart-null support, that is Haar-null in every chart (du Bois-Reymond; Bourbaki's *localement
négligeable*, *Variétés* 10.1.3).

## i. Overview

At a point
where its chart density is continuous it vanishes; a continuous `f` with `∫ h f dμ_g = 0` for
every test function `h` vanishes where `g` is nondegenerate, in any signature.

**Implementation notes**

The proof uses one chart per point and no measure on `M`. A test function of the model,
supported in the interior of the chart target and extended by zero
(`contMDiff_indicator_comp_extChartAt`), integrates against `ρ` as against the chart density
(`Manifold.densityIntegral_indicator_comp_extChartAt_smul`), so Mathlib's
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` applies on that interior; the rest of the
target lies in the frontier of the convex model range, which is Haar-null
(`Convex.addHaar_frontier`). So manifolds with corners are included, with test functions of every
class `r ≤ ∞` that the manifold carries. The pointwise forms ask continuity at the point: the point
mass `Manifold.exists_densityIntegral_smul_eq_zero_of_ne_zero` on `ℝ` is nonzero at `0` and
integrates to `0` against every function.

## ii. Key results

* `Manifold.addHaar_setOf_ne_zero_of_densityIntegral_smul_eq_zero`: the integral form.
* `Manifold.eq_zero_of_densityIntegral_smul_eq_zero`: the pointwise form, at a point of chart
  continuity.
* `Manifold.eq_zero_of_forall_densityIntegral_smul_eq_zero`: densities with continuous chart
  densities, with no integrability hypothesis.
* `Manifold.eq_zero_of_forall_densityIntegral_smul_smul_eq_zero`,
  `Manifold.eq_zero_of_forall_densityIntegral_volumeDensity_eq_zero`: `∫ h f dμ = 0` for every test
  function `h`, against a density `μ` or the volume density of a field of bilinear forms.

## iii. Table of contents

- A. The fundamental lemma of the calculus of variations, integral form

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1.3.
-/

/-!
## A. The fundamental lemma of the calculus of variations, integral form
-/

@[expose] public section

open Set MeasureTheory Module Function Bundle Filter Metric
open scoped Manifold Topology ContDiff

noncomputable section

section FundamentalLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
  [Fact (finrank ℝ E = n)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The chart density of `h • ρ` is `h`, read through the chart, times the chart density of
`ρ`. -/
lemma Manifold.chartDensity_smul (h : M → ℝ)
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (x₀ : M) (y : E) :
    Manifold.chartDensity I (fun x ↦ h x • ρ x) x₀ y =
      h ((extChartAt I x₀).symm y) • Manifold.chartDensity I ρ x₀ y :=
  rfl

/-- For `ψ` supported in the chart target at `x₀`, the density `ψ ∘ φ • ρ`, extended by zero off
the chart, integrates as `ψ` against the chart density. No integrability is assumed: off it both
sides vanish. -/
lemma Manifold.densityIntegral_indicator_comp_extChartAt_smul
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {x₀ : M} {ψ : E → ℝ}
    (hψ : support ψ ⊆ (extChartAt I x₀).target) :
    Manifold.densityIntegral I (fun x ↦
        (extChartAt I x₀).source.indicator (ψ ∘ extChartAt I x₀) x • ρ x) =
      ∫ y, ψ y • Manifold.chartDensity I ρ x₀ y
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  rw [Manifold.densityIntegral_eq_setIntegral I (x₀ := x₀)
      fun x hx ↦ by_contra fun hs ↦ hx (by
        simp only [indicator_of_notMem hs]
        exact zero_smul ℝ _)]
  refine (setIntegral_congr_fun ((inter_eq_left
    (t := (extChartAt I x₀).symm ⁻¹' (extChartAt I x₀).source)).2
      (fun _ hy ↦ (extChartAt I x₀).map_target hy) ▸
    (isOpen_extChartAt_source x₀).measurableSet_extChartAt_target_inter I x₀)
      fun y hy ↦ ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_)
  · rw [Manifold.chartDensity_smul, indicator_of_mem ((extChartAt I x₀).map_target hy),
      comp_apply, (extChartAt I x₀).right_inv hy]
  · rw [notMem_support.1 fun h ↦ hy (hψ h), zero_smul]

/-- On a Hausdorff manifold of class `C^r`, `r ≤ ∞`, if `h • ρ` is integrable for every compactly
supported `C^r` function `h`, the chart density at every `x₀` is locally integrable on the
interior of the chart target. -/
lemma Manifold.locallyIntegrableOn_chartDensity_interior [T2Space M] {r : ℕ∞ω} (hr : r ≤ ∞)
    [IsManifold I r M] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.DensityIntegrable I fun x ↦ h x • ρ x) (x₀ : M) :
    LocallyIntegrableOn (Manifold.chartDensity I ρ x₀) (interior (extChartAt I x₀).target)
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  intro z hz
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  let ψ : ContDiffBump z := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hψt : tsupport ψ ∩ range I ⊆ (extChartAt I x₀).target := fun y hy ↦
    interior_subset (hδs (closedBall_subset_ball (half_lt_self hδ) (ψ.tsupport_eq ▸ hy.1)))
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hi _
    (contMDiff_indicator_comp_extChartAt ((ψ.contDiff (n := ⊤)).of_le hr) ψ.hasCompactSupport
      hψt) (hasCompactSupport_indicator_comp_extChartAt ψ.hasCompactSupport hψt)
  refine ⟨ball z (δ / 4), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (by positivity)),
    ((Manifold.integrableOn_chartDensity_target I _ hP hint hsum x₀).mono_set fun y hy ↦
      interior_subset (hδs (ball_subset_ball (by linarith) hy))).congr_fun (fun y hy ↦ ?_)
      measurableSet_ball⟩
  rw [Manifold.chartDensity_smul, indicator_of_mem ((extChartAt I x₀).map_target
      (interior_subset (hδs (ball_subset_ball (by linarith) hy)))), comp_apply,
    (extChartAt I x₀).right_inv (interior_subset (hδs (ball_subset_ball (by linarith) hy))),
    ψ.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]

variable [CompleteSpace W]

/-- The **fundamental lemma of the calculus of variations**, integral form (du Bois-Reymond), on
a Hausdorff manifold with corners: a density, with `h • ρ` integrable for
every `C^r` test function `h`, whose integral against every test function vanishes has a
chart-null support. Test functions are of any class `r ≤ ∞` that the manifold carries. -/
lemma Manifold.addHaar_setOf_ne_zero_of_densityIntegral_smul_eq_zero [T2Space M] {r : ℕ∞ω}
    (hr : r ≤ ∞) [IsManifold I r M] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.DensityIntegrable I fun x ↦ h x • ρ x)
    (h0 : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.densityIntegral I (fun x ↦ h x • ρ x) = 0) (x₀ : M) :
    Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' {x | ρ x ≠ 0}) =
      0 := by
  have hT : MeasurableSet ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' univ) := by
    rw [preimage_univ, inter_univ]
    exact (inter_eq_left (t := (extChartAt I x₀).symm ⁻¹' (extChartAt I x₀).source)).2
      (fun _ hy ↦ (extChartAt I x₀).map_target hy) ▸
      (isOpen_extChartAt_source x₀).measurableSet_extChartAt_target_inter I x₀
  simpa only [univ_inter] using
    Manifold.addHaar_extChartAt_target_inter_eq_zero_of_ae_chartDensity_eq_zero I _ hT
    ((ae_restrict_iff' hT).2 (by
      filter_upwards [isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (Manifold.locallyIntegrableOn_chartDensity_interior I hr hi x₀)
        fun g hg hgc hgs ↦ (Manifold.densityIntegral_indicator_comp_extChartAt_smul I
          ((subset_tsupport g).trans (hgs.trans interior_subset))).symm.trans
          (h0 _ (contMDiff_indicator_comp_extChartAt (hg.of_le hr) hgc
            fun y hy ↦ interior_subset (hgs hy.1))
            (hasCompactSupport_indicator_comp_extChartAt hgc
              fun y hy ↦ interior_subset (hgs hy.1))),
        measure_eq_zero_iff_ae_notMem.1 (I.convex_range.addHaar_frontier
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar)] with y hy hfr hyT
      refine hy ?_
      rw [extChartAt_target, interior_inter,
        ((chartAt H x₀).open_target.preimage I.continuous_symm).interior_eq]
      exact ⟨((extChartAt_target I x₀).subset hyT.1).1, by_contra fun h ↦
        hfr ⟨subset_closure (extChartAt_target_subset_range x₀ hyT.1), h⟩⟩))

/-- The fundamental lemma at a point of continuity: under the hypotheses of the integral form,
`ρ` vanishes wherever its chart density is continuous at the centre. -/
lemma Manifold.eq_zero_of_densityIntegral_smul_eq_zero [T2Space M] {r : ℕ∞ω} (hr : r ≤ ∞)
    [IsManifold I r M] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.DensityIntegrable I fun x ↦ h x • ρ x)
    (h0 : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.densityIntegral I (fun x ↦ h x • ρ x) = 0) {x : M}
    (hc : ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I) (extChartAt I x x)) :
    ρ x = 0 :=
  Manifold.eq_zero_of_continuousWithinAt_chartDensity I
    (Manifold.addHaar_setOf_ne_zero_of_densityIntegral_smul_eq_zero I hr hi h0 x) hc

/-- The fundamental lemma for a density whose chart densities are continuous: no integrability
hypothesis, the test pairings being compactly supported and continuous
(`Manifold.densityIntegrable_of_continuousWithinAt`). -/
lemma Manifold.eq_zero_of_forall_densityIntegral_smul_eq_zero [T2Space M] {r : ℕ∞ω}
    (hr : r ≤ ∞) [IsManifold I r M] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hc : ∀ x, ContinuousWithinAt (Manifold.chartDensity I ρ x) (range I) (extChartAt I x x))
    (h0 : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.densityIntegral I (fun x ↦ h x • ρ x) = 0) :
    ρ = 0 := by
  funext x
  refine Manifold.eq_zero_of_densityIntegral_smul_eq_zero I hr (fun h hh hhc ↦ ?_) h0 (hc x)
  refine Manifold.densityIntegrable_of_continuousWithinAt I (K := tsupport h) hhc
    (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]) fun y _ ↦ ?_
  exact (hh.continuous.continuousAt.comp_continuousWithinAt
    (((continuousOn_extChartAt_symm y).continuousWithinAt
      (mem_extChartAt_target y)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin y))).smul (hc y)

/-- The fundamental lemma against a density: for a real density `μ` and
continuous chart densities, and `f` continuous, `∫ h f dμ = 0` for every test function `h` forces
`f x = 0` wherever `μ x ≠ 0`. -/
lemma Manifold.eq_zero_of_forall_densityIntegral_smul_smul_eq_zero [T2Space M] {r : ℕ∞ω}
    (hr : r ≤ ∞) [IsManifold I r M] {μ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n)}
    (hμc : ∀ x, ContinuousWithinAt (Manifold.chartDensity I μ x) (range I) (extChartAt I x x))
    {f : M → W} (hf : Continuous f)
    (h0 : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.densityIntegral I (fun x ↦ (h x • μ x).smulRight (f x)) = 0) {x : M}
    (hx : μ x ≠ 0) : f x = 0 := by
  obtain ⟨b, hb⟩ : ∃ b, μ x b ≠ 0 := not_forall.1 fun h ↦ hx (Module.Density.ext h)
  exact (smul_eq_zero.1 (DFunLike.congr_fun (congrFun
    (Manifold.eq_zero_of_forall_densityIntegral_smul_eq_zero
    I hr (ρ := fun x ↦ (μ x).smulRight (f x))
    (fun y ↦ (hμc y).smul (hf.continuousAt.comp_continuousWithinAt
      (((continuousOn_extChartAt_symm y).continuousWithinAt
        (mem_extChartAt_target y)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin y))))
    fun h hh hhc ↦ by simpa only [Module.Density.smul_smulRight] using h0 h hh hhc) x)
      b)).resolve_left hb

/-- The fundamental lemma against the volume density of a continuous field `g` of bilinear forms
of any signature: if `f` is continuous and `∫ h f dμ_g = 0` for every test function `h`, then `f`
vanishes wherever `g` is nondegenerate. -/
lemma Manifold.eq_zero_of_forall_densityIntegral_volumeDensity_eq_zero [T2Space M]
    {r : ℕ∞ω} (hr : r ≤ ∞) [IsManifold I r M]
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)))
    {f : M → W} (hf : Continuous f)
    (h0 : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) r h → HasCompactSupport h →
      Manifold.densityIntegral I
        (fun x ↦ (h x • Manifold.volumeDensity (n := n) I g x).smulRight (f x)) = 0)
    {x : M} (hnd : ∀ v : TangentSpace I x, (∀ w, g x v w = 0) → v = 0) : f x = 0 :=
  Manifold.eq_zero_of_forall_densityIntegral_smul_smul_eq_zero I hr
    (fun y ↦ Manifold.continuousWithinAt_chartDensity_volumeDensity I (hg y)) hf h0
    fun h ↦ (Manifold.volumeDensity_ne_zero_iff I g x _).2
      ⟨(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).linearIndependent, hnd⟩
        (DFunLike.congr_fun h _)

end FundamentalLemma
