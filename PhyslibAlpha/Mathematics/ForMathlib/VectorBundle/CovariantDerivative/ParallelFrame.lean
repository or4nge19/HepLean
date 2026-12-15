/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.ODE.ParallelSection
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Coordinates

/-!
# Local parallel frames for flat vector bundles

## i. Overview

For a real vector bundle of finite rank on a finite-dimensional manifold with corners,
vanishing curvature of a `C¹` connection gives local parallel frames of class `C²`.

## ii. Key results

* `CovariantDerivative.connectionCoeff_flat` reads flatness in coordinates using derivatives
  within the chart image, including at the boundary.
* `CovariantDerivative.exists_isLocalFrameOn_of_curvatureTensor_eq_zero` extends any basis
  of the given fibre. The chart neighbourhood is a ball intersected with the model range.
* `CovariantDerivative.curvatureTensor_eq_zero_of_parallel_span` proves the converse for
  parallel germs spanning the fibre, even when they are linearly dependent.

## iii. Table of contents

- A. Local parallel frames for flat vector bundles

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.LocalFrame`
-/

/-!
## A. Local parallel frames for flat vector bundles
-/

public section

open Bundle (TotalSpace Trivialization)
open FiberBundle Set Filter NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {o x : M} {s : Set E} {t : Set M}

section Readout

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

/-- Covariant differentiation of a section given in a chart by `g`. The derivative within
the chart image also applies at a boundary point. -/
lemma continuousLinearMapAt_apply_of_readout (D : CovariantDerivative I F V)
    (ht : IsOpen t) (hx : x ∈ t) (htc : t ⊆ (chartAt H o).source)
    (htV : t ⊆ (trivializationAt F V o).baseSet)
    (hm : MapsTo (extChartAt I o) t s)
    {σ : Π y, V y} (hσ : MDiffAt (T% σ) x) {g : E → F}
    (hg : DifferentiableWithinAt ℝ g s (extChartAt I o x))
    (he : ∀ y ∈ t, (trivializationAt F V o).continuousLinearMapAt ℝ y (σ y) =
      g (extChartAt I o y)) (u : TangentSpace I x) :
    (trivializationAt F V o).continuousLinearMapAt ℝ x (D σ x u) =
      fderivWithin ℝ g s (extChartAt I o x)
        ((trivializationAt E (TangentSpace I) o).continuousLinearMapAt ℝ x u) +
      D.connectionCoeff o (extChartAt I o x)
        ((trivializationAt E (TangentSpace I) o).continuousLinearMapAt ℝ x u)
        (g (extChartAt I o x)) := by
  let e := trivializationAt F V o
  let eT := trivializationAt E (TangentSpace I) o
  have hxT : x ∈ eT.baseSet := by simpa [eT] using htc hx
  have hev : (fun y ↦ e.continuousLinearMapAt ℝ y (σ y)) =ᶠ[𝓝 x] g ∘ extChartAt I o := by
    filter_upwards [ht.mem_nhds hx] with y hy using he y hy
  rw [eq_flatCovariantDerivative_add_localConnectionForm e D.isCovariantDerivativeOn
    (htV hx) hσ, add_apply, map_add]
  congr 1
  · simp only [Bundle.Trivialization.flatCovariantDerivative, comp_apply]
    have hm' := mvfderivWithin_comp x (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hg)
      (mdifferentiableAt_extChartAt (I := I) (htc hx)).mdifferentiableWithinAt hm
      (ht.uniqueMDiffOn x hx)
    rw [e.continuousLinearMapAt_symmL (htV hx), hev.mvfderiv_eq,
      ← mvfderivWithin_of_mem_nhds (ht.mem_nhds hx), hm', mvfderivWithin_eq_fderivWithin,
      mfderivWithin_of_mem_nhds (ht.mem_nhds hx), comp_apply,
      VectorField.mfderiv_extChartAt_apply_eq_trivializationAt (htc hx)]
    rfl
  · rw [← he x hx, connectionCoeff_apply D (htc hx) (htV hx),
      e.symmL_continuousLinearMapAt (htV hx), eT.symmL_continuousLinearMapAt hxT]

end Readout

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 F V I] (D : CovariantDerivative I F V)
  [ContMDiffCovariantDerivative D 1]

/-- In a chart, flatness is the integrability identity for the connection coefficients.
All derivatives are within `s`, so the equation holds up to corners. -/
lemma connectionCoeff_flat (ht : IsOpen t) (hx : x ∈ t)
    (htc : t ⊆ (chartAt H o).source) (htV : t ⊆ (trivializationAt F V o).baseSet)
    (hm : MapsTo (extChartAt I o) t s) (hs : UniqueDiffOn ℝ s)
    (hΓ : DifferentiableOn ℝ (D.connectionCoeff o) s)
    (hR : D.curvatureTensor x = 0) (u v : E) (w : F) :
    let Γ := D.connectionCoeff o
    let z := extChartAt I o x
    fderivWithin ℝ Γ s z u v w - fderivWithin ℝ Γ s z v u w +
      Γ z u (Γ z v w) - Γ z v (Γ z u w) = 0 := by
  let e := trivializationAt F V o
  let eT := trivializationAt E (TangentSpace I) o
  let φ := extChartAt I o
  let Γ := D.connectionCoeff o
  have hxT : x ∈ eT.baseSet := by simpa [eT] using htc hx
  have hc (a : E) : MDiffAt (T% (fun y ↦ eT.symmL ℝ y a)) x :=
    ((eT.contMDiffOn_symmL_const (n := 1) a).contMDiffAt
      (eT.open_baseSet.mem_nhds hxT)).mdifferentiableAt one_ne_zero
  have hf : CMDiffAt 2 (T% (fun y ↦ e.symmL ℝ y w)) x :=
    (e.contMDiffOn_symmL_const (n := 2) w).contMDiffAt (e.open_baseSet.mem_nhds (htV hx))
  have hbr : VectorField.mlieBracket I (fun y ↦ eT.symmL ℝ y u) (fun y ↦ eT.symmL ℝ y v) x =
      0 := by
    have h := Bundle.Trivialization.flatCovariantDerivative_sub (p := o) (htc hx) (hc u) (hc v)
    rw [eT.flatCovariantDerivative_symmL_const v hxT,
      eT.flatCovariantDerivative_symmL_const u hxT] at h
    simpa using h.symm
  have hout (a b : E) :
      e.continuousLinearMapAt ℝ x (D (fun y ↦ D (fun y ↦ e.symmL ℝ y w) y (eT.symmL ℝ y b))
        x (eT.symmL ℝ x a)) = fderivWithin ℝ Γ s (φ x) a b w + Γ (φ x) a (Γ (φ x) b w) := by
    have hd := hΓ _ (hm hx)
    have hd' := hd.clm_apply (differentiableWithinAt_const b)
    have hg := hd'.clm_apply (differentiableWithinAt_const w)
    have he (y) (hy : y ∈ t) := (connectionCoeff_apply_eq_cov D (htc hy) (htV hy) b w).symm
    rw [D.continuousLinearMapAt_apply_of_readout ht hx htc htV hm
      (D.mdifferentiableAt_apply hf (hc b)) hg he,
      eT.continuousLinearMapAt_symmL hxT, fderivWithin_clm_apply (hs _ (hm hx)) hd'
      (differentiableWithinAt_const w), fderivWithin_clm_apply (hs _ (hm hx)) hd
      (differentiableWithinAt_const b)]
    simp [Γ, φ]
  have h := D.curvatureTensor_apply (hc u) (hc v) hf
  rw [hR, zero_apply, zero_apply, zero_apply, curvature_apply, hbr, map_zero, sub_zero] at h
  have he := congrArg (e.continuousLinearMapAt ℝ x) h.symm
  rw [map_sub, hout, hout, map_zero] at he
  dsimp only
  exact Eq.trans (by unfold Γ φ; abel) he

/-- Every basis over a point extends locally to a parallel `C²` frame if the curvature
vanishes on a neighbourhood. This includes boundary points and fibres of rank zero. -/
lemma exists_isLocalFrameOn_of_curvatureTensor_eq_zero {U : Set M} (hU : IsOpen U)
    (hR : ∀ y ∈ U, D.curvatureTensor y = 0) (ho : o ∈ U) {ι : Type*}
    (b : Module.Basis ι ℝ (V o)) :
    ∃ (u : Set M) (σ : ι → ∀ y, V y), IsOpen u ∧ o ∈ u ∧ u ⊆ U ∧
      IsLocalFrameOn I F 2 σ u ∧ (∀ i, σ i o = b i) ∧ ∀ i y, y ∈ u → D (σ i) y = 0 := by
  let e := trivializationAt F V o
  have : e.IsLinear ℝ := by unfold e; infer_instance
  let φ := extChartAt I o
  have he : o ∈ e.baseSet := mem_baseSet_trivializationAt F V o
  have hoφ : o ∈ φ.source := by rw [extChartAt_source]; exact mem_chart_source H o
  have htarget : φ.target ∈ 𝓝[range I] (φ o) := extChartAt_target_mem_nhdsWithin o
  have hnear : φ.target ∩ φ.symm ⁻¹' (e.baseSet ∩ U) ∈ 𝓝[range I] (φ o) := by
    have hc : ContinuousWithinAt φ.symm φ.target (φ o) :=
      continuousOn_extChartAt_symm o _ (φ.map_source hoφ)
    have hnb : e.baseSet ∩ U ∈ 𝓝 (φ.symm (φ o)) := by
      rw [φ.left_inv hoφ]
      exact inter_mem (e.open_baseSet.mem_nhds he) (hU.mem_nhds ho)
    exact inter_mem htarget (hc.mono_of_mem_nhdsWithin htarget hnb)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let S := range I ∩ Metric.ball (φ o) r
  let T := (chartAt H o).source ∩ φ ⁻¹' Metric.ball (φ o) r
  have hT : IsOpen T := isOpen_extChartAt_preimage o Metric.isOpen_ball
  have hTo : o ∈ T := ⟨mem_chart_source H o, Metric.mem_ball_self hr⟩
  have hST (z) (hz : z ∈ S) : z ∈ φ.target ∧ φ.symm z ∈ e.baseSet ∩ U :=
    hball ⟨hz.2, hz.1⟩
  have hm : MapsTo φ T S := fun y hy ↦
    ⟨extChartAt_target_subset_range o (φ.map_source (by rw [extChartAt_source]; exact hy.1)),
      hy.2⟩
  have hTU : T ⊆ e.baseSet ∩ U := by
    intro y hy
    have h := (hST _ (hm hy)).2
    rw [φ.left_inv (by rw [extChartAt_source]; exact hy.1)] at h
    exact h
  have hTV : T ⊆ e.baseSet := hTU.trans inter_subset_left
  have hc : Convex ℝ S := I.convex_range.inter (convex_ball _ _)
  have hs : UniqueDiffOn ℝ S := I.uniqueDiffOn.inter Metric.isOpen_ball
  have hΓ : ContDiffOn ℝ 1 (D.connectionCoeff o) S := by
    have : IsManifold I (1 + 1) M := by norm_num; infer_instance
    have : ContMDiffVectorBundle (1 + 1) F V I := by norm_num; infer_instance
    exact (D.contDiffOn_connectionCoeff (n := 1) (by norm_num) o).mono
      fun z hz ↦ ⟨(hST z hz).1, (hST z hz).2.1⟩
  let Γ := D.connectionCoeff o
  have hflat (z : E) (hz : z ∈ S) (a c : E) (w : F) :
      fderivWithin ℝ Γ S z a c w - fderivWithin ℝ Γ S z c a w +
        Γ z a (Γ z c w) - Γ z c (Γ z a w) = 0 := by
    have hzt := (hST z hz).1
    have ht : φ.symm z ∈ T := by
      refine ⟨?_, ?_⟩
      · rw [← extChartAt_source I]
        exact φ.map_target hzt
      · rw [mem_preimage, φ.right_inv hzt]
        exact hz.2
    have h := D.connectionCoeff_flat hT ht inter_subset_left hTV hm hs
      (hΓ.differentiableOn one_ne_zero) (hR _ (hTU ht).2) a c w
    dsimp only at h
    rw [φ.right_inv hzt] at h
    exact h
  let B := b.map (e.continuousLinearEquivAt ℝ o he).toLinearEquiv
  have : Finite ι := Module.Finite.finite_basis B
  let _ := Fintype.ofFinite ι
  choose g hgo hg hd using fun i ↦ ODE.exists_contDiffOn_of_flat hs hc hΓ hflat (hm hTo) (B i)
  let σ : ι → ∀ y, V y := fun i y ↦ e.symmL ℝ y (g i (φ y))
  have readout (i) (y) (hy : y ∈ T) : e.continuousLinearMapAt ℝ y (σ i y) = g i (φ y) :=
    e.continuousLinearMapAt_symmL (hTV hy) _
  have hcoord (i) : ContMDiffOn I 𝓘(ℝ, F) 2 (g i ∘ φ) T :=
    (contMDiffOn_iff_contDiffOn.mpr (hg i)).comp
      ((contMDiffOn_extChartAt (I := I) (x := o)).mono inter_subset_left) hm
  have hσ (i) : CMDiff[T] 2 (T% (σ i)) := by
    refine (e.contMDiffOn_section_iff hT hTV).mpr ((hcoord i).congr fun y hy ↦ ?_)
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ (hTV hy), readout i y hy]
    rfl
  have hnear' : ∀ᶠ y in 𝓝 o, LinearIndependent ℝ (fun i ↦ g i (φ y)) := by
    have ht : Tendsto (fun y i ↦ g i (φ y)) (𝓝 o) (𝓝 ⇑B) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      rw [← hgo i]
      exact ((hcoord i).continuousOn.continuousAt (hT.mem_nhds hTo))
    exact ht.eventually B.linearIndependent.eventually
  obtain ⟨u, hu, huo, hut⟩ := mem_nhds_iff.mp (inter_mem (hT.mem_nhds hTo) hnear')
  have huT : u ⊆ T := hu.trans inter_subset_left
  have hb (y) (hy : y ∈ u) : ∃ c : Module.Basis ι ℝ (V y), ⇑c = fun i ↦ σ i y := by
    let B' := basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ g i (φ y)) (hu hy).2
      (Module.finrank_eq_card_basis B).symm
    refine ⟨B'.map (e.continuousLinearEquivAt ℝ y (hTV (huT hy))).symm.toLinearEquiv, ?_⟩
    funext i
    simp [B', σ, e.symmL_apply (R := ℝ) (hTV (huT hy))]
  refine ⟨u, σ, huo, hut, huT.trans (hTU.trans inter_subset_right),
    ⟨?_, ?_, fun i ↦ (hσ i).mono huT⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨c, heq⟩ := hb y hy
    rw [← heq]
    exact c.linearIndependent
  · intro y hy
    obtain ⟨c, heq⟩ := hb y hy
    rw [← heq, c.span_eq]
  · intro i
    unfold σ
    rw [hgo i]
    rw [← e.symm_continuousLinearEquivAt_eq (R := ℝ) he]
    exact (e.continuousLinearEquivAt ℝ o he).symm_apply_apply (b i)
  · intro i y hy
    have hyt := huT hy
    have hmd := ((hσ i).contMDiffAt (hT.mem_nhds hyt)).mdifferentiableAt two_ne_zero
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h := D.continuousLinearMapAt_apply_of_readout hT hyt inter_subset_left hTV hm
      hmd ((hg i).differentiableOn two_ne_zero _ (hm hyt)) (readout i) v
    rw [hd i _ (hm hyt), neg_add_cancel] at h
    rw [← e.symmL_continuousLinearMapAt (R := ℝ) (hTV hyt) (D (σ i) y v), h, map_zero, zero_apply]

/-- The converse uses only the regularity, spanning and parallelism of the sections.
In particular, a parallel local frame forces curvature to vanish. -/
lemma curvatureTensor_eq_zero_of_parallel_span {ι : Type*} {σ : ι → ∀ y, V y}
    (hσ : ∀ i, CMDiffAt 2 (T% (σ i)) x)
    (hgen : ⊤ ≤ Submodule.span ℝ (range (fun i ↦ σ i x)))
    (hp : ∀ i, ∀ᶠ y in 𝓝 x, D (σ i) y = 0) : D.curvatureTensor x = 0 := by
  refine (D.curvatureTensor_eq_zero_iff x).mpr fun X Y τ hX hY hτ ↦ ?_
  rw [← D.curvatureTensor_apply hX hY hτ]
  let L := (D.curvatureTensor x (X x) (Y x)).toLinearMap
  have hker : Submodule.span ℝ (range (fun i ↦ σ i x)) ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hd (Z : ∀ y, TangentSpace I y) (hZ : MDiffAt (T% Z) x) :
        D (fun y ↦ D (σ i) y (Z y)) x = 0 := by
      have h := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (D.mdifferentiableAt_apply (hσ i) hZ) (σ' := 0)
        (Bundle.mdifferentiableAt_zeroSection ..) univ_mem
        ((hp i).mono fun y hy ↦ by rw [hy]; rfl)
      rw [h, D.zero]
      rfl
    refine LinearMap.mem_ker.mpr ?_
    dsimp only [L, coe_coe]
    rw [D.curvatureTensor_apply hX hY (hσ i), curvature_apply, hd X hX, hd Y hY,
      (hp i).self_of_nhds, zero_apply, zero_apply, zero_apply, sub_zero, sub_zero]
  exact LinearMap.mem_ker.mp (hker (hgen (by trivial : τ x ∈ (⊤ : Submodule ℝ (V x)))))

end CovariantDerivative
