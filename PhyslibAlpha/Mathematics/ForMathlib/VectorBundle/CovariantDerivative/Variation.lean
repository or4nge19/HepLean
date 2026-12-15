/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Variation
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Geodesic
import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve.Parallel

/-!
# Variations with prescribed velocity and covariant acceleration

In one chart the quadratic term is the prescribed acceleration minus the connection
term.

## i. Overview

The two endpoint curves are interpolated exactly. Each of the three coordinate
fields is paired with its derivative along the interval, including one-sided derivatives.
This gives mixed derivatives in the order needed to vary the speed twice.

The piecewise construction chooses one transverse curve at each new seam. Connected
induction joins the adjacent variations. A condition on the varied curves that survives
concatenation can be imposed even on a punctured neighbourhood of zero.

## ii. Key results

* `exists_variation_of_forall_chart`
* `exists_variation_in_chart`
* `exists_piecewise_variation_with_endpoints`

## iii. Table of contents

- A. Variations with prescribed velocity and covariant acceleration

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Variation`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Geodesic`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.AlongCurve.Parallel`
-/

/-!
## A. Variations with prescribed velocity and covariant acceleration
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I 2 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  {γ : ℝ → M} {V A : ∀ t, TangentSpace I (γ t)} {a b : ℝ}

/-- To vary a curve with moving endpoints and prescribed first and second variation
fields, it suffices to do so on each regular chart interval. The condition on the
varied curves may be imposed on any filter of parameters, for instance the punctured
neighbourhood of zero. It must be preserved by joining two arcs that agree at the seam. -/
lemma exists_variation_of_forall_chart
    (hab : a < b) (hint : ∀ t ∈ Icc a b, I.IsInteriorPoint (γ t))
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) a b)
    (hA : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) a b)
    {l : Filter ℝ} {P : ℝ → ℝ → (ℝ → M) → Prop}
    (hjoin : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b → ∀ f g h,
      P x y f → P y z g → EqOn f h (Icc x y) → EqOn g h (Icc y z) → P x z h) :
    let Q := fun t (f : ℝ → M) ↦ ContMDiffAt 𝓘(ℝ) I 2 f 0 ∧
      velocity I f 0 = ⟨γ t, V t⟩ ∧
      (⟨f 0, cov.accelerationWithin f univ 0⟩ : TangentBundle I M) = ⟨γ t, A t⟩
    let varies := fun x y ↦ ∀ L R, Q x L → Q y R → ∃ Y : ℝ → ℝ → M,
      (∀ t ∈ Icc x y, Q t (fun r ↦ Y r t)) ∧ ∀ᶠ r in l, Y r x = L r ∧ Y r y = R r ∧ P x y (Y r)
    (∀ x y, a ≤ x → x < y → y ≤ b → ∀ p : M,
      (∀ t ∈ Icc x y, γ t ∈ (chartAt H p).source ∧
        extChartAt I p (γ t) ∈ interior (extChartAt I p).target) →
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) (Icc x y) →
      ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) (Icc x y) →
      varies x y) → varies a b := by
  intro Q varies hpiece
  have join (x y z : ℝ) (hx : a ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ b)
      (h₁ : varies x y) (h₂ : varies y z) : varies x z := by
    intro L R hL hR
    obtain ⟨B, hB⟩ := cov.exists_curve_velocity_acceleration
      (hint y ⟨hx.trans hxy.le, hyz.le.trans hz⟩) (V y) (A y)
    obtain ⟨F, hF, hf⟩ := h₁ L B hL hB
    obtain ⟨G, hG, hg⟩ := h₂ B R hB hR
    let Y (r t : ℝ) := if t ≤ y then F r t else G r t
    refine ⟨Y, ?_, ?_⟩
    · intro t ht
      rcases le_or_gt t y with h | h
      · simpa only [Y, ite_eq_left h] using hF t ⟨ht.1, h⟩
      · simpa only [Y, ite_eq_right h.not_ge] using hG t ⟨h.le, ht.2⟩
    · filter_upwards [hf, hg] with r hr hs
      refine ⟨(ite_eq_left hxy.le).trans hr.1, (ite_eq_right hyz.not_ge).trans hs.2.1,
        hjoin x y z hx hxy hyz hz (F r) (G r) (Y r) hr.2.2 hs.2.2
          (fun t ht ↦ (ite_eq_left ht.2).symm) ?_⟩
      intro t ht
      rcases ht.1.eq_or_lt with rfl | h
      · exact hs.1.trans (hr.2.1.symm.trans (ite_eq_left le_rfl).symm)
      · exact (ite_eq_right h.not_ge).symm
  have hγ : ContinuousOn γ (Icc a b) :=
    (FiberBundle.continuous_proj E (TangentSpace I)).comp_continuousOn hV.continuousOn
  obtain ⟨-, S, hS⟩ := hV
  obtain ⟨-, T, hT⟩ := hA
  -- Quantifying over subintervals makes the relation transitive even for a
  -- nonmonotone triple of parameters in connected induction.
  let D (x y : ℝ) := ∀ u v, x ≤ u → u < v → v ≤ y → varies u v
  refine isPreconnected_Icc.induction₂' D ?_ ?_ (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) a b le_rfl hab le_rfl
  · intro o ho
    let p := γ o
    let U := (chartAt H p).source ∩ (extChartAt I p) ⁻¹' interior (extChartAt I p).target
    have hu : U ∈ 𝓝 (γ o) := inter_mem ((chartAt H p).open_source.mem_nhds
      (mem_chart_source H p)) ((continuousAt_extChartAt p).preimage_mem_nhds
        (isOpen_interior.mem_nhds (I.isInteriorPoint_iff.mp (hint o ho))))
    let B := (S ∪ T).erase o
    have hB : (B : Set ℝ)ᶜ ∈ 𝓝 o := B.finite_toSet.isClosed.isOpen_compl.mem_nhds
      (by simp [B])
    filter_upwards [ordConnected_Icc.eventually_uIcc_subset_preimage ho (hγ o ho) hu,
      ordConnected_Icc.eventually_uIcc_subset_preimage ho continuousWithinAt_id hB] with y hy hy'
    have piece (u v : ℝ) (huv : u < v) (hs : Icc u v ⊆ uIcc o y)
        (hout : o ∉ Ioo u v) : varies u v := by
      have ha := (hy (hs (left_mem_Icc.mpr huv.le))).1.1
      have hb := (hy (hs (right_mem_Icc.mpr huv.le))).1.2
      have hn (t : ℝ) (ht : t ∈ S ∪ T) (hi : t ∈ Ioo u v) : False :=
        (hy' (hs (Ioo_subset_Icc_self hi))).2
          (Finset.mem_erase.mpr ⟨fun h ↦ hout (h ▸ hi), ht⟩)
      exact hpiece u v ha huv hb p (fun t ht ↦ (hy (hs ht)).2)
        (hS u v ha hb (fun t ht ↦ hn t (Finset.mem_union_left _ ht)))
        (hT u v ha hb (fun t ht ↦ hn t (Finset.mem_union_right _ ht)))
    constructor
    · intro u v hu huv hv
      apply piece u v huv
      · rw [uIcc_of_le (hu.trans (huv.le.trans hv))]
        exact Icc_subset_Icc hu hv
      · exact fun h ↦ h.1.not_ge hu
    · intro u v hu huv hv
      apply piece u v huv
      · rw [uIcc_of_ge (hu.trans (huv.le.trans hv))]
        exact Icc_subset_Icc hu hv
      · exact fun h ↦ h.2.not_ge hv
  · intro x y z hx _ hz hxy hyz u v hu huv hv
    rcases le_or_gt v y with h | h
    · exact hxy u v hu huv h
    rcases le_or_gt y u with h' | h'
    · exact hyz u v h' huv hv
    exact join u y v (hx.1.trans hu) h' h (hv.trans hz.2)
      (hxy u y hu h' le_rfl) (hyz y v le_rfl h hv)

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]
  {γ : ℝ → M} {V A : ∀ t, TangentSpace I (γ t)} {a b : ℝ} {L R : ℝ → M}

/-- Realise two fields along a curve in a chart as the velocity and acceleration of
a variation with given endpoint curves. The parameter set may have boundary.
The pairs `X, U, W` include the longitudinal derivatives of all three fields. -/
lemma exists_variation_in_chart {s : Set ℝ} {p : M}
    (hs : UniqueDiffOn ℝ s) (hcomp : IsCompact s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hchart : ∀ t ∈ s, γ t ∈ (chartAt H p).source ∧
      extChartAt I p (γ t) ∈ interior (extChartAt I p).target)
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) s)
    (hA : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) s)
    (hL : ContMDiffAt 𝓘(ℝ) I 2 L 0) (hR : ContMDiffAt 𝓘(ℝ) I 2 R 0)
    (hlv : velocity I L 0 = ⟨γ a, V a⟩) (hrv : velocity I R 0 = ⟨γ b, V b⟩)
    (hla : (⟨L 0, cov.accelerationWithin L univ 0⟩ : TangentBundle I M) = ⟨γ a, A a⟩)
    (hra : (⟨R 0, cov.accelerationWithin R univ 0⟩ : TangentBundle I M) = ⟨γ b, A b⟩) :
    ∃ X U W : ℝ → ℝ → E × E,
      let Y := fun r t ↦ (extChartAt I p).symm (X r t).1
      (∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 (fun r ↦ Y r t) 0 ∧
        velocity I (fun r ↦ Y r t) 0 = ⟨γ t, V t⟩ ∧
        (⟨Y 0 t, cov.accelerationWithin (fun r ↦ Y r t) univ 0⟩ : TangentBundle I M) =
          ⟨γ t, A t⟩) ∧
      (∀ᶠ r in 𝓝 (0 : ℝ), Y r a = L r ∧ Y r b = R r ∧ ContMDiffOn 𝓘(ℝ) I 1 (Y r) s ∧
        ∀ t ∈ s, (X r t).1 ∈ interior (extChartAt I p).target ∧
          HasDerivAt (fun u ↦ X u t) (U r t) r ∧ HasDerivAt (fun u ↦ U u t) (W r t) r) ∧
      (let e := trivializationAt E (TangentSpace I) p
       let x := extChartAt I p ∘ γ
       let v := fun t ↦ e.continuousLinearMapAt ℝ (γ t) (V t)
       let w := fun t ↦ e.continuousLinearMapAt ℝ (γ t) (A t) -
         cov.connectionCoeff p (x t) (v t) (v t)
       ∀ t, X 0 t = (x t, derivWithin x s t) ∧ U 0 t = (v t, derivWithin v s t) ∧
         W 0 t = (w t, derivWithin w s t)) ∧
      ∀ F ∈ ({X, U, W} : Set (ℝ → ℝ → E × E)),
        (∀ r, ContDiffOn ℝ 1 (fun t ↦ (F r t).1) s ∧
          ∀ t ∈ s, HasDerivWithinAt (fun z ↦ (F r z).1) (F r t).2 s t) ∧
        ∀ t ∈ s, ContinuousWithinAt (Function.uncurry F) (univ ×ˢ s) (0, t) := by
  let e := trivializationAt E (TangentSpace I) p
  let φ := extChartAt I p
  let x := φ ∘ γ
  let v (t : ℝ) := e.continuousLinearMapAt ℝ (γ t) (V t)
  let w (t : ℝ) := e.continuousLinearMapAt ℝ (γ t) (A t) -
    cov.connectionCoeff p (x t) (v t) (v t)
  have he (t : ℝ) (ht : t ∈ s) : γ t ∈ e.baseSet := by simpa [e] using (hchart t ht).1
  have hx : ContDiffOn ℝ 1 x s := fun t ht ↦ contMDiffWithinAt_iff_contDiffWithinAt.mp
    ((contMDiffAt_extChartAt' (I := I) (hchart t ht).1).comp_contMDiffWithinAt t
      (contMDiffWithinAt_totalSpace_iff.mp (hV t ht)).1)
  have hd {B : ∀ t, TangentSpace I (γ t)}
      (hB : ContMDiffOn 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, B t⟩ : TangentBundle I M)) s) :
      ContDiffOn ℝ 1 (fun t ↦ e.continuousLinearMapAt ℝ (γ t) (B t)) s := by
    have hm : MapsTo (fun t ↦ (⟨γ t, B t⟩ : TangentBundle I M)) s e.source :=
      fun t ht ↦ e.mem_source.mpr (he t ht)
    exact (contMDiffOn_iff_contDiffOn.mp ((e.contMDiffOn_iff hm).mp hB).2).congr
      fun t ht ↦ e.continuousLinearMapAt_apply_of_mem ℝ (he t ht) (B t)
  have hv : ContDiffOn ℝ 1 v s := hd hV
  have hw : ContDiffOn ℝ 1 w s := by
    have : IsManifold I (1 + 1) M := by norm_num; infer_instance
    have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
      norm_num; infer_instance
    have hΓ := cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) p
    refine (hd hA).sub (((hΓ.comp hx ?_).clm_apply hv).clm_apply hv)
    intro t ht
    have h : γ t ∈ φ.source := by simpa [φ] using (hchart t ht).1
    refine ⟨φ.map_source h, ?_⟩
    simp only [mem_preimage, x, Function.comp_apply, φ, (extChartAt I p).left_inv h]
    exact he t ht
  have endpoint {c : ℝ} (hc : c ∈ s) {f : ℝ → M} (hf : ContMDiffAt 𝓘(ℝ) I 2 f 0)
      (hf₁ : velocity I f 0 = ⟨γ c, V c⟩)
      (hf₂ : (⟨f 0, cov.accelerationWithin f univ 0⟩ : TangentBundle I M) = ⟨γ c, A c⟩) :
      ContDiffAt ℝ 2 (φ ∘ f) 0 ∧ (φ ∘ f) 0 = x c ∧ deriv (φ ∘ f) 0 = v c ∧
      deriv (deriv (φ ∘ f)) 0 = w c ∧ ∀ᶠ r in 𝓝 0, f r ∈ φ.source := by
    have hf₀ : f 0 = γ c := congrArg TotalSpace.proj hf₁
    have hp : f 0 ∈ (chartAt H p).source := hf₀.symm ▸ (hchart c hc).1
    have h := (cov.velocity_acceleration_eq_iff (hchart c hc).1 hf hf₀ (V c) (A c)).mp
      ⟨hf₁, hf₂⟩
    refine ⟨contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' hp).comp 0 hf),
      congrArg φ hf₀, h.1, ?_, ?_⟩
    · simpa only [Function.comp_apply, hf₀] using! h.2
    · exact hf.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds
        (by simpa [φ] using hp))
  obtain ⟨hLc, hl, hl₁, hl₂, hLs⟩ := endpoint ha hL hlv hla
  obtain ⟨hRc, hr, hr₁, hr₂, hRs⟩ := endpoint hb hR hrv hra
  obtain ⟨X, U, W, hend, hzero, hC, hder, hreg⟩ :=
    _root_.exists_variation_with_endpoints hab hs hx hv hw hLc hRc hl hr hl₁ hr₁ hl₂ hr₂
  let Y (r t : ℝ) := φ.symm (X r t).1
  have hX := hreg X (by simp)
  have hnear := hcomp.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun r t ↦ t ∈ s → (X r t).1 ∈ interior φ.target) fun t ht ↦ by
      have h : (X 0 t).1 ∈ interior φ.target := by rw [(hzero t).1]; exact (hchart t ht).2
      have h' := (hX.2 t ht).fst.preimage_mem_nhdsWithin (isOpen_interior.mem_nhds h)
      filter_upwards [eventually_nhdsWithin_iff.mp h'] with z hz hzt
      exact hz ⟨mem_univ _, hzt⟩
  refine ⟨X, U, W, ?_, ?_, hzero, hreg⟩
  · intro t ht
    let f (r : ℝ) := (X r t).1
    have h₀ : f 0 = φ (γ t) := congrArg Prod.fst (hzero t).1
    have hft : ContDiffAt ℝ 2 f 0 := (hC t).fst
    have htar : φ.target ∈ 𝓝 (f 0) := h₀.symm ▸ mem_interior_iff_mem_nhds.mp (hchart t ht).2
    have hc : ContMDiffAt 𝓘(ℝ) I 2 (fun r ↦ Y r t) 0 :=
      ((contMDiffOn_extChartAt_symm (I := I) (n := 2) p).contMDiffAt htar).comp 0
        (contMDiffAt_iff_contDiffAt.mpr hft)
    have hy : Y 0 t = γ t :=
      (congrArg φ.symm h₀).trans (φ.left_inv (by simpa [φ] using (hchart t ht).1))
    have heq : φ ∘ (fun r ↦ Y r t) =ᶠ[𝓝 0] f := by
      filter_upwards [hnear] with r hr'
      exact φ.right_inv (interior_subset (hr' t ht ht))
    have hd₁ : deriv f =ᶠ[𝓝 0] fun r ↦ (U r t).1 := by
      filter_upwards [hder] with r h
      exact ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r (h t).1).deriv
    have hd₂ : deriv (fun r ↦ (U r t).1) 0 = (W 0 t).1 :=
      ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0
        (hder.self_of_nhds t).2).deriv
    refine ⟨hc, (cov.velocity_acceleration_eq_iff (hchart t ht).1 hc hy (V t) (A t)).mpr ?_⟩
    rw [heq.deriv_eq, heq.deriv.deriv_eq, hd₁.eq_of_nhds, hd₁.deriv_eq, hd₂,
      (hzero t).2.1, (hzero t).2.2, Function.comp_apply, hy]
    exact ⟨rfl, rfl⟩
  · filter_upwards [hnear, hder, hLs, hRs] with r h hd' hl' hr'
    refine ⟨(congrArg φ.symm (hend r).1).trans (φ.left_inv hl'),
      (congrArg φ.symm (hend r).2).trans (φ.left_inv hr'), ?_,
      fun t ht ↦ ⟨h t ht ht, hd' t⟩⟩
    exact (contMDiffOn_extChartAt_symm (I := I) (n := 1) p).comp
      (contMDiffOn_iff_contDiffOn.mpr (hX.1 r).1) (fun t ht ↦
        interior_subset (s := φ.target) (a := (X r t).1) (h t ht ht))

/-- A piecewise `C¹` variation with prescribed transverse velocity and covariant
acceleration, following the given endpoint curves for all sufficiently small parameters. -/
lemma exists_piecewise_variation_with_endpoints
    (hab : a < b) (hint : ∀ t ∈ Icc a b, I.IsInteriorPoint (γ t))
    (hV : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) a b)
    (hA : IsPiecewiseContMDiffOn I.tangent 1 (fun t ↦ (⟨γ t, A t⟩ : TangentBundle I M)) a b)
    (hL : ContMDiffAt 𝓘(ℝ) I 2 L 0) (hR : ContMDiffAt 𝓘(ℝ) I 2 R 0)
    (hlv : velocity I L 0 = ⟨γ a, V a⟩) (hrv : velocity I R 0 = ⟨γ b, V b⟩)
    (hla : (⟨L 0, cov.accelerationWithin L univ 0⟩ : TangentBundle I M) = ⟨γ a, A a⟩)
    (hra : (⟨R 0, cov.accelerationWithin R univ 0⟩ : TangentBundle I M) = ⟨γ b, A b⟩) :
    ∃ Y : ℝ → ℝ → M,
      (∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) I 2 (fun r ↦ Y r t) 0 ∧
        velocity I (fun r ↦ Y r t) 0 = ⟨γ t, V t⟩ ∧
        (⟨Y 0 t, cov.accelerationWithin (fun r ↦ Y r t) univ 0⟩ : TangentBundle I M) =
          ⟨γ t, A t⟩) ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), Y r a = L r ∧ Y r b = R r ∧ IsPiecewiseContMDiffOn I 1 (Y r) a b := by
  refine cov.exists_variation_of_forall_chart hab hint hV hA (l := 𝓝 0)
    (P := fun x y f ↦ IsPiecewiseContMDiffOn I 1 f x y)
    (fun _ _ _ _ _ _ _ _ _ _ hf hg he he' ↦ (hf.congr he).union (hg.congr he')) ?_
    L R ⟨hL, hlv, hla⟩ ⟨hR, hrv, hra⟩
  intro x y _ xy _ p hp hv ha f g hf hg
  obtain ⟨X, _, _, hX, hnear, -⟩ := cov.exists_variation_in_chart
    (uniqueDiffOn_Icc xy) isCompact_Icc (left_mem_Icc.mpr xy.le) (right_mem_Icc.mpr xy.le)
    xy.ne hp hv ha hf.1 hg.1 hf.2.1 hg.2.1 hf.2.2 hg.2.2
  exact ⟨_, hX, hnear.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1.isPiecewiseContMDiffOn⟩⟩

end CovariantDerivative
