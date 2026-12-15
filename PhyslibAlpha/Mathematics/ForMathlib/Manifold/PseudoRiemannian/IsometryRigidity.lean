/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.ODE.ExistUnique
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LocalIsometry
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Coordinates
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.FiberBundle.T2

/-!
# Rigidity of local isometries

The first derivative of a local isometry determines its second derivative by naturality of the
Levi-Civita connection.

## i. Overview

In fixed charts, write `F` for the map and `A` for its derivative. Along a
line segment of direction `u` they solve
`F' = A u`, `A' w = A (Γ(u, w)) - Γ'(A u, A w)`.
The model range is convex, so this argument works up to the boundary, even where an exponential
map has no open domain about zero. The first-order agreement set is open by uniqueness on these
segments and closed by continuity of the tangent maps. The source coefficients are a
common continuous parameter along each segment. Only the target coefficients need to
be locally Lipschitz in the image point.

* `CovariantDerivative.affineMapJetDeriv` is the differential of the first jet prescribed
  by the two connections in fixed frames.

## ii. Key results

* `PseudoRiemannian.IsLocalIsometryAt.fderivWithin_fderivWithin_apply` gives the
  Christoffel transformation law at corners.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.contDiffWithinAt_connectionCoeff`
  derives regularity at the centre of a chart directly from the metric in that chart.
* `PseudoRiemannian.IsLocalIsometryAt.eventuallyEq_of_mfderiv_eq` gives local agreement.
* `PseudoRiemannian.IsLocalIsometry.eq_of_mfderiv_eq_of_isPseudoLeviCivitaConnection` uses
  a given `C¹` Levi-Civita connection on the target.
* `PseudoRiemannian.IsLocalIsometry.eq_of_mfderiv_eq` gives rigidity on a connected source
  (O'Neill, Proposition 3.62), for `C²` local isometries in every signature, including corners.
  Only the target needs to be Hausdorff. See `Counterexample.Isometry.branchingLine`,
  `Counterexample.Isometry.abs_puncturedLine`, `Counterexample.Isometry.translation` and
  `Counterexample.Isometry.reflection` for the separate hypotheses.

## iii. Table of contents

- A. Rigidity of local isometries

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Proposition 3.62, p. 91.
-/

/-!
## A. Rigidity of local isometries
-/

public section

open Bundle Filter Function Set VectorField CovariantDerivative
open scoped Manifold ContDiff Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniqueness for a first order system on a locally star-shaped germ. Only a
relative Lipschitz estimate near the initial data enters the segment ODE.
The common parameter need only be continuous at the initial point. -/
lemma eventuallyEq_of_hasFDerivWithinAt_of_lipschitz
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {s : Set E} {t : Set F} {x : E} {b : E → P} {f g : E → F} {V : P × F → E →L[ℝ] F}
    (hs : ∀ᶠ y in 𝓝[s] x, segment ℝ x y ⊆ s)
    (hx : x ∈ s) (hb : ContinuousWithinAt b s x)
    (hV : ∃ K : ℝ≥0, ∃ W ∈ 𝓝[univ ×ˢ t] (b x, f x), LipschitzOnWith K V W)
    (hf : ∀ᶠ z in 𝓝[s] x, f z ∈ t ∧ HasFDerivWithinAt f (V (b z, f z)) s z)
    (hg : ∀ᶠ z in 𝓝[s] x, g z ∈ t ∧ HasFDerivWithinAt g (V (b z, g z)) s z)
    (he : f x = g x) : f =ᶠ[𝓝[s] x] g := by
  obtain ⟨K, W, hW, hL⟩ := hV
  have hmem {a : E → F}
      (ha : ∀ᶠ z in 𝓝[s] x, a z ∈ t ∧ HasFDerivWithinAt a (V (b z, a z)) s z)
      (hax : a x = f x) :
      ∀ᶠ z in 𝓝[s] x, (b z, a z) ∈ W ∧ HasFDerivWithinAt a (V (b z, a z)) s z := by
    have hc := (ha.self_of_nhdsWithin hx).2.continuousWithinAt
    have h : Tendsto (fun z ↦ (b z, a z)) (𝓝[s] x) (𝓝[univ ×ˢ t] (b x, a x)) :=
      tendsto_nhdsWithin_iff.2 ⟨hb.prodMk_nhds hc, ha.mono fun _ hz ↦ ⟨mem_univ _, hz.1⟩⟩
    rw [hax] at h
    exact (h.eventually (eventually_mem_set.mpr hW)).and (ha.mono fun _ hz ↦ hz.2)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hmem hf rfl).and (hmem hg he.symm))
  filter_upwards [hs, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds x hr)] with y hseg _ hy
  let c : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hc : MapsTo c (Icc (0 : ℝ) 1) (Metric.ball x r ∩ s) :=
    fun _ ht ↦ ⟨(convex_ball _ _).mapsTo_lineMap (Metric.mem_ball_self hr) hy ht,
      hseg (lineMap_mem_segment ℝ x y ht)⟩
  have hsol {a : E → F} (ha : ∀ t ∈ Icc (0 : ℝ) 1, (b (c t), a (c t)) ∈ W ∧
      HasFDerivWithinAt a (V (b (c t), a (c t))) s (c t)) :
      ContinuousOn (a ∘ c) (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (a ∘ c) (V (b (c t), a (c t)) (y - x)) (Ici t) t := by
    have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (a ∘ c) (V (b (c t), a (c t)) (y - x)) (Icc 0 1) t :=
      (ha t ht).2.comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap
        (hc.mono_right inter_subset_right)
    exact ⟨fun t ht ↦ (hd t ht).continuousWithinAt, fun t ht ↦
      (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))⟩
  have h₁ := hsol (a := f) fun t ht ↦ (hball (hc ht)).1
  have h₂ := hsol (a := g) fun t ht ↦ (hball (hc ht)).2
  have hK (p : P) : LipschitzOnWith K (fun q ↦ V (p, q)) {q | (p, q) ∈ W} := by
    refine LipschitzOnWith.of_dist_le_mul fun q hq q' hq' ↦ ?_
    simpa only [dist_prod_same_left] using hL.dist_le_mul (p, q) hq (p, q') hq'
  have hu := ODE_solution_unique_of_mem_Icc_right
    (v := fun t q ↦ V (b (c t), q) (y - x)) (s := fun t ↦ {q | (b (c t), q) ∈ W})
    (fun _ _ ↦ (ContinuousLinearMap.lipschitzWith_apply (y - x)).comp_lipschitzOnWith (hK _))
    h₁.1 h₁.2 (fun _ ht ↦ (hball (hc (Ico_subset_Icc_self ht))).1.1)
    h₂.1 h₂.2 (fun _ ht ↦ (hball (hc (Ico_subset_Icc_self ht))).2.1)
    (by simpa [c] using he) (right_mem_Icc.mpr zero_le_one)
  simpa [c] using hu

/-- Uniqueness for `Df(z) = V(b(z), f(z))` on a convex domain. Only the values of the
common parameter `b` enter the segment ODE, so continuity at the initial point suffices. -/
lemma Convex.eventuallyEq_of_hasFDerivWithinAt
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {s : Set E} {t : Set F} {x : E} {b : E → P} {f g : E → F} {V : P × F → E →L[ℝ] F}
    (hs : Convex ℝ s) (ht : Convex ℝ t) (hx : x ∈ s) (hb : ContinuousWithinAt b s x)
    (hV : ContDiffWithinAt ℝ 1 V (univ ×ˢ t) (b x, f x))
    (hf : ∀ᶠ z in 𝓝[s] x, f z ∈ t ∧ HasFDerivWithinAt f (V (b z, f z)) s z)
    (hg : ∀ᶠ z in 𝓝[s] x, g z ∈ t ∧ HasFDerivWithinAt g (V (b z, g z)) s z)
    (he : f x = g x) : f =ᶠ[𝓝[s] x] g := by
  exact eventuallyEq_of_hasFDerivWithinAt_of_lipschitz
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hy ↦ hs.segment_subset hx hy) hx hb
    (hV.exists_lipschitzOnWith (convex_univ.prod ht)) hf hg he

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [FiniteDimensional ℝ E]

/-- The transformation law for the first jet. Its inputs are the source connection
coefficients at the current point, the image point and the coordinate differential. -/
@[expose] noncomputable def CovariantDerivative.affineMapJetDeriv
    (Λ : F → F →L[ℝ] F →L[ℝ] F) (q : (E →L[ℝ] E →L[ℝ] E) × F × (E →L[ℝ] F)) :
    E →L[ℝ] F × (E →L[ℝ] F) :=
  q.2.2.prod ((ContinuousLinearMap.compL ℝ E E F q.2.2 ∘L q.1) -
    (Λ q.2.1).bilinearComp q.2.2 q.2.2)

omit [FiniteDimensional ℝ E] in
/-- The first component of the jet equation is the supplied differential. -/
@[simp] lemma CovariantDerivative.affineMapJetDeriv_fst
    (Λ : F → F →L[ℝ] F →L[ℝ] F) (q : (E →L[ℝ] E →L[ℝ] E) × F × (E →L[ℝ] F)) (u : E) :
    (affineMapJetDeriv Λ q u).1 = q.2.2 u := rfl

omit [FiniteDimensional ℝ E] in
/-- The second component is the difference of transported connection coefficients. -/
@[simp] lemma CovariantDerivative.affineMapJetDeriv_snd_apply
    (Λ : F → F →L[ℝ] F →L[ℝ] F) (q : (E →L[ℝ] E →L[ℝ] E) × F × (E →L[ℝ] F)) (u v : E) :
    (affineMapJetDeriv Λ q u).2 v =
      q.2.2 (q.1 u v) - Λ q.2.1 (q.2.2 u) (q.2.2 v) := rfl

/-- The dependence on the source coefficients and the differential is polynomial.
Only the target connection needs to be differentiated. -/
lemma ContDiffWithinAt.affineMapJetDeriv {Λ : F → F →L[ℝ] F →L[ℝ] F}
    {n : ℕ∞ω} {t : Set F} {y : F} (hΛ : ContDiffWithinAt ℝ n Λ t y)
    (Γ : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] F) :
    ContDiffWithinAt ℝ n (CovariantDerivative.affineMapJetDeriv Λ) (univ ×ˢ t ×ˢ univ)
      (Γ, y, A) := by
  rw [contDiffWithinAt_clm_apply]
  intro u
  have hA : ContDiffWithinAt ℝ n
      (fun q : (E →L[ℝ] E →L[ℝ] E) × F × (E →L[ℝ] F) ↦ q.2.2)
      (univ ×ˢ t ×ˢ univ) (Γ, y, A) := contDiffWithinAt_id.snd.snd
  have h₁ : ContDiffWithinAt ℝ n
      (fun q : (E →L[ℝ] E →L[ℝ] E) × F × (E →L[ℝ] F) ↦ q.1)
      (univ ×ˢ t ×ˢ univ) (Γ, y, A) := contDiffWithinAt_id.fst
  have h₂ : ContDiffWithinAt ℝ n
      (fun q : (E →L[ℝ] E →L[ℝ] E) × F × (E →L[ℝ] F) ↦ Λ q.2.1)
      (univ ×ˢ t ×ˢ univ) (Γ, y, A) :=
    hΛ.comp (Γ, y, A) contDiffWithinAt_id.snd.fst fun _ h ↦ h.2.1
  exact (hA.clm_apply contDiffWithinAt_const).prodMk
    ((hA.clm_comp (h₁.clm_apply contDiffWithinAt_const)).sub
      ((h₂.clm_apply (hA.clm_apply contDiffWithinAt_const)).clm_comp hA))

omit [FiniteDimensional ℝ E] in
/-- A smooth operation on a parameter and a locally Lipschitz coefficient
remains locally Lipschitz on the relative domain of the coefficient. -/
lemma ContDiffAt.exists_lipschitzOnWith_prod_coeff
    {P Q G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Λ : F → Q} {t : Set F} {y : F} {a : P} {b : G}
    {H : (P × F × G) × Q → E}
    (hH : ContDiffAt ℝ 1 H ((a, y, b), Λ y)) (hy : y ∈ t)
    (hΛ : ∃ K : ℝ≥0, ∃ s ∈ 𝓝[t] y, LipschitzOnWith K Λ s) :
    ∃ K : ℝ≥0, ∃ W ∈ 𝓝[univ ×ˢ t ×ˢ univ] (a, y, b),
      LipschitzOnWith K (fun q ↦ H (q, Λ q.2.1)) W := by
  let L := fun q : P × F × G ↦ (q, Λ q.2.1)
  let S : Set (P × F × G) := univ ×ˢ t ×ˢ univ
  obtain ⟨K, s, hs, hK⟩ := hΛ
  obtain ⟨C, w, hw, hC⟩ := hH.exists_lipschitzOnWith
  let r : Set (P × F × G) := {q | q.2.1 ∈ s}
  have ht : Tendsto (fun q : P × F × G ↦ q.2.1) (𝓝[S] (a, y, b)) (𝓝[t] y) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousWithinAt_id.snd.fst,
      Filter.Eventually.mono self_mem_nhdsWithin fun _ h ↦ h.2.1⟩
  have hr : r ∈ 𝓝[S] (a, y, b) := ht hs
  have hp : LipschitzWith (1 * 1) (fun q : P × F × G ↦ q.2.1) :=
    (LipschitzWith.prod_fst : LipschitzWith 1 (@Prod.fst F G)).comp LipschitzWith.prod_snd
  have hL : LipschitzOnWith (max 1 (K * (1 * 1))) L r :=
    LipschitzWith.id.lipschitzOnWith.prodMk (hK.comp hp.lipschitzOnWith fun _ h ↦ h)
  have ha : (a, y, b) ∈ S := ⟨mem_univ _, hy, mem_univ _⟩
  have hc : ContinuousWithinAt L S (a, y, b) :=
    (hL.continuousOn _ (mem_of_mem_nhdsWithin ha hr)).mono_of_mem_nhdsWithin hr
  exact ⟨_, r ∩ L ⁻¹' w, inter_mem hr (hc.preimage_mem_nhdsWithin hw),
    hC.comp (hL.mono inter_subset_left) fun _ h ↦ h.2⟩

/-- Freeze the target coefficient as an independent variable. The remaining
operation is polynomial, so composing with a relatively Lipschitz coefficient
preserves the local Lipschitz estimate even on a nonconvex target set. -/
lemma CovariantDerivative.exists_lipschitzOnWith_affineMapJetDeriv
    {Λ : F → F →L[ℝ] F →L[ℝ] F} {t : Set F} {y : F}
    (hy : y ∈ t) (hΛ : ∃ K : ℝ≥0, ∃ s ∈ 𝓝[t] y, LipschitzOnWith K Λ s)
    (Γ : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] F) :
    ∃ K : ℝ≥0, ∃ W ∈ 𝓝[univ ×ˢ t ×ˢ univ] (Γ, y, A),
      LipschitzOnWith K (affineMapJetDeriv Λ) W := by
  let : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] F × (E →L[ℝ] F)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] F × (E →L[ℝ] F)) := ContinuousLinearMap.toNormedSpace
  let H := fun q : ((E →L[ℝ] E →L[ℝ] E) × F × (E →L[ℝ] F)) × (F →L[ℝ] F →L[ℝ] F) ↦
    affineMapJetDeriv (fun _ ↦ q.2) q.1
  refine ContDiffAt.exists_lipschitzOnWith_prod_coeff (H := H) ?_ hy hΛ
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro u
  have hi := contDiffWithinAt_id (𝕜 := ℝ) (n := 1) (s := univ) (x := ((Γ, y, A), Λ y))
  have hA := hi.fst.snd.snd
  exact (hA.clm_apply contDiffWithinAt_const).prodMk
    ((hA.clm_comp (hi.fst.fst.clm_apply contDiffWithinAt_const)).sub
      ((hi.snd.clm_apply (hA.clm_apply contDiffWithinAt_const)).clm_comp hA))

namespace PseudoRiemannian.IsLocalIsometryAt

variable [FiniteDimensional ℝ F] [IsManifold I 2 M] [IsManifold J 2 N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J 1 F (TangentSpace J : N → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {covN : CovariantDerivative J F (TangentSpace J : N → Type _)}
  {f g : M → N} {p x : M}

/-- The transformation law for the connection coefficients in fixed charts, with both
derivatives taken within the model range. The field pulled back from a constant coordinate
field on the target satisfies `A Y = const`, where `A` is the coordinate differential. -/
lemma fderivWithin_fderivWithin_apply (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hf : IsLocalIsometryAt I J 2 f x)
    (hx : x ∈ (chartAt H p).source) (hfx : f x ∈ (chartAt G (f p)).source)
    (u w : E) :
    let A := fderivWithin ℝ (writtenInExtChartAt I J p f) (range I)
    let z := extChartAt I p x
    fderivWithin ℝ A (range I) z u w =
      A z (cov.connectionCoeff p z u w) -
        covN.connectionCoeff (f p) (extChartAt J (f p) (f x)) (A z u) (A z w) := by
  intro A z
  let e := trivializationAt E (TangentSpace I) p
  let e' := trivializationAt F (TangentSpace J) (f p)
  have he : x ∈ e.baseSet := by simpa [e] using hx
  have he' : f x ∈ e'.baseSet := by simpa [e'] using hfx
  have hF := ((contMDiffAt_iff_of_mem_source hx hfx).1 hf.contMDiffAt).2
  have hd : DifferentiableWithinAt ℝ A (range I) z :=
    (hF.fderivWithin_right (m := 1) I.uniqueDiffOn (by norm_num)
      (mem_range_self _)).differentiableWithinAt one_ne_zero
  let B := A ∘ extChartAt I p
  have hB : HasMFDerivAt I 𝓘(ℝ, E →L[ℝ] F) B x
      (fderivWithin ℝ A (range I) z ∘L mfderiv I 𝓘(ℝ, E) (extChartAt I p) x) :=
    hasMFDerivWithinAt_univ.1 (hd.hasFDerivWithinAt.hasMFDerivWithinAt.comp x
      (u := range I) (g := A) (f := extChartAt I p)
      (mdifferentiableAt_extChartAt hx).hasMFDerivAt.hasMFDerivWithinAt fun _ _ ↦ ⟨_, rfl⟩)
  have hread {y : M} (hy : y ∈ (chartAt H p).source) (hfy : f y ∈ (chartAt G (f p)).source)
      (hdy : MDifferentiableAt I J f y) (a : TangentSpace I y) :
      B y (e.continuousLinearMapAt ℝ y a) =
        e'.continuousLinearMapAt ℝ (f y) (mfderiv I J f y a) := by
    have h : B y = inTangentCoordinates I J id f (mfderiv I J f) p y :=
      (inTangentCoordinates_mfderiv_eq_fderivWithin hy hfy hdy).symm
    rw [h]
    exact congrArg (fun b ↦ e'.continuousLinearMapAt ℝ (f y) (mfderiv I J f y b))
      (e.symmL_continuousLinearMapAt (by simpa [e] using hy) a)
  let Y' := fun b ↦ e'.symmL ℝ b (A z w)
  let Y := mpullback I J f Y'
  have hY' : MDiffAt (T% Y') (f x) :=
    ((e'.contMDiffOn_symmL_const (n := 1) (A z w)).contMDiffAt
      (e'.open_baseSet.mem_nhds he')).mdifferentiableAt one_ne_zero
  have hY : MDiffAt (T% Y) x :=
    hY'.mpullback_vectorField hf.contMDiffAt hf.isInvertible_mfderiv le_rfl
  have hrel : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Y y) = Y' (f y) :=
    hf.eventually_isInvertible_mfderiv.mono fun y hy ↦ by
      simp only [Y, mpullback_apply, hy.self_apply_inverse]
  have hxY : Y x = e.symmL ℝ x w := by
    apply hf.isIsometricAt.injective
    rw [hrel.self_of_nhds]
    have h := hread hx hfx (hf.mdifferentiableAt two_ne_zero) (e.symmL ℝ x w)
    rw [e.continuousLinearMapAt_symmL he] at h
    exact (congrArg (e'.symmL ℝ (f x)) h).trans (e'.symmL_continuousLinearMapAt he' _)
  let R := fun y ↦ e.continuousLinearMapAt ℝ y (Y y)
  have hR : MDiffAt R x := e.mdifferentiableAt_continuousLinearMapAt_section he hY
  have hconst : (fun y ↦ B y (R y)) =ᶠ[𝓝 x] fun _ ↦ A z w := by
    filter_upwards [(chartAt H p).open_source.mem_nhds hx,
      hf.continuousAt.preimage_mem_nhds ((chartAt G (f p)).open_source.mem_nhds hfx),
      hf.eventually_isLocalIsometryAt (by norm_num), hrel] with y hy hfy hi hyy
    unfold R
    rw [hread hy hfy (hi.mdifferentiableAt two_ne_zero), hyy]
    unfold Y'
    exact e'.continuousLinearMapAt_symmL (by simpa [e'] using hfy) _
  let v := e.symmL ℝ x u
  have hv : e.continuousLinearMapAt ℝ x v = u := e.continuousLinearMapAt_symmL he _
  have hw : R x = w := by simp only [R, hxY, e.continuousLinearMapAt_symmL he]
  have hprod := mvfderiv_clm_apply hB.mdifferentiableAt hR v
  have hdu : mvfderiv I B x v = fderivWithin ℝ A (range I) z u := by
    have huv : (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x v : E) = u :=
      (mfderiv_extChartAt_apply_eq_trivializationAt hx v).trans hv
    exact (DFunLike.congr_fun hB.mfderiv v).trans
      (congrArg (fderivWithin ℝ A (range I) z) huv)
  rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply, hw, hdu] at hprod
  have hcovY : e.continuousLinearMapAt ℝ x (cov Y x v) =
      mvfderiv I R x v + cov.connectionCoeff p z u w := by
    rw [eq_flatCovariantDerivative_add_localConnectionForm e cov.isCovariantDerivativeOn he hY,
      add_apply, map_add, Trivialization.flatCovariantDerivative, ContinuousLinearMap.comp_apply,
      e.continuousLinearMapAt_symmL he, hxY, cov.connectionCoeff_apply hx he]
  have h := hread hx hfx (hf.mdifferentiableAt two_ne_zero) (cov Y x v)
  rw [hcovY, map_add, hf.mfderiv_cov_apply hcov hcovN le_rfl hY' hrel] at h
  unfold Y' at h
  rw [covN.continuousLinearMapAt_apply_symmL hfx he', ← hread hx hfx
      (hf.mdifferentiableAt two_ne_zero) v, hv] at h
  refine eq_sub_iff_add_eq.2 ?_
  exact (congrArg (fderivWithin ℝ A (range I) z u w + ·) h.symm).trans
    (by rw [← add_assoc, ← hprod, zero_add]; rfl)

/-- In extended charts the first jet of a local isometry solves the system for an affine map
on a neighbourhood within the model range. -/
lemma eventually_hasFDerivWithinAt (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hf : IsLocalIsometryAt I J 2 f p) :
    let a := fun z ↦ (writtenInExtChartAt I J p f z,
      fderivWithin ℝ (writtenInExtChartAt I J p f) (range I) z)
    ∀ᶠ z in 𝓝[range I] (extChartAt I p p),
      a z ∈ range J ×ˢ univ ∧ HasFDerivWithinAt a
        (affineMapJetDeriv (covN.connectionCoeff (f p)) (cov.connectionCoeff p z, a z))
        (range I) z := by
  intro a
  rw [← map_extChartAt_nhds, eventually_map]
  filter_upwards [chart_source_mem_nhds H p, hf.continuousAt.preimage_mem_nhds
    (chart_source_mem_nhds G (f p)), hf.eventually_isLocalIsometryAt (by norm_num)]
    with x hx hfx hi
  refine ⟨⟨mem_range_self _, mem_univ _⟩, ?_⟩
  have hF := ((contMDiffAt_iff_of_mem_source hx hfx).1 hi.contMDiffAt).2
  have hd := (hF.fderivWithin_right (m := 1) I.uniqueDiffOn (by norm_num)
    (mem_range_self _)).differentiableWithinAt one_ne_zero
  have h := (hF.differentiableWithinAt two_ne_zero).hasFDerivWithinAt.prodMk hd.hasFDerivWithinAt
  refine h.congr_fderiv ?_
  have hval : writtenInExtChartAt I J p f (extChartAt I p x) = extChartAt J (f p) (f x) :=
    writtenInExtChartAt_apply_extChartAt (by rwa [extChartAt_source])
  refine ContinuousLinearMap.ext fun u ↦ Prod.ext rfl ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [a, affineMapJetDeriv, ContinuousLinearMap.prod_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.bilinearComp_apply, hval]
  exact hi.fderivWithin_fderivWithin_apply hcov hcovN hx hfx u w

end PseudoRiemannian.IsLocalIsometryAt

/-- The coefficients of a connection are as regular within the model range at the centre of
a frame as the connection is on an open neighbourhood inside the frame domain. -/
lemma CovariantDerivative.contDiffWithinAt_connectionCoeff_of_subset {n : ℕ∞ω} [IsManifold I 1 M]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle 1 F V I] [ContMDiffVectorBundle (n + 1) F V I]
    (cov : CovariantDerivative I F V) (p : M)
    {s : Set M} (hs : IsOpen s) (hp : p ∈ s) (he : s ⊆ (trivializationAt F V p).baseSet)
    (hreg : ContMDiffCovariantDerivativeOn F n cov s) :
    ContDiffWithinAt ℝ n (cov.connectionCoeff p) (range I) (extChartAt I p p) := by
  have hc := (contMDiffOn_localConnectionForm_of_subset I (trivializationAt F V p)
    (n := n) cov.isCovariantDerivativeOn hs he).contMDiffAt (hs.mem_nhds hp)
  have hd := contMDiffWithinAt_iff_contDiffWithinAt.1
    (contMDiffAt_iff_source.1 ((contMDiffAt_hom_bundle _).1 hc).2)
  rw [contDiffWithinAt_clm_apply]
  intro u
  rw [contDiffWithinAt_clm_apply]
  intro w
  exact (hd.clm_apply (contDiffWithinAt_const (c := w))).clm_apply
    (contDiffWithinAt_const (c := u))

/-- The coefficients of a connection are as regular within the model range at the centre of
a frame as the connection is on its base set. No extension of sections is needed. -/
lemma CovariantDerivative.contDiffWithinAt_connectionCoeff {n : ℕ∞ω} [IsManifold I 1 M]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle 1 F V I] [ContMDiffVectorBundle (n + 1) F V I]
    (cov : CovariantDerivative I F V) (p : M)
    (hreg : ContMDiffCovariantDerivativeOn F n cov (trivializationAt F V p).baseSet) :
    ContDiffWithinAt ℝ n (cov.connectionCoeff p) (range I) (extChartAt I p p) := by
  exact cov.contDiffWithinAt_connectionCoeff_of_subset p
    (trivializationAt F V p).open_baseSet (FiberBundle.mem_baseSet_trivializationAt F V p)
    subset_rfl hreg

omit [FiniteDimensional ℝ E] in
/-- For two `C¹` maps, the set where their values and derivatives agree is closed since the
tangent projection is open. If first-order agreement gives local agreement, a single point
of first-order agreement suffices on a connected source. -/
lemma ContMDiff.eq_of_mfderiv_eq_of_eventuallyEq [IsManifold I 1 M] [IsManifold J 1 N]
    [PreconnectedSpace M] [T2Space N] {f g : M → N} {p : M}
    (hf : ContMDiff I J 1 f) (hg : ContMDiff I J 1 g)
    (hloc : ∀ x, f x = g x → mfderiv I J f x = mfderiv I J g x → f =ᶠ[𝓝 x] g)
    (he : f p = g p) (hd : mfderiv I J f p = mfderiv I J g p) : f = g := by
  let s := {x | f x = g x ∧ mfderiv I J f x = mfderiv I J g x}
  have hs : IsClosed s := by
    have : T2Space (TangentBundle J N) := FiberBundle.t2Space_totalSpace
    have ho := isOpen_ne_fun (hf.continuous_tangentMap le_rfl)
      (hg.continuous_tangentMap le_rfl)
    have hc : sᶜ = (π E (TangentSpace I)) ''
        {v : TangentBundle I M | tangentMap I J f v ≠ tangentMap I J g v} := by
      ext x
      constructor
      · intro hx
        by_contra hn
        have hall (u : TangentSpace I x) : tangentMap I J f ⟨x, u⟩ = tangentMap I J g ⟨x, u⟩ :=
          by_contra fun h ↦ hn ⟨⟨x, u⟩, h, rfl⟩
        exact hx ⟨congrArg TotalSpace.proj (hall 0), ContinuousLinearMap.ext fun u ↦
          congrArg (fun v : TangentBundle J N ↦ (v.2 : F)) (hall u)⟩
      · rintro ⟨⟨x, u⟩, h, rfl⟩ ⟨hx, hu⟩
        apply h
        exact TotalSpace.ext hx (heq_of_eq (DFunLike.congr_fun hu u))
    rw [← isOpen_compl_iff, hc]
    exact FiberBundle.isOpenMap_proj E (TangentSpace I) _ ho
  have hso : IsOpen s := by
    refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
    have h := hloc x hx.1 hx.2
    exact h.eventually_nhds.mono fun y (hy : f =ᶠ[𝓝 y] g) ↦ ⟨hy.eq_of_nhds, hy.mfderiv_eq⟩
  have hu := IsClopen.eq_univ (s := s) ⟨hs, hso⟩ ⟨p, he, hd⟩
  exact funext fun x ↦ (Set.eq_univ_iff_forall.1 hu x).1

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian ContinuousLinearMap

variable [IsManifold I 2 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- Koszul's formula in a chart, including its boundary. All derivatives of the metric
are taken within the model range. -/
lemma apply_connectionCoeff_eq_fderivWithin (hcov : cov.IsPseudoLeviCivitaConnection)
    {p : M} {z : E} (hz : z ∈ (extChartAt I p).target) (u v w : E) :
    let G := metricInChart I p
    let D := fderivWithin ℝ G (range I) z
    G z (cov.connectionCoeff p z u v) w = (D u v w + D v u w - D w u v) / 2 := by
  intro G D
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  let x := (extChartAt I p).symm z
  have hx : x ∈ (chartAt H p).source := by simpa [x] using (extChartAt I p).map_target hz
  have hzx : extChartAt I p x = z := (extChartAt I p).right_inv hz
  let e := trivializationAt E (TangentSpace I) p
  let Γ := cov.connectionCoeff p
  have he : x ∈ e.baseSet := by simpa [e] using hx
  have hG : DifferentiableWithinAt ℝ G (range I) z :=
    ((contDiffOn_metricInChart (n := 1) p).differentiableOn one_ne_zero z hz).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin_of_mem hz)
  have hc (a : E) : MDiffAt (T% (fun y ↦ e.symmL ℝ y a)) x :=
    ((e.contMDiffOn_symmL_const (n := 1) a).contMDiffAt
      (e.open_baseSet.mem_nhds he)).mdifferentiableAt one_ne_zero
  have hΓ (a b : E) : cov (fun y ↦ e.symmL ℝ y b) x (e.symmL ℝ x a) = e.symmL ℝ x (Γ z a b) := by
    rw [← hzx, connectionCoeff_apply_eq_cov cov hx he, e.symmL_continuousLinearMapAt he]
  have hcomm (a b : E) : Γ z a b = Γ z b a := by
    rw [← hzx, connectionCoeff_apply cov hx he, connectionCoeff_apply cov hx he,
      localConnectionForm_comm cov hcov.torsion hx]
  have hpair (a b : E) : pseudoInner ℝ (e.symmL ℝ x a) (e.symmL ℝ x b) = G z a b :=
    (metricInChart_apply_of_mem_target hz a b).symm
  have hmet (a b c : E) : D a b c = G z (Γ z a b) c + G z b (Γ z a c) := by
    have h := hcov.isPseudoMetricCompatible.mvfderiv_inner_eq (fun y ↦ e.symmL ℝ y a) (hc b) (hc c)
    have hev : (fun y ↦ pseudoInner ℝ (e.symmL ℝ y b) (e.symmL ℝ y c)) =ᶠ[𝓝 x]
        (fun q ↦ G q b c) ∘ extChartAt I p := by
      filter_upwards [(chartAt H p).open_source.mem_nhds hx] with y hy
      exact (metricInChart_apply hy b c).symm
    have hd : HasFDerivWithinAt (fun q ↦ G q b c) ((D.flip b).flip c) (range I)
        (extChartAt I p x) := by
      rw [hzx]
      simpa only [comp_zero, zero_add] using!
        (hG.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const b z (range I))).clm_apply
          (hasFDerivWithinAt_const c z (range I))
    have hm := hasMFDerivWithinAt_univ.1 (hd.hasMFDerivWithinAt.comp x
      (u := range I) (g := fun q ↦ G q b c) (f := extChartAt I p)
      (mdifferentiableAt_extChartAt hx).hasMFDerivAt.hasMFDerivWithinAt fun _ _ ↦ ⟨_, rfl⟩)
    have hv : (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x (e.symmL ℝ x a) : E) = a :=
      (mfderiv_extChartAt_apply_eq_trivializationAt hx _).trans (e.continuousLinearMapAt_symmL he a)
    dsimp only at h
    rw [hev.mvfderiv_eq, hΓ, hΓ, hpair, hpair] at h
    exact ((DFunLike.congr_fun hm.mfderiv (e.symmL ℝ x a)).trans
      (congrArg ((D.flip b).flip c) hv)).symm.trans h
  rw [hmet u v w, hmet v u w, hmet w u v, hcomm v u, hcomm w u, hcomm w v,
    metricInChart_comm hz v (Γ z u w)]
  ring

/-- At the centre of its own chart the connection coefficients of a `C^(n+1)` metric
are `C^n` within the model range. Only a `C²` atlas is used, since the argument takes
the derivative of the metric in this same frame. -/
lemma contDiffWithinAt_connectionCoeff {n : ℕ∞ω}
    [IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)]
    (hcov : cov.IsPseudoLeviCivitaConnection) (p : M) :
    ContDiffWithinAt ℝ n (cov.connectionCoeff p) (range I) (extChartAt I p p) := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := toNormedSpace
  let G := metricInChart I p
  let z := extChartAt I p p
  let D := fderivWithin ℝ G (range I)
  have hz : z ∈ (extChartAt I p).target := (extChartAt I p).map_source (mem_extChartAt_source p)
  have hG : ContDiffWithinAt ℝ (n + 1) G (range I) z :=
    contMDiffWithinAt_iff_contDiffWithinAt.1 (contMDiffAt_iff_source.1
      ((contMDiffAt_hom_bundle _).1 (contMDiff_pseudoInnerSL I (n + 1) E
        (TangentSpace I : M → Type _) p)).2)
  have hD : ContDiffWithinAt ℝ n D (range I) z :=
    hG.fderivWithin_right I.uniqueDiffOn le_rfl (mem_range_self _)
  have hi : ContDiffWithinAt ℝ n (fun y ↦ (G y).inverse) (range I) z :=
    (isInvertible_metricInChart hz).contDiffAt_map_inverse.comp_contDiffWithinAt z
      (hG.of_le le_self_add)
  rw [contDiffWithinAt_clm_apply]
  intro u
  rw [contDiffWithinAt_clm_apply]
  intro v
  let K := fun y ↦ (2⁻¹ : ℝ) • (D y u v + D y v u - ((D y).flip u).flip v)
  have hk : ContDiffWithinAt ℝ n K (range I) z := by
    rw [contDiffWithinAt_clm_apply]
    intro w
    have hd (a b c : E) : ContDiffWithinAt ℝ n (fun y ↦ D y a b c) (range I) z :=
      ((hD.clm_apply contDiffWithinAt_const).clm_apply contDiffWithinAt_const).clm_apply
        contDiffWithinAt_const
    exact (((hd u v w).add (hd v u w)).sub (hd w u v)).const_smul (2⁻¹ : ℝ)
  have he : (fun y ↦ cov.connectionCoeff p y u v) =ᶠ[𝓝[range I] z]
      fun y ↦ (G y).inverse (K y) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) p] with y hy
    have hinv : (G y).IsInvertible := isInvertible_metricInChart hy
    apply hinv.injective
    rw [hinv.self_apply_inverse]
    ext w
    rw [hcov.apply_connectionCoeff_eq_fderivWithin hy]
    simp only [K, D, G, smul_apply, sub_apply, add_apply, flip_apply, smul_eq_mul]
    ring
  exact (hi.clm_apply hk).congr_of_eventuallyEq he (he.self_of_nhdsWithin (mem_range_self _))

end CovariantDerivative.IsPseudoLeviCivitaConnection

namespace PseudoRiemannian

variable [FiniteDimensional ℝ F] [IsManifold I 2 M] [IsManifold J 2 N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  {f g : M → N} {p : M}

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

section Connections

variable [IsContMDiffPseudoRiemannianBundle J 1 F (TangentSpace J : N → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {covN : CovariantDerivative J F (TangentSpace J : N → Type _)}

/-- **Local rigidity** for two germs of `C²` local isometries with the same first derivative
and value. The argument uses the Levi-Civita connections only in the first-order system for
the two chart representatives and their differentials. -/
lemma IsLocalIsometryAt.eventuallyEq_of_mfderiv_eq_of_lipschitz
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hregN : ∃ K : ℝ≥0, ∃ s ∈ 𝓝[range J] (extChartAt J (f p) (f p)),
      LipschitzOnWith K (covN.connectionCoeff (f p)) s)
    (hf : IsLocalIsometryAt I J 2 f p)
    (hg : IsLocalIsometryAt I J 2 g p) (he : f p = g p)
    (hd : mfderiv I J f p = mfderiv I J g p) : f =ᶠ[𝓝 p] g := by
  have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) :=
    by norm_num; infer_instance
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  have hc := (hcov.contDiffWithinAt_connectionCoeff (n := 0) p).continuousWithinAt
  have h₁ := hf.eventually_hasFDerivWithinAt hcov hcovN
  have h₂ := hg.eventually_hasFDerivWithinAt hcov hcovN
  dsimp only at h₁ h₂
  rw [← he] at h₂
  have hV := exists_lipschitzOnWith_affineMapJetDeriv (y := extChartAt J (f p) (f p))
    (t := range J) (mem_range_self _) hregN
    (cov.connectionCoeff p (extChartAt I p p))
    (fderivWithin ℝ (writtenInExtChartAt I J p f) (range I) (extChartAt I p p))
  have hval := writtenInExtChartAt_apply_extChartAt (I := I) (I' := J) (f := f)
    (mem_extChartAt_source p)
  rw [← hval] at hV
  have hfg : writtenInExtChartAt I J p f (extChartAt I p p) =
      writtenInExtChartAt I J p g (extChartAt I p p) := by
    rw [hval, writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source p), he]
  have h := eventuallyEq_of_hasFDerivWithinAt_of_lipschitz (s := range I)
    (x := extChartAt I p p)
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hy ↦
      I.convex_range.segment_subset (mem_range_self _) hy)
    (mem_range_self _) hc hV h₁ h₂
    (Prod.ext hfg
      (((hf.mdifferentiableAt two_ne_zero).mfderiv_abuse.symm.trans hd).trans
        (hg.mdifferentiableAt two_ne_zero).mfderiv_abuse))
  rw [← map_extChartAt_nhds] at h
  filter_upwards [eventually_map.1 h, extChartAt_source_mem_nhds (I := I) p,
    hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (f p)),
    hg.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (g p))]
    with x hx hxp hfx hgx
  have hy : writtenInExtChartAt I J p f (extChartAt I p x) =
      writtenInExtChartAt I J p g (extChartAt I p x) := congrArg Prod.fst hx
  rw [← extChartAt_symm_writtenInExtChartAt_extChartAt hxp hfx,
    ← extChartAt_symm_writtenInExtChartAt_extChartAt hxp hgx, hy, he]

/-- Differentiable target coefficients give the relative Lipschitz estimate
by convexity of the model range. -/
lemma IsLocalIsometryAt.eventuallyEq_of_mfderiv_eq (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hregN : ContDiffWithinAt ℝ 1 (covN.connectionCoeff (f p)) (range J)
      (extChartAt J (f p) (f p)))
    (hf : IsLocalIsometryAt I J 2 f p)
    (hg : IsLocalIsometryAt I J 2 g p) (he : f p = g p)
    (hd : mfderiv I J f p = mfderiv I J g p) : f =ᶠ[𝓝 p] g := by
  exact hf.eventuallyEq_of_mfderiv_eq_of_lipschitz hcov hcovN
    (hregN.exists_lipschitzOnWith J.convex_range) hg he hd

/-- Rigidity at the locally Lipschitz threshold for the target coefficients.
The source coefficients are continuous by the metric formula. -/
lemma IsLocalIsometry.eq_of_mfderiv_eq_of_lipschitz [PreconnectedSpace M] [T2Space N]
    (hcov : cov.IsPseudoLeviCivitaConnection) (hcovN : covN.IsPseudoLeviCivitaConnection)
    (hreg : ∀ y : N, ∃ K : ℝ≥0, ∃ s ∈ 𝓝[range J] (extChartAt J y y),
      LipschitzOnWith K (covN.connectionCoeff y) s)
    (hf : IsLocalIsometry I J 2 f) (hg : IsLocalIsometry I J 2 g) (he : f p = g p)
    (hd : mfderiv I J f p = mfderiv I J g p) : f = g := by
  refine (hf.contMDiff.of_le (m := 1) (by norm_num)).eq_of_mfderiv_eq_of_eventuallyEq
    (hg.contMDiff.of_le (by norm_num)) ?_ he hd
  exact fun x hx hdx ↦ (hf x).eventuallyEq_of_mfderiv_eq_of_lipschitz
    hcov hcovN (hreg _) (hg x) hx hdx

/-- **O'Neill, Proposition 3.62**, with a given `C¹` target connection.
The projection of the set where the tangent maps differ is open, so first-order agreement
is closed. Local rigidity makes it open as well. -/
lemma IsLocalIsometry.eq_of_mfderiv_eq_of_isPseudoLeviCivitaConnection
    [T2Space N] [ContMDiffVectorBundle 2 F (TangentSpace J : N → Type _) J]
    [regN : covN.ContMDiffCovariantDerivative 1] [PreconnectedSpace M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hf : IsLocalIsometry I J 2 f)
    (hg : IsLocalIsometry I J 2 g) (he : f p = g p)
    (hd : mfderiv I J f p = mfderiv I J g p) : f = g := by
  refine (hf.contMDiff.of_le (m := 1) (by norm_num)).eq_of_mfderiv_eq_of_eventuallyEq
    (hg.contMDiff.of_le (by norm_num)) ?_ he hd
  intro x hx hdx
  have : IsManifold J (1 + 1) N := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) F (TangentSpace J : N → Type _) J :=
    by norm_num; infer_instance
  exact (hf x).eventuallyEq_of_mfderiv_eq hcov hcovN
    (covN.contDiffWithinAt_connectionCoeff (f x)
      (covN.isCovariantDerivativeOnUniv.contMDiff_mono regN.contMDiff (subset_univ _)
        (trivializationAt F (TangentSpace J) (f x)).open_baseSet (by norm_num)))
    (hg x) hx hdx

end Connections

/-- **Rigidity of local isometries** (O'Neill, Proposition 3.62). Two `C²` local isometries
that agree to first order at one point agree everywhere on a connected source.
The metric is `C¹` on the source and `C²` on the target. Both atlases can be `C²`
and both manifolds can have corners, including at the given point. -/
lemma IsLocalIsometry.eq_of_mfderiv_eq [PreconnectedSpace M] [T2Space N]
    [IsContMDiffPseudoRiemannianBundle J 2 F (TangentSpace J : N → Type _)]
    (hf : IsLocalIsometry I J 2 f) (hg : IsLocalIsometry I J 2 g) (he : f p = g p)
    (hd : mfderiv I J f p = mfderiv I J g p) : f = g := by
  have : IsContMDiffPseudoRiemannianBundle J (1 + 1) F (TangentSpace J : N → Type _) :=
    by norm_num; infer_instance
  refine (hf.contMDiff.of_le (m := 1) (by norm_num)).eq_of_mfderiv_eq_of_eventuallyEq
    (hg.contMDiff.of_le (by norm_num)) ?_ he hd
  intro x hx hdx
  exact (hf x).eventuallyEq_of_mfderiv_eq
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection J)
    ((isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection J).contDiffWithinAt_connectionCoeff
      (n := 1) (f x))
    (hg x) hx hdx

end PseudoRiemannian
