/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackTorsion
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Tensor
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LocalConnectionFormSmooth

/-!
# Curvature of pullback connections

The curvature of a pullback connection is the pullback of the curvature,
`R^{f^* ∇}_x (u, v) w = R^∇_{f x} (df u, df v) w`, for any `C¹` connection `∇` on a
finite-rank `C²` bundle `V → M'` and any `C¹` map `f : M → M'` that is `C²` at `x`.

## i. Overview

No torsion,
metric or immersion condition is involved. The regularity that makes the curvature of `f^* ∇` a
tensor is assumed as instances, which `ContMDiffVectorBundle.pullback_of_contMDiff` and
`CovariantDerivative.contMDiffCovariantDerivative_pullback` provide for a `C²` map.

The curvature of `f^* ∇` is tensorial, so it may be computed on `τ ∘ f` for a local section `τ`
of `V`. Expanding `df Z` in the coordinate frame `(E_k)` of a chart at `f x`, the covariant
derivative `(f^* ∇)_Z (τ ∘ f)` is the sum of the components of `df Z` times `(∇_{E_k} τ) ∘ f`. A
second derivative produces derivatives of those components, which recombine into `df [X, Y]`,
and second covariant derivatives `∇_{E_l} ∇_{E_k} τ`, whose commutator is the curvature since
coordinate fields commute.

## ii. Key results

* `CovariantDerivative.apply_sum_smul`: the Leibniz rule for finite sums of function multiples of
  sections.
* `VectorField.mlieBracket_symmL_const`: coordinate fields commute.
* `CovariantDerivative.curvatureTensor_pullback`: the curvature of a pullback connection is the
  pullback of the curvature.

## iii. Table of contents

- A. Curvature of pullback connections

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackTorsion`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Tensor`
-/

/-!
## A. Curvature of pullback connections
-/

public section

open Bundle FiberBundle Filter Set VectorField
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {ι : Type*} {g : ι → M → ℝ} {σ : ι → Π x, V x} {x : M}

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- A finite sum of differentiable function multiples of differentiable sections is
differentiable. -/
lemma mdifferentiableAt_sum_smul_section (s : Finset ι) (hg : ∀ i ∈ s, MDiffAt (g i) x)
    (hσ : ∀ i ∈ s, MDiffAt (T% (σ i)) x) :
    MDiffAt (T% (fun y ↦ ∑ i ∈ s, g i y • σ i y)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mdifferentiableAt_zeroSection ..
  | insert a s ha ih =>
    have h1 : MDiffAt (T% (fun y ↦ g a y • σ a y)) x :=
      (hg a (Finset.mem_insert_self a s)).smul_section (hσ a (Finset.mem_insert_self a s))
    have h2 := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact mdifferentiableAt_add_section h1 h2

/-- The Leibniz rule for finite sums: `∇ (Σ_i g_i σ_i) = Σ_i (g_i ∇ σ_i + d g_i ⊗ σ_i)` for
functions and sections differentiable at the point. -/
lemma apply_sum_smul (cov : CovariantDerivative I F V) (s : Finset ι)
    (hg : ∀ i ∈ s, MDiffAt (g i) x) (hσ : ∀ i ∈ s, MDiffAt (T% (σ i)) x) :
    cov (fun y ↦ ∑ i ∈ s, g i y • σ i y) x =
      ∑ i ∈ s, (g i x • cov (σ i) x + (mvfderiv I (g i) x).smulRight (σ i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun y ↦ ∑ i ∈ (∅ : Finset ι), g i y • σ i y) = 0 := by
      funext y
      simp
    rw [h0, cov.zero]
    simp
  | insert a s ha ih =>
    have h1 : MDiffAt (T% (fun y ↦ g a y • σ a y)) x :=
      (hg a (Finset.mem_insert_self a s)).smul_section (hσ a (Finset.mem_insert_self a s))
    have hg' (i) (hi : i ∈ s) := hg i (Finset.mem_insert_of_mem hi)
    have hσ' (i) (hi : i ∈ s) := hσ i (Finset.mem_insert_of_mem hi)
    have h2 := mdifferentiableAt_sum_smul_section s hg' hσ'
    have heq : (fun y ↦ ∑ i ∈ insert a s, g i y • σ i y) =
        (fun y ↦ g a y • σ a y) + fun y ↦ ∑ i ∈ s, g i y • σ i y := by
      funext y
      simp [Finset.sum_insert ha]
    rw [heq, cov.isCovariantDerivativeOnUniv.add h1 h2, ih hg' hσ', Finset.sum_insert ha]
    congr 1
    exact cov.isCovariantDerivativeOnUniv.leibniz (hσ a (Finset.mem_insert_self a s))
      (hg a (Finset.mem_insert_self a s))

end Sum

end CovariantDerivative

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- Coordinate fields commute: the frame fields of a tangent chart have vanishing bracket on the
chart domain. -/
lemma VectorField.mlieBracket_symmL_const {p q : M} (hq : q ∈ (chartAt H p).source)
    (ζ ξ : E) :
    mlieBracket I (fun y ↦ (trivializationAt E (TangentSpace I) p).symmL ℝ y ζ)
      (fun y ↦ (trivializationAt E (TangentSpace I) p).symmL ℝ y ξ) q = 0 := by
  have hfr (η : E) : MDiffAt (T% (fun y ↦ (trivializationAt E (TangentSpace I) p).symmL ℝ y η))
      q :=
    (((trivializationAt E (TangentSpace I) p).contMDiffOn_symmL_const (I := I) (n := 1) η)
      q hq).contMDiffAt ((trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds hq)
      |>.mdifferentiableAt one_ne_zero
  rw [← Bundle.Trivialization.flatCovariantDerivative_sub hq (hfr ζ) (hfr ξ),
    (trivializationAt E (TangentSpace I) p).flatCovariantDerivative_symmL_const ξ hq,
    (trivializationAt E (TangentSpace I) p).flatCovariantDerivative_symmL_const ζ hq]
  simp

end Frame

namespace CovariantDerivative

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [IsManifold I' 2 M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I']
  (cov : CovariantDerivative I' F V) [ContMDiffCovariantDerivative cov 1]
  (f : C^1⟮I, M; I', M'⟯) [ContMDiffVectorBundle 2 F ((f : M → M') *ᵖ V) I]
  [ContMDiffCovariantDerivative (cov.pullback f) 1]

/-- The curvature of a pullback connection is the pullback of the curvature:
`R^{f^* ∇}_x (u, v) w = R^∇_{f x} (df u, df v) w` for `f` of class `C²` at `x`. -/
lemma curvatureTensor_pullback {x : M} (hf : ContMDiffAt I I' 2 f x)
    (u v : TangentSpace I x) (w : ((f : M → M') *ᵖ V) x) :
    (cov.pullback f).curvatureTensor x u v w =
      cov.curvatureTensor (f x) (mfderiv I I' f x u) (mfderiv I I' f x v) w := by
  classical
  change V (f x) at w
  -- the coordinate frame of `TM'` at `f x`
  let e := trivializationAt E' (TangentSpace I') (f x)
  have hfx : f x ∈ (chartAt H' (f x)).source := mem_chart_source H' (f x)
  let b := Module.finBasis ℝ E'
  let Fr (ζ : E') : Π q : M', TangentSpace I' q := fun q ↦ e.symmL ℝ q ζ
  have hFr (ζ : E') : MDiffAt (T% (Fr ζ)) (f x) :=
    ((e.contMDiffOn_symmL_const (I := I') (n := 1) ζ) (f x) hfx).contMDiffAt
      (e.open_baseSet.mem_nhds hfx) |>.mdifferentiableAt one_ne_zero
  -- a section of `V` with value `w`, and its frame derivatives
  let τ : Π q : M', V q := extend F (show V (f x) from w)
  have hτ : CMDiffAt 2 (T% τ) (f x) := contMDiffAt_extend I' F _
  have hτx : τ (f x) = w := extend_apply_self F _
  have hτev : ∀ᶠ y in 𝓝 x, MDiffAt (T% τ) (f y) := by
    obtain ⟨s, hs, hτs⟩ := exists_mdifferentiableOn_extend I' F (show V (f x) from w)
    filter_upwards [hf.continuousAt.preimage_mem_nhds (interior_mem_nhds.mpr hs)] with y hy
    exact (hτs.mono interior_subset (f y) hy).mdifferentiableAt
      (isOpen_interior.mem_nhds hy)
  let S (k : Fin (Module.finrank ℝ E')) : Π q : M', V q := fun q ↦ cov τ q (Fr (b k) q)
  have hS (k) : MDiffAt (T% (S k)) (f x) := cov.mdifferentiableAt_apply hτ (hFr (b k))
  -- extensions on `M`, the pulled-back section and the chart components of `df`
  let X : Π y : M, TangentSpace I y := extend E u
  let Y : Π y : M, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  let σ : Π y : M, ((f : M → M') *ᵖ V) y := fun y ↦ τ (f y)
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y ↦ (⟨y, σ y⟩ : TotalSpace F ((f : M → M') *ᵖ V))) x :=
    hτ.pullback_section hf
  let c (Z : Π y : M, TangentSpace I y) (y : M) : E' :=
    e.continuousLinearMapAt ℝ (f y) (mfderiv I I' f y (Z y))
  let g (Z : Π y : M, TangentSpace I y) (k : Fin (Module.finrank ℝ E')) (y : M) : ℝ :=
    b.coord k (c Z y)
  have hc (Z : Π y : M, TangentSpace I y) (hZ : MDiffAt (T% Z) x) : MDiffAt (c Z) x :=
    Bundle.Trivialization.mdifferentiableAt_continuousLinearMapAt_mfderiv hfx hf hZ
  have hdg (Z : Π y : M, TangentSpace I y) (hZ : MDiffAt (T% Z) x) (k) (t : TangentSpace I x) :
      mvfderiv I (g Z k) x t = b.coord k (mvfderiv I (c Z) x t) := by
    have h := mvfderiv_comp_apply (g := LinearMap.toContinuousLinearMap (b.coord k))
      (f := c Z) x (LinearMap.toContinuousLinearMap (b.coord k)).differentiableAt.mdifferentiableAt
      (hc Z hZ) t
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
    exact h
  have hg (Z : Π y : M, TangentSpace I y) (hZ : MDiffAt (T% Z) x) (k) : MDiffAt (g Z k) x :=
    (LinearMap.toContinuousLinearMap (b.coord k)).differentiableAt.comp_mdifferentiableAt
      (hc Z hZ)
  -- the expansion of `df` in the coordinate frame
  have hexp (Z : Π y : M, TangentSpace I y) {y : M} (hy : f y ∈ (chartAt H' (f x)).source) :
      mfderiv I I' f y (Z y) = ∑ k, g Z k y • Fr (b k) (f y) := by
    calc mfderiv I I' f y (Z y) = e.symmL ℝ (f y) (c Z y) :=
          (e.symmL_continuousLinearMapAt (R := ℝ) hy _).symm
      _ = e.symmL ℝ (f y) (∑ k, g Z k y • b k) := by
          congr 1
          exact (b.sum_repr (c Z y)).symm
      _ = ∑ k, g Z k y • Fr (b k) (f y) := by
          simp only [map_sum, map_smul, Fr]
  -- first derivatives of the pulled-back section
  let S' (k : Fin (Module.finrank ℝ E')) : Π y : M, ((f : M → M') *ᵖ V) y := fun y ↦ S k (f y)
  have hS' (k) : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ (⟨y, S' k y⟩ : TotalSpace F ((f : M → M') *ᵖ V))) x :=
    (hS k).pullback_section (hf.mdifferentiableAt two_ne_zero)
  have hD1 (Z : Π y : M, TangentSpace I y) :
      ∀ᶠ y in 𝓝 x, (cov.pullback f) σ y (Z y) = ∑ k, g Z k y • S' k y := by
    filter_upwards [hτev, hf.continuousAt.preimage_mem_nhds
      ((chartAt H' (f x)).open_source.mem_nhds hfx)] with y hτy hy
    have h := cov.pullback_apply_section f (x := y) hτy
    change (cov.pullback f) (fun y ↦ τ (f y)) y (Z y) = _
    rw [h]
    change cov τ (f y) (mfderiv I I' f y (Z y)) = _
    rw [hexp Z hy, map_sum]
    simp only [map_smul, S', S]
    rfl
  -- second derivatives
  have hD2 (Z W : Π y : M, TangentSpace I y) (hZ : MDiffAt (T% Z) x) :
      (cov.pullback f) (fun y ↦ (cov.pullback f) σ y (Z y)) x (W x) =
        ∑ k, (g Z k x • cov (S k) (f x) (mfderiv I I' f x (W x)) +
          mvfderiv I (g Z k) x (W x) • S k (f x)) := by
    have hDZ := (cov.pullback f).mdifferentiableAt_apply hσ hZ
    have hsum := mdifferentiableAt_sum_smul_section (I := I) Finset.univ
      (fun k _ ↦ hg Z hZ k) (fun k _ ↦ hS' k)
    rw [(cov.pullback f).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hDZ hsum univ_mem
      (hD1 Z), apply_sum_smul (cov.pullback f) Finset.univ (fun k _ ↦ hg Z hZ k)
      (fun k _ ↦ hS' k)]
    simp only [sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cov.pullback_apply_section f (hS k)]
    rfl
  -- the bracket term
  have hD3 : (cov.pullback f) σ x (mlieBracket I X Y x) =
      ∑ k, (mvfderiv I (g Y k) x (X x) - mvfderiv I (g X k) x (Y x)) • S k (f x) := by
    have hbr : mvfderiv I (c Y) x (X x) - mvfderiv I (c X) x (Y x) =
        e.continuousLinearMapAt ℝ (f x) (mfderiv I I' f x (mlieBracket I X Y x)) :=
      Bundle.Trivialization.mvfderiv_continuousLinearMapAt_mfderiv_sub hfx hf hX hY
    have hexp' : mfderiv I I' f x (mlieBracket I X Y x) =
        ∑ k, (mvfderiv I (g Y k) x (X x) - mvfderiv I (g X k) x (Y x)) • Fr (b k) (f x) := by
      calc mfderiv I I' f x (mlieBracket I X Y x) =
            e.symmL ℝ (f x) (mvfderiv I (c Y) x (X x) - mvfderiv I (c X) x (Y x)) := by
            rw [hbr]
            exact (e.symmL_continuousLinearMapAt (R := ℝ) hfx _).symm
        _ = e.symmL ℝ (f x) (∑ k, b.coord k (mvfderiv I (c Y) x (X x) -
              mvfderiv I (c X) x (Y x)) • b k) := by
            congr 1
            exact (b.sum_repr _).symm
        _ = _ := by
            simp only [map_sum, map_smul, map_sub, hdg Y hY, hdg X hX, Fr]
    have h := cov.pullback_apply_section f (x := x) (hτ.mdifferentiableAt two_ne_zero)
    change (cov.pullback f) (fun y ↦ τ (f y)) x (mlieBracket I X Y x) = _
    rw [h]
    change cov τ (f x) (mfderiv I I' f x (mlieBracket I X Y x)) = _
    rw [hexp', map_sum]
    simp only [map_smul, S]
  -- curvature on the coordinate frame
  have hR (l k) : cov.curvatureTensor (f x) (Fr (b l) (f x)) (Fr (b k) (f x)) w =
      cov (S k) (f x) (Fr (b l) (f x)) - cov (S l) (f x) (Fr (b k) (f x)) := by
    have h := cov.curvatureTensor_apply (hFr (b l)) (hFr (b k)) hτ
    rw [hτx] at h
    rw [h, curvature_apply, VectorField.mlieBracket_symmL_const hfx, map_zero, sub_zero]
  have hlhs : (cov.pullback f).curvatureTensor x u v w = (cov.pullback f).curvature X Y σ x := by
    rw [← (cov.pullback f).curvatureTensor_apply hX hY hσ]
    rw [show X x = u from extend_apply_self E u, show Y x = v from extend_apply_self E v]
    exact congrArg _ hτx.symm
  have hu : mfderiv I I' f x u = ∑ k, g X k x • Fr (b k) (f x) := by
    rw [← hexp X hfx, show X x = u from extend_apply_self E u]
  have hv : mfderiv I I' f x v = ∑ k, g Y k x • Fr (b k) (f x) := by
    rw [← hexp Y hfx, show Y x = v from extend_apply_self E v]
  have hfin : (cov.pullback f).curvature X Y σ x =
      ((∑ k, (g Y k x • ∑ l, g X l x • cov (S k) (f x) (Fr (b l) (f x)) +
          mvfderiv I (g Y k) x (X x) • S k (f x))) -
        (∑ k, (g X k x • ∑ l, g Y l x • cov (S k) (f x) (Fr (b l) (f x)) +
          mvfderiv I (g X k) x (Y x) • S k (f x))) -
        (∑ k, (mvfderiv I (g Y k) x (X x) - mvfderiv I (g X k) x (Y x)) • S k (f x)) :
          V (f x)) := by
    rw [curvature_apply, hD2 Y X hY, hD2 X Y hX, hD3, hexp X hfx, hexp Y hfx]
    simp only [map_sum, map_smul]
    rfl
  rw [hlhs, hfin, hu, hv]
  change @Eq (V (f x)) _ _
  simp only [map_sum, map_smul, sum_apply, smul_apply, hR]
  have key : ∑ k, g X k x • ∑ l, g Y l x • cov (S k) (f x) (Fr (b l) (f x)) =
      ∑ k, g Y k x • ∑ l, g X l x • cov (S l) (f x) (Fr (b k) (f x)) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm]
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_smul]
  rw [key]
  abel

end Curvature

end CovariantDerivative
