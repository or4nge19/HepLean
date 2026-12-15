/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Gradient
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Tensor
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivial
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.MetricContraction
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.HomTrace

/-!
# Rough Laplacian of a bundle section

The base connection differentiates tangent vectors and the bundle connection differentiates
sections.

## i. Overview

Only the tangent spaces carry a metric. Its inverse contracts the two tangent slots
of the covariant Hessian, leaving the value in the original fibre, even in infinite rank.

The contraction uses the algebraic bilinear map underlying the Hessian. It requires no
choice of norm on the fibres.

* `CovariantDerivative.roughLaplacian` is the positive trace convention `tr_g ∇²`.

## ii. Key results

* `roughLaplacian_map_of_commute` gives naturality for a morphism intertwining the connections.
* `roughLaplacian_map_of_parallel` uses vanishing covariant derivative in the Hom bundle.
* `roughLaplacian_trace` commutes the operator through the trace of an endomorphism.

The proofs work with differentiability of the first derivative at a single point. This permits
connections of low regularity. The first derivative identities are used on a neighbourhood
because connections are only constrained on differentiable germs.

## iii. Table of contents

- A. Rough Laplacian of a bundle section

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Gradient`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Tensor`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Trivial`
-/

/-!
## A. Rough Laplacian of a bundle section
-/

open Bundle FiberBundle Filter Module PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

public noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (cov : CovariantDerivative I F V)
  {s t : Π y, V y} {x : M}

/-- The first derivative as a section of the Hom bundle. -/
local notation "TD% " A => fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
  (E := fun y ↦ TangentSpace I y →L[ℝ] V y) y (A y)

variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The rough Laplacian of a section is its covariant Hessian traced in the base metric. -/
@[expose] def roughLaplacian (s : Π y, V y) (x : M) : V x :=
  metricContraction (D.hessian cov s x).toLinearMap₁₂

/-- In algebraic form the rough Laplacian contracts the two derivative slots. -/
lemma roughLaplacian_apply (s : Π y, V y) (x : M) :
    D.roughLaplacian cov s x = metricContraction (D.hessian cov s x).toLinearMap₁₂ :=
  rfl

/-- In a basis and its metric dual each diagonal term occurs once. -/
lemma roughLaplacian_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (TangentSpace I x)) (s : Π y, V y) :
    D.roughLaplacian cov s x =
      ∑ i, D.hessian cov s x (b i) (metricForm.dualBasis toBilinForm_nondegenerate b i) :=
  metricContraction_eq_sum b _

/-- The rough Laplacian kills the zero section. -/
@[simp] lemma roughLaplacian_zero : D.roughLaplacian cov 0 = 0 := by
  funext x
  rw [roughLaplacian_apply, hessian, cov.zero, CovariantDerivative.zero, Pi.zero_apply]
  exact metricContraction_zero

/-- A section parallel near a point has vanishing rough Laplacian there. -/
lemma roughLaplacian_eq_zero_of_parallel (h : ∀ᶠ y in 𝓝 x, cov s y = 0) :
    D.roughLaplacian cov s x = 0 := by
  have hd : MDiffAt (TD% (cov s)) x := by
    refine (mdifferentiableAt_zeroSection ℝ
      (fun y : M ↦ TangentSpace I y →L[ℝ] V y)).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    rw [hy]
    rfl
  rw [roughLaplacian_apply, hessian,
    (D.homBundle cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd
      (mdifferentiableAt_zeroSection ℝ _) univ_mem (σ' := 0) h,
    CovariantDerivative.zero, Pi.zero_apply]
  exact metricContraction_zero

/-- Equality of differentiable germs propagates through both derivatives. -/
lemma roughLaplacian_congr_of_eventuallyEq (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y)
    (hds : MDiffAt (TD% (cov s)) x) (hst : ∀ᶠ y in 𝓝 x, s y = t y) :
    D.roughLaplacian cov s x = D.roughLaplacian cov t x := by
  have hd : ∀ᶠ y in 𝓝 x, cov s y = cov t y := by
    filter_upwards [hs, eventually_eventually_nhds.mpr hst] with y hsy he
    refine cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hsy
      (hsy.congr_of_eventuallyEq ?_) univ_mem he
    filter_upwards [he] with z hz using congrArg (TotalSpace.mk' F z) hz.symm
  have hdt : MDiffAt (TD% (cov t)) x := by
    refine hds.congr_of_eventuallyEq ?_
    filter_upwards [hd] with z hz
    rw [hz]
  exact congrArg (fun h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x ↦
      metricContraction h.toLinearMap₁₂)
    ((D.homBundle cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hds hdt univ_mem hd)


section Leibniz

open PseudoRiemannian

variable {f : M → ℝ}

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- The Hessian product rule needs differentiability near the point and differentiability of
the two first derivatives there. No regularity of either connection is required. -/
lemma hessian_smul (hf : ∀ᶠ y in 𝓝 x, MDiffAt f y)
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y)
    (hdf : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (mvfderiv I f y)) x)
    (hds : MDiffAt (TD% (cov s)) x) (u v : TangentSpace I x) :
    D.hessian cov (f • s) x u v =
      (D.hessian (trivial I M ℝ) f x u v : ℝ) • s x +
      mvfderiv I f x u • cov s x v + mvfderiv I f x v • cov s x u +
      f x • D.hessian cov s x u v := by
  let A := fun y ↦ (mvfderiv I f y).smulRight (s y)
  have he : ∀ᶠ y in 𝓝 x, cov (f • s) y = (f • cov s + A) y := by
    filter_upwards [hf, hs] with y hy hsy
    exact cov.isCovariantDerivativeOnUniv.leibniz hsy hy
  have ha := hf.self_of_nhds.smul_section hds
  have hb := hdf.smulRight_bundle hs.self_of_nhds
  have hd : MDiffAt (TD% (cov (f • s))) x := by
    refine (mdifferentiableAt_add_section ha hb).congr_of_eventuallyEq ?_
    filter_upwards [he] with y hy
    rw [hy]
  rw [hessian, (D.homBundle cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hd (mdifferentiableAt_add_section ha hb) univ_mem he,
    (D.homBundle cov).isCovariantDerivativeOnUniv.add ha hb,
    (D.homBundle cov).isCovariantDerivativeOnUniv.leibniz hds hf.self_of_nhds,
    add_apply, D.homBundle_smulRight cov hdf hs.self_of_nhds]
  have h : (trivial I M ℝ) f = mvfderiv I f := rfl
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hessian, h]
  abel

/-- Variable-coefficient Leibniz rule at the level of differentiable first derivatives. -/
lemma roughLaplacian_smul_of_mdifferentiableAt (hf : ∀ᶠ y in 𝓝 x, MDiffAt f y)
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y)
    (hdf : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (mvfderiv I f y)) x)
    (hds : MDiffAt (TD% (cov s)) x) :
    D.roughLaplacian cov (f • s) x =
      D.roughLaplacian (trivial I M ℝ) f x • s x +
      (2 : ℝ) • cov s x (gradient I f x) + f x • D.roughLaplacian cov s x := by
  let A := (mvfderiv I f x).toLinearMap.smulRight (cov s x).toLinearMap
  let L : ℝ →ₗ[ℝ] V x := LinearMap.id.smulRight (s x)
  have he : (D.hessian cov (f • s) x).toLinearMap₁₂ =
      (D.hessian (trivial I M ℝ) f x).toLinearMap₁₂.compr₂ L + A + A.flip +
        f x • (D.hessian cov s x).toLinearMap₁₂ := by
    ext u v
    exact D.hessian_smul cov hf hs hdf hds u v
  have ha : metricContraction A = cov s x (gradient I f x) := by
    let b := finBasis ℝ (TangentSpace I x)
    rw [metricContraction_eq_sum_dualBasis_left b, ← b.sum_repr (gradient I f x), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := LinearMap.BilinForm.dualBasis_repr_apply toBilinForm_nondegenerate
      (metricForm.dualBasis toBilinForm_nondegenerate b) (gradient I f x) i
    rw [LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm, metricForm_apply,
      inner_gradient_left] at h
    rw [map_smul, h]
    rfl
  rw [roughLaplacian_apply, he, map_add, map_add, map_add, map_smul,
    metricContraction_flip, ha, ← map_metricContraction, add_assoc _ _ (cov s x _), ← two_smul ℝ]
  rfl

end Leibniz

/-- The rough Laplacian is additive as soon as both first derivatives are differentiable
at the point and the sections are differentiable nearby. -/
lemma roughLaplacian_add_of_mdifferentiableAt
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y) (ht : ∀ᶠ y in 𝓝 x, MDiffAt (T% t) y)
    (hd : MDiffAt (TD% (cov s)) x) (he : MDiffAt (TD% (cov t)) x) :
    D.roughLaplacian cov (s + t) x = D.roughLaplacian cov s x + D.roughLaplacian cov t x := by
  have ha : ∀ᶠ y in 𝓝 x, cov (s + t) y = (cov s + cov t) y :=
    (hs.and ht).mono fun _ hy ↦ cov.isCovariantDerivativeOnUniv.add hy.1 hy.2
  have hb := mdifferentiableAt_add_section hd he
  have hc : MDiffAt (TD% (cov (s + t))) x := by
    refine hb.congr_of_eventuallyEq ?_
    filter_upwards [ha] with y hy
    rw [hy]
  rw [roughLaplacian, roughLaplacian, roughLaplacian, ← map_add, ← map_add]
  apply congrArg _
  exact congrArg _ (((D.homBundle cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hc hb univ_mem ha).trans ((D.homBundle cov).isCovariantDerivativeOnUniv.add hd he))

/-- Homogeneity under the differentiability hypotheses on the first derivative alone. -/
lemma roughLaplacian_const_smul_of_mdifferentiableAt (c : ℝ)
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y) (hd : MDiffAt (TD% (cov s)) x) :
    D.roughLaplacian cov (c • s) x = c • D.roughLaplacian cov s x := by
  have ha : ∀ᶠ y in 𝓝 x, cov (c • s) y = (c • cov s) y :=
    hs.mono fun _ hy ↦ cov.isCovariantDerivativeOnUniv.smul_const c hy
  have hb : MDiffAt (TD% (c • cov s)) x := mdifferentiableAt_const.smul_section hd
  have hc : MDiffAt (TD% (cov (c • s))) x := by
    refine hb.congr_of_eventuallyEq ?_
    filter_upwards [ha] with y hy
    rw [hy]
  rw [roughLaplacian, roughLaplacian, ← map_smul, ← map_smul]
  apply congrArg _
  exact congrArg _ (((D.homBundle cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hc hb univ_mem ha).trans ((D.homBundle cov).isCovariantDerivativeOnUniv.smul_const c hd))

/-- Negation for differentiable germs with differentiable covariant derivative at the point. -/
lemma roughLaplacian_neg_of_mdifferentiableAt
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y) (hd : MDiffAt (TD% (cov s)) x) :
    D.roughLaplacian cov (-s) x = -D.roughLaplacian cov s x := by
  simpa using D.roughLaplacian_const_smul_of_mdifferentiableAt cov (-1) hs hd

/-- Subtraction only requires differentiability of the two first derivatives at the point. -/
lemma roughLaplacian_sub_of_mdifferentiableAt
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y) (ht : ∀ᶠ y in 𝓝 x, MDiffAt (T% t) y)
    (hd : MDiffAt (TD% (cov s)) x) (he : MDiffAt (TD% (cov t)) x) :
    D.roughLaplacian cov (s - t) x = D.roughLaplacian cov s x - D.roughLaplacian cov t x := by
  have hn : MDiffAt (TD% (cov (-t))) x := by
    refine (mdifferentiableAt_neg_section he).congr_of_eventuallyEq ?_
    filter_upwards [ht] with y hy
    have ha := cov.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hy
    simp only [neg_one_smul] at ha
    rw [ha]
    rfl
  rw [sub_eq_add_neg, D.roughLaplacian_add_of_mdifferentiableAt cov hs
    (ht.mono fun _ hy ↦ mdifferentiableAt_neg_section hy) hd hn,
    D.roughLaplacian_neg_of_mdifferentiableAt cov ht he, sub_eq_add_neg]

/-- First derivative germs suffice for finite sums, including the empty sum. -/
lemma roughLaplacian_sum_of_mdifferentiableAt {ι : Type*} {a : Finset ι} {σ : ι → Π y, V y}
    (hs : ∀ i ∈ a, ∀ᶠ y in 𝓝 x, MDiffAt (T% (σ i)) y)
    (hd : ∀ i ∈ a, MDiffAt (TD% (cov (σ i))) x) :
    D.roughLaplacian cov (∑ i ∈ a, σ i) x = ∑ i ∈ a, D.roughLaplacian cov (σ i) x := by
  classical
  suffices (∀ᶠ y in 𝓝 x, MDiffAt (T% (∑ i ∈ a, σ i)) y) ∧
      MDiffAt (TD% (cov (∑ i ∈ a, σ i))) x ∧
      D.roughLaplacian cov (∑ i ∈ a, σ i) x = ∑ i ∈ a, D.roughLaplacian cov (σ i) x from
    this.2.2
  induction a using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, roughLaplacian_zero, cov.zero]
    exact ⟨.of_forall fun _ ↦ mdifferentiableAt_zeroSection ℝ V,
      mdifferentiableAt_zeroSection ℝ (fun y : M ↦ TangentSpace I y →L[ℝ] V y), rfl⟩
  | insert i a hi ih =>
    obtain ⟨ha, he, hr⟩ := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hd j (Finset.mem_insert_of_mem hj))
    have h := hs i (Finset.mem_insert_self ..)
    have k := hd i (Finset.mem_insert_self ..)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      D.roughLaplacian_add_of_mdifferentiableAt cov h ha k he, hr]
    refine ⟨(h.and ha).mono fun _ hy ↦ mdifferentiableAt_add_section hy.1 hy.2,
      (mdifferentiableAt_add_section k he).congr_of_eventuallyEq ?_, rfl⟩
    filter_upwards [h, ha] with y hy hz
    rw [cov.isCovariantDerivativeOnUniv.add hy hz]
    rfl

section Algebra

variable [T2Space M] [IsManifold I 2 M] [ContMDiffVectorBundle 2 F V I]
  [ContMDiffCovariantDerivative cov 1]

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- The derivative of a twice differentiable section for a `C¹` connection is differentiable. -/
lemma mdifferentiableAt_covariantDerivative (hs : CMDiffAt 2 (T% s) x) :
    MDiffAt (TD% (cov s)) x := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) F V I := by norm_num; infer_instance
  exact (cov.contMDiffAt (n := 1) hs
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))).mdifferentiableAt one_ne_zero

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- The Hessian commutator on tangent vectors, with the full torsion correction. -/
lemma hessian_sub_hessian_eq_curvatureTensor_sub_torsion [FiniteDimensional ℝ F]
    (hs : CMDiffAt 2 (T% s) x) (u v : TangentSpace I x) :
    D.hessian cov s x u v - D.hessian cov s x v u =
      cov.curvatureTensor x u v (s x) - cov s x (D.torsion x u v) := by
  have hu := mdifferentiableAt_extend I E u
  have hv := mdifferentiableAt_extend I E v
  have h := D.hessian_sub_hessian_eq_curvature_sub_torsion cov s
    (cov.mdifferentiableAt_covariantDerivative hs) hu hv
  rw [← cov.curvatureTensor_apply hu hv hs] at h
  simpa only [extend_apply_self] using h

/-- For a `C²` section and coefficient, the mixed derivative is twice the derivative
along the gradient, in every signature and for any auxiliary connection. -/
lemma roughLaplacian_smul {f : M → ℝ} (hf : CMDiffAt 2 f x) (hs : CMDiffAt 2 (T% s) x) :
    D.roughLaplacian cov (f • s) x =
      D.roughLaplacian (trivial I M ℝ) f x • s x +
      (2 : ℝ) • cov s x (PseudoRiemannian.gradient I f x) + f x • D.roughLaplacian cov s x :=
  D.roughLaplacian_smul_of_mdifferentiableAt cov
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf).mono fun _ hy ↦
      hy.mdifferentiableAt two_ne_zero)
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hs).mono fun _ hy ↦
      hy.mdifferentiableAt two_ne_zero)
    ((contMDiffAt_trivial (n := 1) hf).mdifferentiableAt one_ne_zero)
    (cov.mdifferentiableAt_covariantDerivative hs)

open PseudoRiemannian in
/-- The double commutator with scalar multiplication is twice the inverse metric on the
two differentials, acting by the identity on the fibre. This computes the principal symbol. -/
lemma roughLaplacian_double_commutator {f g : M → ℝ}
    (hf : CMDiffAt 2 f x) (hg : CMDiffAt 2 g x) (hs : CMDiffAt 2 (T% s) x) :
    D.roughLaplacian cov (f • g • s) x - f x • D.roughLaplacian cov (g • s) x -
      g x • D.roughLaplacian cov (f • s) x + (f x * g x) • D.roughLaplacian cov s x =
        (2 * pseudoInner ℝ (gradient I f x) (gradient I g x)) • s x := by
  rw [D.roughLaplacian_smul cov hf (hg.smul_section hs), D.roughLaplacian_smul cov hg hs,
    D.roughLaplacian_smul cov hf hs,
    cov.isCovariantDerivativeOnUniv.leibniz (hs.mdifferentiableAt two_ne_zero)
      (hg.mdifferentiableAt two_ne_zero), add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_gradient_right, Pi.smul_apply']
  module

/-- Additivity of the rough Laplacian on twice differentiable germs. -/
lemma roughLaplacian_add (hs : CMDiffAt 2 (T% s) x) (ht : CMDiffAt 2 (T% t) x) :
    D.roughLaplacian cov (s + t) x = D.roughLaplacian cov s x + D.roughLaplacian cov t x :=
  D.roughLaplacian_add_of_mdifferentiableAt cov
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hs).mono fun _ hy ↦
      hy.mdifferentiableAt two_ne_zero)
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp ht).mono fun _ hy ↦
      hy.mdifferentiableAt two_ne_zero)
    (cov.mdifferentiableAt_covariantDerivative hs) (cov.mdifferentiableAt_covariantDerivative ht)

/-- Constant scalar multiples pass through the rough Laplacian. -/
lemma roughLaplacian_const_smul (c : ℝ) (hs : CMDiffAt 2 (T% s) x) :
    D.roughLaplacian cov (c • s) x = c • D.roughLaplacian cov s x :=
  D.roughLaplacian_const_smul_of_mdifferentiableAt cov c
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hs).mono fun _ hy ↦
      hy.mdifferentiableAt two_ne_zero)
    (cov.mdifferentiableAt_covariantDerivative hs)

/-- The rough Laplacian respects negation. -/
lemma roughLaplacian_neg (hs : CMDiffAt 2 (T% s) x) :
    D.roughLaplacian cov (-s) x = -D.roughLaplacian cov s x := by
  simpa using D.roughLaplacian_const_smul cov (-1) hs

/-- The rough Laplacian respects subtraction. -/
lemma roughLaplacian_sub (hs : CMDiffAt 2 (T% s) x) (ht : CMDiffAt 2 (T% t) x) :
    D.roughLaplacian cov (s - t) x = D.roughLaplacian cov s x - D.roughLaplacian cov t x := by
  rw [sub_eq_add_neg, D.roughLaplacian_add cov hs ht.neg_section,
    D.roughLaplacian_neg cov ht, sub_eq_add_neg]

/-- The rough Laplacian distributes over finite sums of twice differentiable sections. -/
lemma roughLaplacian_sum {ι : Type*} {a : Finset ι} {σ : ι → Π y, V y}
    (hσ : ∀ i ∈ a, CMDiffAt 2 (T% (σ i)) x) :
    D.roughLaplacian cov (∑ i ∈ a, σ i) x = ∑ i ∈ a, D.roughLaplacian cov (σ i) x :=
  D.roughLaplacian_sum_of_mdifferentiableAt cov
    (fun i hi ↦ ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp (hσ i hi)).mono
      fun _ hy ↦ hy.mdifferentiableAt two_ne_zero)
    (fun i hi ↦ cov.mdifferentiableAt_covariantDerivative (hσ i hi))

end Algebra

section Naturality

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  (cov' : CovariantDerivative I G W)

/-- First derivatives with values in the target bundle. -/
local notation "TW% " A => fun y ↦ TotalSpace.mk' (E →L[ℝ] G)
  (E := fun y ↦ TangentSpace I y →L[ℝ] W y) y (A y)

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- A fibrewise linear map intertwining first derivatives intertwines Hessians. -/
lemma hessian_map_of_commute (L : Π y, V y →ₗ[ℝ] W y)
    (hL : ∀ᶠ y in 𝓝 x, ∀ t : Π z, V z, MDiffAt (T% t) y → ∀ u : TangentSpace I y,
      cov' (fun z ↦ L z (t z)) y u = L y (cov t y u))
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y) (hds : MDiffAt (TD% (cov s)) x)
    (hdt : MDiffAt (TW% (cov' (fun z ↦ L z (s z)))) x) (u v : TangentSpace I x) :
    D.hessian cov' (fun z ↦ L z (s z)) x u v = L x (D.hessian cov s x u v) := by
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  have he : ∀ᶠ y in 𝓝 x, cov' (fun z ↦ L z (s z)) y (Y y) = L y (cov s y (Y y)) :=
    (hL.and hs).mono fun _ h ↦ h.1 s h.2 _
  have hd := hdt.clm_bundle_apply hY
  have hd' : MDiffAt (T% (fun y ↦ L y (cov s y (Y y)))) x := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [he] with y hy
    rw [hy]
  have h := cov'.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd hd' univ_mem he
  rw [← extend_apply_self E v, hessian_apply D cov' _ hdt hY, hessian_apply D cov _ hds hY,
    h, hL.self_of_nhds _ (hds.clm_bundle_apply hY), hL.self_of_nhds s hs.self_of_nhds, map_sub]

/-- Naturality under every fibrewise linear map commuting with covariant differentiation. -/
lemma roughLaplacian_map_of_commute (L : Π y, V y →ₗ[ℝ] W y)
    (hL : ∀ᶠ y in 𝓝 x, ∀ t : Π z, V z, MDiffAt (T% t) y → ∀ u : TangentSpace I y,
      cov' (fun z ↦ L z (t z)) y u = L y (cov t y u))
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y) (hds : MDiffAt (TD% (cov s)) x)
    (hdt : MDiffAt (TW% (cov' (fun z ↦ L z (s z)))) x) :
    D.roughLaplacian cov' (fun z ↦ L z (s z)) x = L x (D.roughLaplacian cov s x) := by
  rw [roughLaplacian_apply, roughLaplacian_apply, map_metricContraction]
  congr 1
  ext u v
  exact D.hessian_map_of_commute cov cov' L hL hs hds hdt u v

/-- For a differentiable parallel Hom section only the source derivative needs regularity. -/
lemma roughLaplacian_map_of_parallel [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
    {L : Π y, V y →L[ℝ] W y}
    (hL : ∀ᶠ y in 𝓝 x, MDiffAt (fun z ↦ TotalSpace.mk' (F →L[ℝ] G)
      (E := fun z ↦ V z →L[ℝ] W z) z (L z)) y)
    (hp : ∀ᶠ y in 𝓝 x, cov.homBundle cov' L y = 0)
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y) (hds : MDiffAt (TD% (cov s)) x) :
    D.roughLaplacian cov' (fun z ↦ L z (s z)) x = L x (D.roughLaplacian cov s x) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ t : Π z, V z, MDiffAt (T% t) y → ∀ u : TangentSpace I y,
      cov' (fun z ↦ L z (t z)) y u = L y (cov t y u) := by
    filter_upwards [hL, hp] with y hy hpy
    intro t ht u
    apply sub_eq_zero.mp
    rw [← cov.homBundle_apply cov' hy ht, hpy, zero_apply, zero_apply]
  refine D.roughLaplacian_map_of_commute cov cov' (fun y ↦ (L y).toLinearMap) h hs hds ?_
  refine (hL.self_of_nhds.clm_comp_bundle hds).congr_of_eventuallyEq ?_
  filter_upwards [h, hs] with y hy hsy
  have he : cov' (fun z ↦ L z (s z)) y = (L y).comp (cov s y) :=
    ContinuousLinearMap.ext (hy s hsy)
  exact congrArg (TotalSpace.mk' (E →L[ℝ] G)
    (E := fun z ↦ TangentSpace I z →L[ℝ] W z) y) he

section Evaluation

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I] {L : Π y, V y →L[ℝ] W y}
  (hL : ∀ᶠ y in 𝓝 x, MDiffAt (fun z ↦ TotalSpace.mk' (F →L[ℝ] G)
    (E := fun z ↦ V z →L[ℝ] W z) z (L z)) y)
  (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y)
  (hdL : MDiffAt (fun z ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] G)
    (E := fun z ↦ TangentSpace I z →L[ℝ] V z →L[ℝ] W z) z (cov.homBundle cov' L z)) x)
  (hds : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
    (E := fun y ↦ TangentSpace I y →L[ℝ] V y) y (cov s y)) x)

include hL hs hdL hds

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- Differentiability of the derivative of evaluation follows from that of the two input
derivatives, by evaluating against local vector fields. -/
lemma mdifferentiableAt_covariantDerivative_clm_apply :
    MDiffAt (TW% (cov' (fun y ↦ L y (s y)))) x := by
  let C := cov.homBundle cov'
  let t := fun y ↦ L y (s y)
  have he (Y : Π y : M, TangentSpace I y) :
      ∀ᶠ y in 𝓝 x, cov' t y (Y y) = C L y (Y y) (s y) + L y (cov s y (Y y)) := by
    filter_upwards [hL, hs] with y hy hsy
    exact (sub_eq_iff_eq_add.mp (cov.homBundle_apply cov' hy hsy (Y y)).symm)
  refine mdifferentiableAt_hom_section_of_apply (V₂ := W) fun Y hY ↦ ?_
  have hl : MDiffAt (T% (fun y ↦ cov.homBundle cov' L y (Y y) (s y))) x :=
    hdL.clm_bundle_apply₂ hY hs.self_of_nhds
  have hr : MDiffAt (T% (fun y ↦ L y (cov s y (Y y)))) x :=
    MDifferentiableAt.clm_bundle_apply (ϕ := L) (v := fun y ↦ cov s y (Y y))
      hL.self_of_nhds (hds.clm_bundle_apply hY)
  refine (mdifferentiableAt_add_section hl hr).congr_of_eventuallyEq ?_
  filter_upwards [he Y] with y hy
  rw [hy]
  rfl

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- The covariant Hessian of evaluation of a variable bundle morphism.
The two cross terms have opposite slot orders, with no symmetry assumption on the Hessian. -/
lemma hessian_clm_apply {Y : Π y : M, TangentSpace I y}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    D.hessian cov' (fun y ↦ L y (s y)) x u (Y x) =
      D.hessian (cov.homBundle cov') L x u (Y x) (s x) + L x (D.hessian cov s x u (Y x)) +
        cov.homBundle cov' L x u (cov s x (Y x)) + cov.homBundle cov' L x (Y x) (cov s x u) := by
  let C := cov.homBundle cov'
  let t := fun y ↦ L y (s y)
  have he (Y : Π y : M, TangentSpace I y) :
      ∀ᶠ y in 𝓝 x, cov' t y (Y y) = C L y (Y y) (s y) + L y (cov s y (Y y)) := by
    filter_upwards [hL, hs] with y hy hsy
    exact (sub_eq_iff_eq_add.mp (cov.homBundle_apply cov' hy hsy (Y y)).symm)
  have hd := cov.mdifferentiableAt_covariantDerivative_clm_apply cov' hL hs hdL hds
  have hl : MDiffAt (T% (fun y ↦ cov.homBundle cov' L y (Y y) (s y))) x :=
    hdL.clm_bundle_apply₂ hY hs.self_of_nhds
  have hr : MDiffAt (T% (fun y ↦ L y (cov s y (Y y)))) x :=
    MDifferentiableAt.clm_bundle_apply (ϕ := L) (v := fun y ↦ cov s y (Y y))
      hL.self_of_nhds (hds.clm_bundle_apply hY)
  have h₁ := cov'.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hd.clm_bundle_apply hY) (mdifferentiableAt_add_section hl hr) univ_mem (he Y)
  have h₂ := cov'.isCovariantDerivativeOnUniv.add hl hr
  have h₃ := sub_eq_iff_eq_add.mp
    (cov.homBundle_apply cov' (hdL.clm_bundle_apply hY) hs.self_of_nhds u).symm
  have h₄ := (cov.homBundle_apply cov' (ϕ := L) (v := fun y ↦ cov s y (Y y))
    hL.self_of_nhds (hds.clm_bundle_apply hY) u).symm
  rw [sub_eq_iff_eq_add] at h₄
  have h₅ := sub_eq_iff_eq_add.mp
    (cov.homBundle_apply cov' hL.self_of_nhds hs.self_of_nhds (D Y x u)).symm
  rewrite [D.hessian_apply cov' (fun y ↦ L y (s y)) hd hY u]
  rewrite [D.hessian_apply cov s hds hY u]
  rewrite [D.hessian_apply (cov.homBundle cov') L hdL hY u]
  rewrite [h₁, h₂, add_apply, h₃, h₄, h₅, sub_apply, map_sub]
  abel

/-- The connection Laplacian of a bundle morphism acting on a section.
The cross term contracts the two first derivatives in the base metric. -/
lemma roughLaplacian_clm_apply :
    D.roughLaplacian cov' (fun y ↦ L y (s y)) x =
      D.roughLaplacian (cov.homBundle cov') L x (s x) + L x (D.roughLaplacian cov s x) +
        (2 : ℝ) • metricContraction
          ((cov.homBundle cov' L x).toLinearMap₁₂.compl₂ (cov s x).toLinearMap) := by
  let A := (cov.homBundle cov' L x).toLinearMap₁₂.compl₂ (cov s x).toLinearMap
  let ev : (V x →L[ℝ] W x) →ₗ[ℝ] W x :=
    LinearMap.applyₗ (s x) ∘ₗ ContinuousLinearMap.coeLM ℝ
  have he : (D.hessian cov' (fun y ↦ L y (s y)) x).toLinearMap₁₂ =
      (D.hessian (cov.homBundle cov') L x).toLinearMap₁₂.compr₂ ev +
        (D.hessian cov s x).toLinearMap₁₂.compr₂ (L x).toLinearMap + A + A.flip := by
    ext u v
    rw [← extend_apply_self E v]
    exact D.hessian_clm_apply cov cov' hL hs hdL hds (mdifferentiableAt_extend ..) u
  rw [roughLaplacian_apply, he, map_add, map_add, map_add, metricContraction_flip,
    ← map_metricContraction, ← map_metricContraction, add_assoc, ← two_smul ℝ]
  rfl

end Evaluation

end Naturality


/-- Contraction of a bundle endomorphism commutes with the rough Laplacian. -/
lemma roughLaplacian_trace [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
    {A : Π y, V y →L[ℝ] V y}
    (hA : ∀ᶠ y in 𝓝 x, MDiffAt (fun z ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) z (A z)) y)
    (hdA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
      (E := fun y ↦ TangentSpace I y →L[ℝ] V y →L[ℝ] V y) y (cov.homBundle cov A y)) x) :
    D.roughLaplacian (trivial I M ℝ) (fun y ↦ LinearMap.trace ℝ (V y) (A y).toLinearMap) x =
      LinearMap.trace ℝ (V x) (D.roughLaplacian (cov.homBundle cov) A x).toLinearMap := by
  refine D.roughLaplacian_map_of_commute (cov.homBundle cov) (trivial I M ℝ)
    (fun y ↦ (LinearMap.trace ℝ (V y)).comp (ContinuousLinearMap.coeLM ℝ))
    (.of_forall fun _ _ h u ↦ cov.mvfderiv_trace h u) hA hdA ?_
  refine mdifferentiableAt_hom_section_of_apply (V₂ := Bundle.Trivial M ℝ) fun Y hY ↦ ?_
  refine (mdifferentiableAt_section I _).2
    ((hdA.clm_bundle_apply hY).trace_bundle.congr_of_eventuallyEq ?_)
  filter_upwards [hA] with y hy
  exact cov.mvfderiv_trace hy _

end CovariantDerivative
