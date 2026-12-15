/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.RoughLaplacian
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian.Function

/-!
# Bochner's product rule for bundle pairings

A parallel scalar pairing between two bundles differentiates by the Leibniz rule.

## i. Overview

A second
derivative gives two Hessians and two mixed terms. The latter have equal metric contraction
because the inverse base metric is symmetric. Neither bundle needs a nondegenerate pairing.

## ii. Key results

* `CovariantDerivative.hessian_pairing` and `roughLaplacian_pairing` give the second derivative
  and its trace, allowing independent connections on the two bundles.
* `CovariantDerivative.roughLaplacian_pairing_of_parallel` uses the iterated Hom connection.
* `CovariantDerivative.IsPseudoMetricCompatible.bochner_section` gives the Laplacian of the
  squared length of a section for a metric connection.

## iii. Table of contents

- A. Bochner's product rule for bundle pairings

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.RoughLaplacian`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hessian.Function`
-/

/-!
## A. Bochner's product rule for bundle pairings
-/

open Bundle FiberBundle Filter PseudoInnerProductSpace PseudoRiemannian
open scoped Manifold ContDiff Topology

public section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (cov : CovariantDerivative I F V) (cov' : CovariantDerivative I G W)
  {s : Π y, V y} {t : Π y, W y} {x : M}

section Pairing

variable (B : Π y, V y →ₗ[ℝ] W y →ₗ[ℝ] ℝ)
  (hB : ∀ᶠ y in 𝓝 x, ∀ (a : Π z, V z) (b : Π z, W z),
    MDiffAt (T% a) y → MDiffAt (T% b) y →
    MDiffAt (fun z ↦ B z (a z) (b z)) y ∧
      ∀ u : TangentSpace I y, mvfderiv I (fun z ↦ B z (a z) (b z)) y u =
        B y (cov a y u) (b y) + B y (a y) (cov' b y u))
  (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y) (ht : ∀ᶠ y in 𝓝 x, MDiffAt (T% t) y)
  (hds : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
    (E := fun y ↦ TangentSpace I y →L[ℝ] V y) y (cov s y)) x)
  (hdt : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] G)
    (E := fun y ↦ TangentSpace I y →L[ℝ] W y) y (cov' t y)) x)

include hB hs ht hds hdt

/-- The pairing rule gives a differentiable differential by testing it against a local frame.
This is the regularity needed to evaluate a covariant Hessian. -/
lemma mdifferentiableAt_mvfderiv_pairing :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (mvfderiv I (fun z ↦ B z (s z) (t z)) y)) x := by
  refine mdifferentiableAt_hom_section_of_apply (V₂ := Bundle.Trivial M ℝ) fun Y hY ↦ ?_
  have hl := hB.self_of_nhds _ _ (hds.clm_bundle_apply hY) ht.self_of_nhds
  have hr := hB.self_of_nhds _ _ hs.self_of_nhds (hdt.clm_bundle_apply hY)
  refine (mdifferentiableAt_section I _).2 ((hl.1.add hr.1).congr_of_eventuallyEq ?_)
  filter_upwards [hB, hs, ht] with y hy hsy hty using (hy s t hsy hty).2 _

/-- The Hessian of a parallel pairing with both mixed terms, before contraction. -/
lemma hessian_pairing (u v : TangentSpace I x) :
    D.hessian (trivial I M ℝ) (fun z ↦ B z (s z) (t z)) x u v =
      B x (D.hessian cov s x u v) (t x) + B x (s x) (D.hessian cov' t x u v) +
        B x (cov s x u) (cov' t x v) + B x (cov s x v) (cov' t x u) := by
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  have he : (fun y ↦ mvfderiv I (fun z ↦ B z (s z) (t z)) y (Y y)) =ᶠ[𝓝 x]
      fun y ↦ B y (cov s y (Y y)) (t y) + B y (s y) (cov' t y (Y y)) := by
    filter_upwards [hB, hs, ht] with y hy hsy hty using (hy s t hsy hty).2 _
  have hl := hB.self_of_nhds _ _ (hds.clm_bundle_apply hY) ht.self_of_nhds
  have hr := hB.self_of_nhds _ _ hs.self_of_nhds (hdt.clm_bundle_apply hY)
  have hc := (hB.self_of_nhds s t hs.self_of_nhds ht.self_of_nhds).2
  have hd := mdifferentiableAt_mvfderiv_pairing cov cov' B hB hs ht hds hdt
  have htr : (trivial I M ℝ) (fun z ↦ B z (s z) (t z)) =
      mvfderiv I (fun z ↦ B z (s z) (t z)) := rfl
  rw [← extend_apply_self E v,
    D.hessian_apply (trivial I M ℝ) _ hd hY, trivial_apply, htr, he.mvfderiv_eq,
    mvfderiv_fun_add hl.1 hr.1, add_apply, hl.2, hr.2, hc,
    D.hessian_apply cov s hds hY, D.hessian_apply cov' t hdt hY,
    map_sub, LinearMap.sub_apply, map_sub]
  dsimp only [Y]
  abel

variable [∀ y : M, PseudoInnerProductSpace ℝ (TangentSpace I y)]

/-- The rough Laplacian of a parallel pairing for an arbitrary tangent connection.
The first derivative cross term is a contraction in the base metric. -/
lemma roughLaplacian_pairing :
    D.roughLaplacian (trivial I M ℝ) (fun y ↦ B y (s y) (t y)) x =
      B x (D.roughLaplacian cov s x) (t x) + B x (s x) (D.roughLaplacian cov' t x) +
        2 * metricContraction ((B x).compl₁₂ (cov s x).toLinearMap (cov' t x).toLinearMap) := by
  let A := (B x).compl₁₂ (cov s x).toLinearMap (cov' t x).toLinearMap
  have h : (D.hessian (trivial I M ℝ) (fun y ↦ B y (s y) (t y)) x).toLinearMap₁₂ =
      (D.hessian cov s x).toLinearMap₁₂.compr₂ ((B x).flip (t x)) +
        (D.hessian cov' t x).toLinearMap₁₂.compr₂ (B x (s x)) + A + A.flip := by
    ext u v
    exact D.hessian_pairing cov cov' B hB hs ht hds hdt u v
  rw [roughLaplacian_apply, h, map_add, map_add, map_add, metricContraction_flip,
    ← map_metricContraction, ← map_metricContraction,
    add_assoc _ _ (metricContraction A), ← two_mul]
  rfl

end Pairing

/-- The Hessian product rule for functions on a manifold with an arbitrary connection. -/
lemma hessian_trivial_mul {f g : M → ℝ} (hf : CMDiffAt 2 f x) (hg : CMDiffAt 2 g x)
    (u v : TangentSpace I x) :
    D.hessian (trivial I M ℝ) (f * g) x u v =
      (D.hessian (trivial I M ℝ) f x u v : ℝ) * g x +
        f x * D.hessian (trivial I M ℝ) g x u v +
        mvfderiv I f x u * mvfderiv I g x v + mvfderiv I f x v * mvfderiv I g x u := by
  refine D.hessian_pairing (trivial I M ℝ) (trivial I M ℝ)
    (fun _ ↦ LinearMap.mul ℝ ℝ) (s := f) (t := g) ?_ ?_ ?_
    ((contMDiffAt_trivial (n := 1) hf).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_trivial (n := 1) hg).mdifferentiableAt one_ne_zero) u v
  · refine .of_forall fun y a b ha hb ↦ ?_
    have h₁ : MDifferentiableAt I 𝓘(ℝ) a y := (mdifferentiableAt_section I a).mp ha
    have h₂ : MDifferentiableAt I 𝓘(ℝ) b y := (mdifferentiableAt_section I b).mp hb
    refine ⟨h₁.smul h₂, fun w ↦ ?_⟩
    suffices mvfderiv I (a * b) y w =
        mvfderiv I a y w * b y + a y * mvfderiv I b y w from this
    rw [mvfderiv_mul h₁ h₂, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  · filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf] with y hy
    exact (mdifferentiableAt_section I _).mpr (hy.mdifferentiableAt two_ne_zero)
  · filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hg] with y hy
    exact (mdifferentiableAt_section I _).mpr (hy.mdifferentiableAt two_ne_zero)

section ParallelPairing

variable [T2Space M] [∀ y : M, PseudoInnerProductSpace ℝ (TangentSpace I y)]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  [ContMDiffVectorBundle 1 F V I] [ContMDiffVectorBundle 1 G W I]
  [ContMDiffVectorBundle 2 F V I] [ContMDiffVectorBundle 2 G W I]
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative cov' 1]

/-- A parallel section of the iterated Hom bundle gives the pairing rule for the rough
Laplacian. The pairing may be degenerate and its arguments may live in different bundles. -/
lemma roughLaplacian_pairing_of_parallel {B : Π y, V y →L[ℝ] W y →L[ℝ] ℝ}
    (hB : ∀ᶠ z in 𝓝 x, MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] G →L[ℝ] ℝ)
      (E := fun y ↦ V y →L[ℝ] W y →L[ℝ] ℝ) y (B y)) z)
    (hp : ∀ᶠ y in 𝓝 x, cov.homBundle (cov'.homBundle (trivial I M ℝ)) B y = 0)
    (hs : CMDiffAt 2 (T% s) x) (ht : CMDiffAt 2 (T% t) x) :
    D.roughLaplacian (trivial I M ℝ) (fun y ↦ B y (s y) (t y)) x =
      B x (D.roughLaplacian cov s x) (t x) + B x (s x) (D.roughLaplacian cov' t x) +
        2 * metricContraction
          ((B x).toLinearMap₁₂.compl₁₂ (cov s x).toLinearMap (cov' t x).toLinearMap) := by
  refine D.roughLaplacian_pairing cov cov' (fun y ↦ (B y).toLinearMap₁₂) ?_
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hs).mono fun _ hy ↦
      hy.mdifferentiableAt two_ne_zero)
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp ht).mono fun _ hy ↦
      hy.mdifferentiableAt two_ne_zero)
    (cov.mdifferentiableAt_covariantDerivative hs)
    (cov'.mdifferentiableAt_covariantDerivative ht)
  have (y : M) : ContinuousAdd (W y →L[ℝ] ℝ) := inferInstance
  have (y : M) : AddCommGroup (V y →L[ℝ] W y →L[ℝ] ℝ) := inferInstance
  filter_upwards [hp, hB] with y hpy hd
  intro a b ha hb
  have hab : MDifferentiableAt I (I.prod 𝓘(ℝ)) (fun z ↦ TotalSpace.mk' ℝ
      (E := Bundle.Trivial M ℝ) z (B z (a z) (b z))) y :=
    (hd.clm_bundle_apply ha).clm_bundle_apply hb
  refine ⟨((mdifferentiableAt_totalSpace ..).mp hab).2, fun u ↦ ?_⟩
  have h := cov.homBundle_homBundle_apply cov' (trivial I M ℝ) hd ha hb u
  rw [hpy, zero_apply, zero_apply, zero_apply, trivial_apply, sub_sub] at h
  exact sub_eq_zero.mp h.symm

end ParallelPairing

section Metric

variable [∀ y : M, PseudoInnerProductSpace ℝ (TangentSpace I y)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [FiniteDimensional ℝ F] [∀ y, PseudoInnerProductSpace ℝ (V y)]
  [ContMDiffVectorBundle 1 F V I] [IsContMDiffPseudoRiemannianBundle I 1 F V]
  {cov} {r : Π y, V y}

/-- With a metric connection, the rough Laplacian differentiates the fibre pairing twice.
The cross term keeps all signature signs. -/
lemma IsPseudoMetricCompatible.laplacian_pseudoInner (hm : cov.IsPseudoMetricCompatible)
    (hs : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y) (hr : ∀ᶠ y in 𝓝 x, MDiffAt (T% r) y)
    (hds : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun y ↦ TangentSpace I y →L[ℝ] V y) y (cov s y)) x)
    (hdr : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun y ↦ TangentSpace I y →L[ℝ] V y) y (cov r y)) x) :
    laplacian I (fun y ↦ pseudoInner ℝ (s y) (r y)) x =
      pseudoInner ℝ ((pseudoLeviCivitaConnection I M).roughLaplacian cov s x) (r x) +
        pseudoInner ℝ (s x) ((pseudoLeviCivitaConnection I M).roughLaplacian cov r x) +
        2 * metricContraction (metricForm.compl₁₂ (cov s x).toLinearMap (cov r x).toLinearMap) := by
  have hB : ∀ᶠ y in 𝓝 x, ∀ (a b : Π z, V z), MDiffAt (T% a) y → MDiffAt (T% b) y →
      MDiffAt (fun z ↦ pseudoInner ℝ (a z) (b z)) y ∧
        ∀ u : TangentSpace I y, mvfderiv I (fun z ↦ pseudoInner ℝ (a z) (b z)) y u =
          pseudoInner ℝ (cov a y u) (b y) + pseudoInner ℝ (a y) (cov b y u) :=
    .of_forall fun _ _ _ ha hb ↦ ⟨ha.pseudoInner_bundle hb,
      fun u ↦ hm.mvfderiv_inner_eq (fun _ ↦ u) ha hb⟩
  have hd := mdifferentiableAt_mvfderiv_pairing cov cov (fun _ ↦ metricForm) hB hs hr hds hdr
  refine ((isPseudoMetricCompatible_pseudoLeviCivitaConnection I
    ).roughLaplacian_trivial_of_mdiff hd).symm.trans ?_
  exact (pseudoLeviCivitaConnection I M).roughLaplacian_pairing cov cov (fun _ ↦ metricForm)
    hB hs hr hds hdr

/-- Bochner's identity for a section of a metric bundle. Neither metric needs to be positive. -/
lemma IsPseudoMetricCompatible.bochner_section [T2Space M] [ContMDiffVectorBundle 2 F V I]
    [ContMDiffCovariantDerivative cov 1]
    (hm : cov.IsPseudoMetricCompatible) (hs : CMDiffAt 2 (T% s) x) :
    2⁻¹ * laplacian I (fun y ↦ pseudoInner ℝ (s y) (s y)) x =
      pseudoInner ℝ ((pseudoLeviCivitaConnection I M).roughLaplacian cov s x) (s x) +
        metricContraction (metricForm.compl₁₂ (cov s x).toLinearMap (cov s x).toLinearMap) := by
  have hd := cov.mdifferentiableAt_covariantDerivative hs
  have he : ∀ᶠ y in 𝓝 x, MDiffAt (T% s) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hs).mono fun _ hy ↦
      hy.mdifferentiableAt two_ne_zero
  rw [hm.laplacian_pseudoInner he he hd hd,
    real_pseudoInner_comm (s x)]
  ring

end Metric

end CovariantDerivative
