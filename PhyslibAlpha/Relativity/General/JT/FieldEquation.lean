/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric.Hessian
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.TraceReversal
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.LocalIsometry
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.LocalDiffeomorph

/-!
# The dilaton equation of JT gravity

Varying the JT action with respect to the metric gives the dilaton equation
`(g ∇² - ∇∇ + Λ g) φ = κ T` ([CK], (4.59)–(4.60)), with `κ = 8πG` and `Λ = 1` in
units of the de Sitter radius.

## i. Overview

This file defines its operator `(□φ + Λφ) g - Hess φ` for any
connection on any manifold, from the Laplacian and the Hessian, with no metric assumed of the
connection. For a metric connection `□φ` is the metric trace of `Hess φ`, so trace reversal
(`PseudoInnerProductSpace.add_smul_pseudoInnerSL_sub_eq_iff`) solves the equation for the Hessian
(`dilatonOperator_eq_iff`): in dimension two, `Hess φ = (tr_g (κ T) - Λφ) g - κ T`.

The vacuum solutions are the restricted linear functions on quadrics: on a preconnected open subset
of an isometric quadric `⟪ι, ι⟫ = c` of dimension `n`, with `Λ = (n - 1) / c`, a function solves the
vacuum equation exactly when it is `⟪Z, ι⟫` for a unique `Z` ([CK], (4.62);
`IsQuadricImmersion.exists_eq_inner_of_hessian_eq`). On `dS₂` (`n = 2`, `c = 1`, `Λ = 1`) these are
the vacuum dilatons `φ = η (Y, X)`.

Solutions are classical: `IsSolutionOn` asks for `C²` regularity at each point, so that the Hessian
is not a junk value. The dilaton equation is the JT field equation of the metric when the connection
is Levi-Civita; every theorem below about solutions on quadrics or under isometries takes
`hcov : cov.IsPseudoLeviCivitaConnection`, as does every theorem of
`PseudoRiemannian/JT/Components.lean` and `PseudoRiemannian/JT/Dilaton.lean` that names a
connection. JT gravity is not Einstein's equation: in dimension two the Einstein tensor vanishes for
every metric connection (`IsPseudoMetricCompatible.einsteinTensor_eq_zero_of_finrank_eq_two`), so
`PseudoRiemannian.SatisfiesEinstein` reduces to `Λ g = κ T` and carries no JT content.

* `PseudoRiemannian.JT.dilatonOperator cov Λ φ`: `(□φ + Λφ) g - Hess φ`.
* `PseudoRiemannian.JT.IsSolutionOn cov Λ κ T U φ`: `φ` is `C²` on `U` and solves the dilaton
  equation with source `κ T` there.

## ii. Key results

* `dilatonOperator_eq_iff`, `dilatonOperator_eq_iff_of_finrank_eq_two`: the equation in terms of
  the Hessian.
* `IsSolutionOn.hessian_eq`: a solution in dimension two has `Hess φ = (tr_g (κ T) - Λφ) g - κ T`.
* `dilatonOperator_sub`, `IsSolutionOn.sub`: the operator is linear.
* `isSolutionOn_zero_iff_exists_inner`, `isSolutionOn_zero_iff_existsUnique_inner`: the vacuum
  solutions on a preconnected open subset of a quadric are the restricted linear functions.
* `IsSolutionOn.eqOn_of_eqOn`: solutions with the same source agreeing on an open set agree.
* `dilatonOperator_congr`, `isSolutionOn_congr`: the equation is local.
* `dilatonOperator_comp_of_isometry`, `isSolutionOn_zero_comp_iff`: the dilaton operator is natural
  under local isometries, so isometric partial diffeomorphisms transport vacuum solutions.

## iii. Table of contents

- A. The dilaton equation of JT gravity
- B. Vacuum solutions on quadrics
- C. Locality and isometric partial diffeomorphisms

## iv. References

* [CK] W. Cui, D. K. Kolchmeyer, *A de Sitter anti-scrambling algebra*, arXiv:2607.13665, §4.3.
-/

/-!
## A. The dilaton equation of JT gravity
-/

open Bundle PseudoRiemannian PseudoInnerProductSpace CovariantDerivative Module
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.JT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

@[expose] public section

/-- The _dilaton operator_ `(□φ + Λφ) g - Hess φ` of JT gravity ([CK], (4.60)), for any connection:
`□` is the Laplacian of `cov` (the d'Alembertian in Lorentzian signature) and `Hess` its covariant
Hessian. -/
noncomputable def dilatonOperator (Λ : ℝ) (φ : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((cov.divergence (gradient I φ) x + Λ * φ x) • PseudoInnerProductSpace.pseudoInnerSL :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) - cov.hessian (trivial I M ℝ) φ x

/-- A _classical solution_ on `U` of the dilaton equation `(□φ + Λφ) g - Hess φ = κ T`: `φ` is
`C²` at every point of `U` and satisfies the equation there. -/
def IsSolutionOn (Λ κ : ℝ) (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (U : Set M) (φ : M → ℝ) : Prop :=
  ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 φ x ∧ dilatonOperator cov Λ φ x = κ • T x

end

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] {cov}

public section

/-- The dilaton equation in terms of the Hessian, away from dimension one: for a metric
connection, `(□φ + Λφ) g - Hess φ = S` exactly when `Hess φ = ((tr_g S - Λφ) / (n - 1)) g - S`,
since `□φ = tr_g Hess φ` (`IsPseudoMetricCompatible.divergence_gradient_eq_trace_hessian`)
and trace reversal
is invertible (`PseudoInnerProductSpace.add_smul_pseudoInnerSL_sub_eq_iff`). -/
lemma dilatonOperator_eq_iff (hcov : cov.IsPseudoMetricCompatible) (hn : finrank ℝ E ≠ 1) {Λ : ℝ}
    {φ : M → ℝ} {x : M} (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x)
    {S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} :
    dilatonOperator cov Λ φ x = S ↔ cov.hessian (trivial I M ℝ) φ x =
      (((metricTrace S - Λ * φ x) / (finrank ℝ E - 1)) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) - S := by
  rw [dilatonOperator, hcov.divergence_gradient_eq_trace_hessian hφ]
  exact add_smul_pseudoInnerSL_sub_eq_iff (show finrank ℝ (TangentSpace I x) ≠ 1 from hn)

/-- The dilaton equation in dimension two: `Hess φ = (tr_g S - Λφ) g - S`. -/
lemma dilatonOperator_eq_iff_of_finrank_eq_two (hcov : cov.IsPseudoMetricCompatible)
    (hn : finrank ℝ E = 2) {Λ : ℝ} {φ : M → ℝ} {x : M} (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x)
    {S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} :
    dilatonOperator cov Λ φ x = S ↔ cov.hessian (trivial I M ℝ) φ x =
      ((metricTrace S - Λ * φ x) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) - S := by
  rw [dilatonOperator, hcov.divergence_gradient_eq_trace_hessian hφ]
  exact add_smul_pseudoInnerSL_sub_eq_iff_of_finrank_eq_two
    (show finrank ℝ (TangentSpace I x) = 2 from hn)

/-- The Hessian of a solution in dimension two is `(tr_g (κ T) - Λφ) g - κ T`. -/
lemma IsSolutionOn.hessian_eq {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {U : Set M} {φ : M → ℝ}
    (h : IsSolutionOn cov Λ κ T U φ) (hcov : cov.IsPseudoMetricCompatible) (hn : finrank ℝ E = 2)
    {x : M} (hx : x ∈ U) :
    cov.hessian (trivial I M ℝ) φ x =
      ((metricTrace (κ • T x) - Λ * φ x) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) - κ • T x :=
  (dilatonOperator_eq_iff_of_finrank_eq_two hcov hn (h x hx).1).mp (h x hx).2

/-- The dilaton operator is linear on `C²` germs. -/
lemma dilatonOperator_sub {Λ : ℝ} {φ ψ : M → ℝ} {x : M} (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (hψ : ContMDiffAt I 𝓘(ℝ) 2 ψ x) :
    dilatonOperator cov Λ (φ - ψ) x = dilatonOperator cov Λ φ x - dilatonOperator cov Λ ψ x := by
  rw [dilatonOperator, dilatonOperator, dilatonOperator, cov.divergence_gradient_sub hφ hψ,
    cov.hessian_trivial_sub hφ hψ]
  ext u v
  simp only [sub_apply, smul_apply, smul_eq_mul, Pi.sub_apply, smul_eq_mul]
  ring

/-- The dilaton operator is additive on `C²` germs. -/
lemma dilatonOperator_add {Λ : ℝ} {φ ψ : M → ℝ} {x : M} (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (hψ : ContMDiffAt I 𝓘(ℝ) 2 ψ x) :
    dilatonOperator cov Λ (φ + ψ) x = dilatonOperator cov Λ φ x + dilatonOperator cov Λ ψ x := by
  rw [dilatonOperator, dilatonOperator, dilatonOperator, cov.divergence_gradient_add hφ hψ,
    cov.hessian_trivial_add hφ hψ]
  ext u v
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Pi.add_apply]
  ring

/-- Homogeneity of the dilaton operator on twice differentiable germs. -/
lemma dilatonOperator_const_smul {Λ : ℝ} {φ : M → ℝ} {x : M}
    (c : ℝ) (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) :
    dilatonOperator cov Λ (c • φ) x = c • dilatonOperator cov Λ φ x := by
  rw [dilatonOperator, dilatonOperator, cov.divergence_gradient_const_smul c hφ,
    cov.hessian_trivial_const_smul c hφ]
  ext u v
  simp only [sub_apply, smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Superposition**: solutions with sources `T₁` and `T₂` add to a solution with source
`T₁ + T₂` (the dilaton equation is linear). -/
lemma IsSolutionOn.add {Λ κ : ℝ}
    {T₁ T₂ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {U : Set M}
    {φ ψ : M → ℝ} (hφ : IsSolutionOn cov Λ κ T₁ U φ) (hψ : IsSolutionOn cov Λ κ T₂ U ψ) :
    IsSolutionOn cov Λ κ (T₁ + T₂) U (φ + ψ) := fun x hx ↦
  ⟨(hφ x hx).1.add (hψ x hx).1, by
    rw [dilatonOperator_add (hφ x hx).1 (hψ x hx).1, (hφ x hx).2, (hψ x hx).2]
    ext u v
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply]
    ring⟩

/-- The difference of two solutions with the same source solves the vacuum equation. -/
lemma IsSolutionOn.sub {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {U : Set M} {φ ψ : M → ℝ}
    (hφ : IsSolutionOn cov Λ κ T U φ) (hψ : IsSolutionOn cov Λ κ T U ψ) :
    IsSolutionOn cov Λ κ 0 U (φ - ψ) := fun x hx ↦
  ⟨(hφ x hx).1.sub (hψ x hx).1, by
    rw [dilatonOperator_sub (hφ x hx).1 (hψ x hx).1, (hφ x hx).2, (hψ x hx).2]
    ext u v
    simp⟩

end

/-!
## B. Vacuum solutions on quadrics
-/

section Quadric

attribute [local instance] tangentPseudoInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯} {n : ℕ∞ω} {c : ℝ}

public section

/-- Vacuum solutions on a quadric are restricted linear functions ([CK], (4.62)):
on a preconnected open subset `U` of an isometric quadric `⟪ι, ι⟫ = c` of dimension `n ≠ 1`, with
`Λ = (n - 1) / c`, the classical solutions of the vacuum equation are the `C²` functions equal to
`⟪Z, ι⟫` on `U`. The equation says `Hess φ = -(φ / c) g` (trace reversal), whose solutions
are characterized by `IsQuadricImmersion.exists_eq_inner_of_hessian_eq`. -/
lemma isSolutionOn_zero_iff_exists_inner (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) (hcov : cov.IsPseudoLeviCivitaConnection)
    (hn : finrank ℝ E ≠ 1)
    {κ : ℝ} {U : Set M} (hU : IsOpen U) (hU' : IsPreconnected U) {φ : M → ℝ} :
    IsSolutionOn cov ((finrank ℝ E - 1) / c) κ 0 U φ ↔
      (∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 φ x) ∧ ∃ Z : W, ∀ x ∈ U, φ x = pseudoInner ℝ Z (ι x) := by
  have hn' : (finrank ℝ E : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  -- the vacuum equation is `Hess φ = -(φ / c) g`
  have key (x : M) (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) :
      dilatonOperator cov ((finrank ℝ E - 1) / c) φ x = κ • (0 : Π x : M,
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x ↔
        cov.hessian (trivial I M ℝ) φ x = (-(φ x / c)) • PseudoInnerProductSpace.pseudoInnerSL := by
    have h0 : κ • (0 : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x = 0 := by
      ext u v
      simp
    rw [h0, dilatonOperator, hcov.isPseudoMetricCompatible.divergence_gradient_eq_trace_hessian hφ]
    refine (add_smul_pseudoInnerSL_sub_eq_zero_iff
      (show finrank ℝ (TangentSpace I x) ≠ 1 from hn)).trans ?_
    refine Eq.congr_right ?_
    congr 1
    change -((finrank ℝ E - 1) / c * φ x / (finrank ℝ E - 1)) = _
    field_simp
  constructor
  · intro hsol
    exact ⟨fun x hx ↦ (hsol x hx).1, h.exists_eq_inner_of_hessian_eq hι hcov hU hU'
      (fun x hx ↦ (hsol x hx).1) fun x hx ↦ (key x (hsol x hx).1).mp (hsol x hx).2⟩
  · rintro ⟨hφ, Z, hZ⟩ x hx
    refine ⟨hφ x hx, (key x (hφ x hx)).mpr ?_⟩
    have hloc : φ =ᶠ[𝓝 x] fun y ↦ pseudoInner ℝ Z (ι y) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hZ
    rw [cov.hessian_trivial_congr_of_eventuallyEq (hφ x hx) hloc,
      h.hessian_inner_const hι hcov Z x, hZ x hx]

/-- A vacuum solution on a nonempty preconnected open subset of a quadric is `⟪Z, ι⟫` for a
unique `Z` (`isSolutionOn_zero_iff_exists_inner`, `IsQuadricImmersion.eq_of_inner_eq_inner`).
-/
lemma isSolutionOn_zero_iff_existsUnique_inner (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c) (hcov : cov.IsPseudoLeviCivitaConnection)
    (hn : finrank ℝ E ≠ 1)
    {κ : ℝ} {U : Set M} (hU : IsOpen U) (hU' : IsPreconnected U) (hne : U.Nonempty)
    {φ : M → ℝ} :
    IsSolutionOn cov ((finrank ℝ E - 1) / c) κ 0 U φ ↔
      (∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 φ x) ∧ ∃! Z : W, ∀ x ∈ U, φ x = pseudoInner ℝ Z (ι x) := by
  rw [isSolutionOn_zero_iff_exists_inner hι h hcov hn hU hU']
  refine and_congr_right fun _ ↦ ⟨fun ⟨Z, hZ⟩ ↦ ⟨Z, hZ, fun Z' hZ' ↦
    h.eq_of_inner_eq_inner hU hne fun x hx ↦ (hZ' x hx).symm.trans (hZ x hx)⟩,
    fun h ↦ h.exists⟩

/-- Uniqueness: on a preconnected open subset `U` of a quadric, two solutions with the same
source that agree on a nonempty open subset of `U` agree on `U`: their difference is a vacuum
solution `⟪Z, ι⟫` (`isSolutionOn_zero_iff_exists_inner`) vanishing on an open set, so `Z = 0`
(`IsQuadricImmersion.eq_of_inner_eq_inner`). -/
lemma IsSolutionOn.eqOn_of_eqOn (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) (hn : finrank ℝ E ≠ 1) {κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {U V : Set M}
    (hU : IsOpen U) (hU' : IsPreconnected U) (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U)
    {φ ψ : M → ℝ} (hφ : IsSolutionOn cov ((finrank ℝ E - 1) / c) κ T U φ)
    (hψ : IsSolutionOn cov ((finrank ℝ E - 1) / c) κ T U ψ) (heq : Set.EqOn φ ψ V) :
    Set.EqOn φ ψ U := by
  obtain ⟨-, Z, hZ⟩ := (isSolutionOn_zero_iff_exists_inner (W := W) hι h hcov hn hU hU').mp
    (hφ.sub hψ)
  have hZ0 : Z = 0 := h.eq_of_inner_eq_inner hV hVne fun x hx ↦ by
    rw [← hZ x (hVU hx), Pi.sub_apply, heq hx, sub_self, pseudoInner_zero_left]
  intro x hx
  have := hZ x hx
  rw [hZ0, pseudoInner_zero_left, Pi.sub_apply, sub_eq_zero] at this
  exact this

end

end Quadric

/-!
## C. Locality and isometric partial diffeomorphisms
-/

section Transport

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
  {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)} {n : ℕ∞ω}

public section

/-- The dilaton operator is local: for any connection it depends only on the germ of a
`C²` function. -/
lemma dilatonOperator_congr {Λ : ℝ} {φ ψ : M → ℝ} {x : M}
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (h : φ =ᶠ[𝓝 x] ψ) :
    dilatonOperator cov Λ φ x = dilatonOperator cov Λ ψ x := by
  have hψ : ContMDiffAt I 𝓘(ℝ) 2 ψ x := hφ.congr_of_eventuallyEq h.symm
  have hg : gradient I φ =ᶠ[𝓝 x] gradient I ψ := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact congrArg (sharpL (TangentSpace I y)) hy.mvfderiv_eq
  rw [dilatonOperator, dilatonOperator, cov.divergence_congr_of_eventuallyEq
    hφ.mdifferentiableAt_gradient hψ.mdifferentiableAt_gradient hg,
    cov.hessian_trivial_congr_of_eventuallyEq hφ h, h.eq_of_nhds]

/-- Solutions are local: on an open set, functions that agree there solve the dilaton equation
together. -/
lemma isSolutionOn_congr {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {U : Set M} (hU : IsOpen U)
    {φ ψ : M → ℝ} (h : Set.EqOn φ ψ U) :
    IsSolutionOn cov Λ κ T U φ ↔ IsSolutionOn cov Λ κ T U ψ := by
  have hev (x : M) (hx : x ∈ U) : φ =ᶠ[𝓝 x] ψ := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h
  refine ⟨fun hφ x hx ↦ ⟨(hφ x hx).1.congr_of_eventuallyEq (hev x hx).symm, ?_⟩,
    fun hψ x hx ↦ ⟨(hψ x hx).1.congr_of_eventuallyEq (hev x hx), ?_⟩⟩
  · rw [← dilatonOperator_congr (cov := cov) (hφ x hx).1 (hev x hx), (hφ x hx).2]
  · rw [dilatonOperator_congr (cov := cov)
      ((hψ x hx).1.congr_of_eventuallyEq (hev x hx)) (hev x hx),
      (hψ x hx).2]

/-- The dilaton operator is natural under local isometries: for a `C²` local isometry `f` at `x`,
`D(ψ ∘ f)(a, b) = D ψ (df a, df b)` with `D = (□ + Λ) g - Hess`
(`IsPseudoLeviCivitaConnection.divergence_gradient_comp_of_isometry`,
`hessian_comp_of_isometry`). -/
lemma dilatonOperator_comp_of_isometry (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) {f : M → N} {x : M}
    (hf : IsLocalIsometryAt I J n f x) (hn : 2 ≤ n)
    {Λ : ℝ} {ψ : N → ℝ} (hψ : ContMDiffAt J 𝓘(ℝ) 2 ψ (f x)) (a b : TangentSpace I x) :
    dilatonOperator cov Λ (ψ ∘ f) x a b =
      dilatonOperator covN Λ ψ (f x) (mfderiv I J f x a) (mfderiv I J f x b) := by
  simp only [dilatonOperator, sub_apply, smul_apply, smul_eq_mul]
  rw [hcov.divergence_gradient_comp_of_isometry hcovN hf hn hψ,
    hcov.hessian_comp_of_isometry hcovN hf hn hψ, Function.comp_apply,
    PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 :=
      ℝ), PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ),
    hf.isIsometricAt _ _]

/-- Vacuum solutions are transported by isometric partial diffeomorphisms: for a `C^n` partial
diffeomorphism `Ψ`, `2 ≤ n`, whose differential preserves the metric on its source, and `V` in
the source, `ψ ∘ Ψ` solves the vacuum dilaton equation on `V` exactly when `ψ` solves it on
`Ψ '' V`. -/
lemma isSolutionOn_zero_comp_iff (hcov : cov.IsPseudoLeviCivitaConnection)
    (hcovN : covN.IsPseudoLeviCivitaConnection) {Ψ : PartialDiffeomorph I J M N n} (hn : 2 ≤ n)
    (hΨ : ∀ y ∈ Ψ.source, IsIsometricAt I J Ψ y)
    {V : Set M} (hV : V ⊆ Ψ.source) {Λ κ : ℝ} {ψ : N → ℝ} :
    IsSolutionOn cov Λ κ 0 V (ψ ∘ Ψ) ↔ IsSolutionOn covN Λ κ 0 (Ψ '' V) ψ := by
  have hiso (x : M) (hx : x ∈ Ψ.source) : IsLocalIsometryAt I J n Ψ x :=
    Ψ.isLocalIsometryAt (lt_of_lt_of_le (by norm_num) hn).ne' hΨ hx
  -- `C²` transports both ways
  have hC2 (x : M) (hx : x ∈ Ψ.source) :
      ContMDiffAt I 𝓘(ℝ) 2 (ψ ∘ Ψ) x ↔ ContMDiffAt J 𝓘(ℝ) 2 ψ (Ψ x) :=
    Ψ.contMDiffAt_comp_iff hx hn
  -- the vacuum equation transports both ways
  have hzero (x : M) (hx : x ∈ Ψ.source) (h2 : ContMDiffAt J 𝓘(ℝ) 2 ψ (Ψ x)) :
      dilatonOperator cov Λ (ψ ∘ Ψ) x = κ • (0 : Π x : M,
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x ↔
        dilatonOperator covN Λ ψ (Ψ x) = κ • (0 : Π y : N,
          TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (Ψ x) := by
    have hs : Function.Surjective (mfderiv I J Ψ x) := (hiso x hx).isInvertible_mfderiv.surjective
    simp only [Pi.zero_apply]
    constructor
    · intro h
      ext u w
      obtain ⟨a, rfl⟩ := hs u
      obtain ⟨b, rfl⟩ := hs w
      rw [← dilatonOperator_comp_of_isometry hcov hcovN (hiso x hx) hn h2, h]
      rfl
    · intro h
      ext a b
      rw [dilatonOperator_comp_of_isometry hcov hcovN (hiso x hx) hn h2, h]
      rfl
  constructor
  · rintro hsol _ ⟨x, hx, rfl⟩
    have h2 := (hC2 x (hV hx)).mp (hsol x hx).1
    exact ⟨h2, (hzero x (hV hx) h2).mp (hsol x hx).2⟩
  · intro hsol x hx
    have h2 := (hsol (Ψ x) ⟨x, hx, rfl⟩).1
    exact ⟨(hC2 x (hV hx)).mpr h2, (hzero x (hV hx) h2).mpr (hsol (Ψ x) ⟨x, hx, rfl⟩).2⟩

end

end Transport

end PseudoRiemannian.JT
