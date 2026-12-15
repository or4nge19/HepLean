/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Analytic.PolynomialOnLines
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Split

/-!
# Analyticity of alternating precomposition is a polynomial lift

`ContinuousAlternatingMap.compContinuousLinearMapCLM` is a homogeneous polynomial of degree
`card ι` in the precomposed operator, and it is `C^n` for every `n ≤ ∞` with no hypothesis
(`ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM`).

## i. Overview

This file shows that it is `C^ω`
if and only if it is the diagonal of a continuous `card ι`-linear map with values in the
alternating operators, a *polynomial lift*. On every line through `A₀`, multilinearity expands
`θ ∘ (A₀ + t • A)` as a polynomial in `t` whose top coefficient is the family itself, so
analyticity at a single operator identifies the family with the diagonal of the degree-`card ι`
term of its power series. No completeness, finite dimension or characteristic hypothesis is used.

A complement of the alternating maps in the multilinear maps gives a lift, and so does a continuous
linear section of the alternatization. When `(card ι)!` vanishes in `𝕜` these hypotheses differ,
since the alternating maps then lie in the kernel of the alternatization; at two slots each is
equivalent to a lift natural on its side. An algebraic lift always exists, so the question is only
whether one can be chosen bounded: this is the membership of one element of a Banach space in the
sum of two closed subspaces, and it passes to bounded retracts of the source and of the target.

Bourbaki, *Variétés* 7.8, records as open whether the functor α_d of 7.8.1 can be defined with no
restriction on the field or the rank. In general it cannot: over a complete ultrametric field of
characteristic `2` that is not spherically complete, McCarthy constructs spaces on which
alternating precomposition is analytic at no operator (not formalised here). The sufficient
conditions proved in this library, `(card ι)! ≠ 0`, a finite-dimensional source, and a bounded
unconditional basis on either side with a complete ultrametric value space
(`ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_of_unconditionalBasis_target`), are
not necessary: over `K⸨X⸩` the first fails and precomposition is still analytic
(`contDiff_omega_compContinuousLinearMapCLM_laurentSeries`).

* `ContinuousMultilinearMap.alternatizationCLM`: the undivided alternatization, as a continuous
  linear map.
* `ContinuousAlternatingMap.liftOfSection`, `ContinuousAlternatingMap.liftOfProjection`: the lifts
  built from a section of the alternatization and from a bounded projection onto the alternating
  maps.
* `ContinuousAlternatingMap.PrecompCandidate`: the space of candidate lifts.

## ii. Key results

* `ContinuousAlternatingMap.compContinuousLinearMapCLM_add_smul`: the polynomial identity on a
  line.
* `ContinuousAlternatingMap.analyticAt_compContinuousLinearMapCLM_iff`: the characterisation at
  one operator.
* `ContinuousAlternatingMap.contDiff_omega_compContinuousLinearMapCLM_iff`: the global form.
* `ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_iff`: `C^n` iff `n ≤ ∞` or the lift
  exists, with no hypothesis on the field or the spaces.
* `ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_of_section`: a section of the
  alternatization suffices, with no complement and nothing divided.
* `ContinuousAlternatingMap.contDiff_omega_compContinuousLinearMapCLM_iff_exists_extension`,
  `ContinuousAlternatingMap.contDiff_omega_compContinuousLinearMapCLM_iff_ambient_mem_sup`: the `ω`
  question as one bounded-extension problem, and as membership in the sum of two closed subspaces.
* `ContinuousAlternatingMap.contDiff_omega_compContinuousLinearMapCLM_of_retract`,
  `ContinuousAlternatingMap.contDiff_omega_compContinuousLinearMapCLM_of_retract_target`: heredity
  under bounded retracts of the source and of the target.
* `ContinuousAlternatingMap.exists_multilinearMap_compContinuousLinearMapCLM`: the algebraic lift,
  with no hypothesis.
* `ContinuousAlternatingMap.exists_swap_natural_lift_iff_exists_alternatization_section`,
  `ContinuousAlternatingMap.exists_target_natural_lift_iff_exists_projection`: at two slots, each
  sufficient condition is exactly a lift natural on its side.

## iii. Table of contents

- A. Analyticity of alternating precomposition is a polynomial lift
- B. A section of the alternatization is another route to the lift
- C. The `ω` question as one bounded-extension problem
- D. The algebraic lift, at every arity and in every characteristic
- E. Two slots: the two hypotheses are the two natural lifts

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 7.8.
-/

/-!
## A. Analyticity of alternating precomposition is a polynomial lift
-/

@[expose] public section

open Finset
open scoped ContDiff

namespace ContinuousAlternatingMap

section Homogeneity

variable {R M M' N ι : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [ContinuousConstSMul R M]
  [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul R N]
  [DecidableEq ι] [Fintype ι]

/-- The `s`-th component of a splitting is homogeneous of degree `s` in the second half. -/
lemma splitProj_smul_right_apply (h v : M' →L[R] M) (a : R) (s : ℕ) (θ : M [⋀^ι]→L[R] N)
    (X : ι → M') :
    splitProj h (a • v) s θ X = a ^ s • splitProj h v s θ X := by
  rw [splitProj_apply, splitProj_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powersetCard] at hS
  rw [ContinuousMultilinearMap.mixedComp_apply, ContinuousMultilinearMap.mixedComp_apply,
    show (fun j ↦ if j ∈ S then (a • v) (X j) else h (X j))
      = fun j ↦ (if j ∈ S then a else 1) • (if j ∈ S then v (X j) else h (X j)) from
      funext fun j ↦ by by_cases hj : j ∈ S <;> simp [hj],
    θ.toContinuousMultilinearMap.map_smul_univ, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const, hS.2]

end Homogeneity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Alternating precomposition is a polynomial of degree `card ι` on every line, with the
components of the splitting as coefficients and itself as the top one. -/
lemma compContinuousLinearMapCLM_add_smul [DecidableEq ι] (A₀ A : E →L[𝕜] F) (t : 𝕜) :
    (compContinuousLinearMapCLM (ι := ι) (A₀ + t • A) :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))
      = ∑ m ∈ Finset.range (Fintype.card ι + 1),
          t ^ m • splitProjL (ι := ι) (G := G) A₀ A m := by
  ext θ X
  have hsum := congrArg (fun ψ : E [⋀^ι]→L[𝕜] G ↦ ψ X) (sum_splitProj (N := G) A₀ (t • A) θ)
  simp only [ContinuousAlternatingMap.sum_apply, compContinuousLinearMap_apply] at hsum
  rw [show (compContinuousLinearMapCLM (ι := ι) (A₀ + t • A) θ) X = θ (⇑(A₀ + t • A) ∘ X) from rfl,
    ← hsum]
  simp only [_root_.sum_apply, _root_.smul_apply, splitProjL_apply,
    ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_congr rfl fun m _ ↦ splitProj_smul_right_apply A₀ A t m θ X

/-- `C^ω` forces a polynomial lift: analyticity at a single operator makes alternating
precomposition the diagonal of a continuous `card ι`-linear map into the alternating operators.
The multilinear map is the degree-`card ι` term of the power series at that operator. -/
lemma exists_continuousMultilinearMap_compContinuousLinearMapCLM {A₀ : E →L[𝕜] F}
    (h : AnalyticAt 𝕜 (fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))) A₀) :
    ∃ p : ContinuousMultilinearMap 𝕜 (fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)),
      ∀ f : E →L[𝕜] F,
        (compContinuousLinearMapCLM (ι := ι) f :
          (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) = p fun _ ↦ f := by
  classical
  obtain ⟨p, hp⟩ := h.exists_continuousMultilinearMap_diagonal
    (c := fun m A ↦ splitProjL (ι := ι) (G := G) A₀ A m)
    (fun A t ↦ compContinuousLinearMapCLM_add_smul A₀ A t) (Nat.lt_succ_self _)
  refine ⟨p, fun f ↦ ?_⟩
  rw [hp f]
  exact ContinuousLinearMap.ext fun θ ↦ (splitProj_card A₀ f θ).symm

/-- A polynomial lift makes alternating precomposition continuously polynomial at every operator:
it is a continuous multilinear map composed with the diagonal. -/
lemma cpolynomialAt_compContinuousLinearMapCLM_of_exists
    (h : ∃ p : ContinuousMultilinearMap 𝕜 (fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
        ((F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)),
        ∀ f : E →L[𝕜] F,
          (compContinuousLinearMapCLM (ι := ι) f :
            (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) = p fun _ ↦ f)
    (A₀ : E →L[𝕜] F) :
    CPolynomialAt 𝕜 (fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))) A₀ := by
  obtain ⟨p, hp⟩ := h
  rw [show (fun f : E →L[𝕜] F ↦ (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)))
      = ⇑p ∘ ⇑(ContinuousLinearMap.pi fun _ : Fin (Fintype.card ι) ↦
          ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)) from funext fun f ↦ by simpa using hp f]
  exact (ContinuousMultilinearMap.cpolynomialAt _).comp (ContinuousLinearMap.cpolynomialAt _ _)

/-- The `ω` characterisation, at one operator: alternating precomposition is analytic at some
operator iff it is the diagonal of a continuous `card ι`-linear map. -/
lemma analyticAt_compContinuousLinearMapCLM_iff (A₀ : E →L[𝕜] F) :
    AnalyticAt 𝕜 (fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))) A₀ ↔
      ∃ p : ContinuousMultilinearMap 𝕜 (fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
        ((F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)),
        ∀ f : E →L[𝕜] F,
          (compContinuousLinearMapCLM (ι := ι) f :
            (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) = p fun _ ↦ f :=
  ⟨exists_continuousMultilinearMap_compContinuousLinearMapCLM,
    fun h ↦ (cpolynomialAt_compContinuousLinearMapCLM_of_exists h A₀).analyticAt⟩

/-- Analytic at one operator, continuously polynomial at every operator. -/
lemma cpolynomialAt_compContinuousLinearMapCLM_of_analyticAt {A₀ : E →L[𝕜] F}
    (h : AnalyticAt 𝕜 (fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))) A₀) (A : E →L[𝕜] F) :
    CPolynomialAt 𝕜 (fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))) A :=
  cpolynomialAt_compContinuousLinearMapCLM_of_exists
    (exists_continuousMultilinearMap_compContinuousLinearMapCLM h) A

/-- The `ω` characterisation: alternating precomposition is `C^ω` iff it is the diagonal of a
continuous `card ι`-linear map into the alternating operators. -/
lemma contDiff_omega_compContinuousLinearMapCLM_iff :
    ContDiff 𝕜 ω (fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))) ↔
      ∃ p : ContinuousMultilinearMap 𝕜 (fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
        ((F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)),
        ∀ f : E →L[𝕜] F,
          (compContinuousLinearMapCLM (ι := ι) f :
            (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) = p fun _ ↦ f :=
  ⟨fun h ↦ exists_continuousMultilinearMap_compContinuousLinearMapCLM
      (h.contDiffAt (x := 0)).analyticAt,
    fun h ↦ contDiff_iff_contDiffAt.2 fun A ↦
      (cpolynomialAt_compContinuousLinearMapCLM_of_exists h A).contDiffAt⟩

/-- The exact condition at every order: alternating precomposition is `C^n` iff `n ≤ ∞` or it
is the diagonal of a continuous `card ι`-linear map into the alternating operators. The first
holds over every nontrivially normed field; the second is what `ω` costs. -/
lemma contDiff_compContinuousLinearMapCLM_iff {n : ℕ∞ω} :
    ContDiff 𝕜 n (fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))) ↔
      n ≤ ∞ ∨ ∃ p : ContinuousMultilinearMap 𝕜 (fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
        ((F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)),
        ∀ f : E →L[𝕜] F,
          (compContinuousLinearMapCLM (ι := ι) f :
            (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) = p fun _ ↦ f := by
  rcases eq_or_ne n ω with rfl | hn
  · simpa using contDiff_omega_compContinuousLinearMapCLM_iff
  · lift n to ℕ∞ using hn
    simpa using contDiff_compContinuousLinearMapCLM (n := n)

end ContinuousAlternatingMap

/-!
## B. A section of the alternatization is another route to the lift
-/

namespace ContinuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

variable (𝕜 ι E G) in
/-- The undivided alternatization `μ ↦ ∑ σ, sign σ • μ ∘ σ`: Mathlib's
`ContinuousMultilinearMap.alternatization`, an `AddMonoidHom` there, as a continuous linear map. -/
noncomputable def alternatizationCLM :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G →L[𝕜] (E [⋀^ι]→L[𝕜] G) :=
  ContinuousAlternatingMap.liftCLM
    (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
      (domDomCongrₗᵢ 𝕜 E G σ).toLinearIsometry.toContinuousLinearMap)
    fun μ v i j hv hij ↦ by
      have hd : ∀ σ : Equiv.Perm ι, domDomCongrₗᵢ 𝕜 E G σ μ v = μ (v ∘ σ) := fun _ ↦ rfl
      simpa only [_root_.sum_apply, _root_.smul_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, hd, alternatization_apply_apply] using
        (alternatization μ).map_eq_zero_of_eq v hv hij

@[simp] lemma alternatizationCLM_apply (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) :
    alternatizationCLM 𝕜 ι E G μ = alternatization μ := by
  ext v
  have hd : ∀ σ : Equiv.Perm ι, domDomCongrₗᵢ 𝕜 E G σ μ v = μ (v ∘ σ) := fun _ ↦ rfl
  simp only [alternatizationCLM, ContinuousAlternatingMap.liftCLM_apply, _root_.sum_apply,
    _root_.smul_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, hd, alternatization_apply_apply]

/-- Alternatizing an alternating map multiplies it by `(card ι)!`. When that scalar vanishes
in `𝕜` the alternating maps lie in the kernel of the alternatization. -/
lemma alternatizationCLM_toContinuousMultilinearMap (θ : E [⋀^ι]→L[𝕜] G) :
    alternatizationCLM 𝕜 ι E G θ.toContinuousMultilinearMap = (Fintype.card ι).factorial • θ := by
  ext v
  have h := congrArg (fun a : E [⋀^ι]→ₗ[𝕜] G ↦ a v)
    (AlternatingMap.coe_alternatization θ.toAlternatingMap)
  simpa [alternatization_apply_apply, MultilinearMap.alternatization_apply, Function.comp_def]
    using h

/-- When `(card ι)!` vanishes in `𝕜` the alternating maps lie in the kernel of the
alternatization, so a continuous linear section of the alternatization splits that kernel; it is
not a projection onto the alternating maps. -/
lemma alternatizationCLM_toContinuousMultilinearMap_eq_zero
    (h : ((Fintype.card ι).factorial : 𝕜) = 0) (θ : E [⋀^ι]→L[𝕜] G) :
    alternatizationCLM 𝕜 ι E G θ.toContinuousMultilinearMap = 0 := by
  rw [alternatizationCLM_toContinuousMultilinearMap, ← Nat.cast_smul_eq_nsmul 𝕜, h, zero_smul]

/-- Alternatization commutes with precomposing every slot by the same operator. -/
lemma alternatization_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] (μ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) (A : E' →L[𝕜] E) :
    alternatization (μ.compContinuousLinearMap fun _ ↦ A)
      = (alternatization μ).compContinuousLinearMap A := by
  ext v
  simp [alternatization_apply_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def]

end ContinuousMultilinearMap

namespace ContinuousAlternatingMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The lift built from a continuous linear section of the alternatization: alternatize the
mixed composite of the section. It is the polynomial lift, and it is natural in the source. -/
noncomputable def liftOfSection
    (s : (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G) :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ (E →L[𝕜] F))
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) :=
  (((ContinuousLinearMap.compL 𝕜 (F [⋀^ι]→L[𝕜] G)
        (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) (E [⋀^ι]→L[𝕜] G))
        (ContinuousMultilinearMap.alternatizationCLM 𝕜 ι E G)).comp
      ((ContinuousLinearMap.compL 𝕜 (F [⋀^ι]→L[𝕜] G)
        (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
        (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)).flip s)).compContinuousMultilinearMap
      (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
        𝕜 (fun _ : ι ↦ E) (fun _ : ι ↦ F) G)

/-- The lift of a section, evaluated: alternatize the composite of the section with the
operators. -/
lemma liftOfSection_apply
    (s : (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
    (g : ι → (E →L[𝕜] F)) (θ : F [⋀^ι]→L[𝕜] G) :
    liftOfSection (E := E) s g θ =
      ContinuousMultilinearMap.alternatization ((s θ).compContinuousLinearMap g) := by
  rw [← ContinuousMultilinearMap.alternatizationCLM_apply]
  rfl

/-- On the diagonal the lift of a section is precomposition. Alternatizing kills the failure
of the mixed composite to be alternating; on the diagonal the alternatization is carried through
the precomposition and cancels the section. Nothing divides, and no complement of the alternating
maps in the multilinear maps is assumed. -/
lemma liftOfSection_diag
    (s : (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
    (hs : ∀ θ : F [⋀^ι]→L[𝕜] G, ContinuousMultilinearMap.alternatization (s θ) = θ)
    (f : E →L[𝕜] F) :
    (compContinuousLinearMapCLM (ι := ι) f :
      (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) = liftOfSection s fun _ ↦ f := by
  ext θ v
  rw [liftOfSection_apply, ContinuousMultilinearMap.alternatization_compContinuousLinearMap, hs θ]
  rfl

/-- The lift of a section is natural in the source, for every operator and every arity. -/
lemma liftOfSection_natural
    (s : (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] (u : E' →L[𝕜] E)
    (g : ι → (E →L[𝕜] F)) (θ : F [⋀^ι]→L[𝕜] G) :
    liftOfSection (E := E') s (fun i ↦ (g i).comp u) θ =
      (liftOfSection (E := E) s g θ).compContinuousLinearMap u := by
  rw [liftOfSection_apply, liftOfSection_apply,
    ← ContinuousMultilinearMap.alternatization_compContinuousLinearMap]
  rfl

/-- A continuous linear section of the alternatization gives the polynomial lift. -/
lemma exists_continuousMultilinearMap_compContinuousLinearMapCLM_of_section
    (s : (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
    (hs : ∀ θ : F [⋀^ι]→L[𝕜] G, ContinuousMultilinearMap.alternatization (s θ) = θ) :
    ∃ p : ContinuousMultilinearMap 𝕜 (fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)),
      ∀ f : E →L[𝕜] F,
        (compContinuousLinearMapCLM (ι := ι) f :
          (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) = p fun _ ↦ f :=
  ⟨(liftOfSection s).domDomCongr (Fintype.equivFin ι), fun f ↦ liftOfSection_diag s hs f⟩

/-- The alternating precomposition operator family is `C^n` for every `n`, `ω` included, as soon
as the alternatization admits a continuous linear section. -/
lemma contDiff_compContinuousLinearMapCLM_of_section
    (s : (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
    (hs : ∀ θ : F [⋀^ι]→L[𝕜] G, ContinuousMultilinearMap.alternatization (s θ) = θ) {n : ℕ∞ω} :
    ContDiff 𝕜 n fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) :=
  contDiff_iff_contDiffAt.2 fun A ↦ (cpolynomialAt_compContinuousLinearMapCLM_of_exists
    (exists_continuousMultilinearMap_compContinuousLinearMapCLM_of_section s hs) A).contDiffAt

end ContinuousAlternatingMap

/-!
## C. The `ω` question as one bounded-extension problem
-/

namespace ContinuousAlternatingMap

section Extension

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (ι : Type*) [Fintype ι]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The space of candidate lifts: continuous `card ι`-linear maps in the operator, with
values in the operators from alternating forms on `F` to *multilinear* forms on `E`. A polynomial
lift is a candidate whose values are alternating and whose diagonal is precomposition. -/
abbrev PrecompCandidate : Type _ :=
  ContinuousMultilinearMap 𝕜 (fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
    ((F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)

namespace PrecompCandidate

/-- The ambient precomposition family, as one continuous multilinear map: no alternating
condition on its values, and it exists with no hypothesis. -/
noncomputable def ambient : PrecompCandidate 𝕜 ι E F G :=
  (((ContinuousLinearMap.compL 𝕜 (F [⋀^ι]→L[𝕜] G)
        (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
        (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)).flip
      (toContinuousMultilinearMapCLM (R := 𝕜) (E := F) (F := G))).compContinuousMultilinearMap
    (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear 𝕜
      (fun _ : ι ↦ E) (fun _ : ι ↦ F) G)).domDomCongr (Fintype.equivFin ι)

/-- The candidates with alternating values: the image of the lifts under the isometric inclusion
of alternating into multilinear forms. -/
noncomputable def altValued : Submodule 𝕜 (PrecompCandidate 𝕜 ι E F G) :=
  LinearMap.range (ContinuousLinearMap.compContinuousMultilinearMapL 𝕜
      (fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)
      (toContinuousMultilinearMapLI (𝕜 := 𝕜) (ι := ι) (E := E)
        (F := G)).postcomp.toContinuousLinearMap).toLinearMap

/-- Restriction of a candidate to the diagonal, as a linear map. -/
def diagₗ : PrecompCandidate 𝕜 ι E F G →ₗ[𝕜]
    ((E →L[𝕜] F) → ((F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)) where
  toFun P f := P fun _ ↦ f
  map_add' P Q := by funext f; simp
  map_smul' a P := by funext f; simp

/-- The candidates vanishing on the diagonal. -/
def diagVanishing : Submodule 𝕜 (PrecompCandidate 𝕜 ι E F G) :=
  LinearMap.ker (diagₗ 𝕜 ι E F G)

variable {𝕜 ι E F G}

/-- The ambient family is precomposition slot by slot, with no alternating condition. -/
@[simp] lemma ambient_apply (g : Fin (Fintype.card ι) → (E →L[𝕜] F)) (θ : F [⋀^ι]→L[𝕜] G)
    (v : ι → E) : ambient 𝕜 ι E F G g θ v = θ fun i ↦ g (Fintype.equivFin ι i) (v i) := rfl

/-- On the diagonal the ambient family is precomposition, read in the multilinear forms. -/
lemma ambient_diag (f : E →L[𝕜] F) :
    ambient 𝕜 ι E F G (fun _ ↦ f) = ambientCompContinuousLinearMap (ι := ι) (G := G) f := by
  ext θ v; rfl

/-- Vanishing on the diagonal is vanishing at every constant tuple of operators. -/
lemma mem_diagVanishing_iff (P : PrecompCandidate 𝕜 ι E F G) :
    P ∈ diagVanishing 𝕜 ι E F G ↔ ∀ f : E →L[𝕜] F, P (fun _ ↦ f) = 0 :=
  ⟨fun h f ↦ congrFun (LinearMap.mem_ker.1 h) f, fun h ↦ LinearMap.mem_ker.2 (funext h)⟩

/-- One value of the alternating-valued candidate of `ofDegenerate`. -/
noncomputable def ofDegenerateApply (P : PrecompCandidate 𝕜 ι E F G)
    (h : ∀ (g : Fin (Fintype.card ι) → (E →L[𝕜] F)) (θ : F [⋀^ι]→L[𝕜] G) (v : ι → E) (i j : ι),
      v i = v j → i ≠ j → P g θ v = 0)
    (C : ℝ) (hC : ∀ g : Fin (Fintype.card ι) → (E →L[𝕜] F), ‖P g‖ ≤ C * ∏ i, ‖g i‖)
    (g : Fin (Fintype.card ι) → (E →L[𝕜] F)) :
    (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G) :=
  LinearMap.mkContinuous (E := F [⋀^ι]→L[𝕜] G) (F := E [⋀^ι]→L[𝕜] G)
    ({ toFun := fun θ ↦ ⟨P g θ, fun v i j hv hne ↦ h g θ v i j hv hne⟩
       map_add' := fun θ θ' ↦ by ext v; simp
       map_smul' := fun a θ ↦ by ext v; simp } :
      (F [⋀^ι]→L[𝕜] G) →ₗ[𝕜] (E [⋀^ι]→L[𝕜] G))
    (C * ∏ i, ‖g i‖) fun θ ↦
      le_trans ((P g).le_opNorm θ) (mul_le_mul_of_nonneg_right (hC g) (norm_nonneg θ))

/-- The alternating-valued candidate has the same values as the candidate it comes from. -/
@[simp] lemma ofDegenerateApply_apply (P : PrecompCandidate 𝕜 ι E F G) (h) (C : ℝ) (hC) (g) (θ)
    (v : ι → E) : ofDegenerateApply P h C hC g θ v = P g θ v := rfl

/-- The alternating-valued candidate keeps the bound it was built with. -/
lemma norm_ofDegenerateApply_le (P : PrecompCandidate 𝕜 ι E F G) (h) (C : ℝ) (hC0 : 0 ≤ C) (hC)
    (g) : ‖ofDegenerateApply P h C hC g‖ ≤ C * ∏ i, ‖g i‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The alternating-valued candidate built from a candidate all of whose values kill degenerate
tuples. The bound is an argument: the operator norm of `P` is not available here, and
`ContinuousMultilinearMap.bound` supplies one. -/
noncomputable def ofDegenerate (P : PrecompCandidate 𝕜 ι E F G)
    (h : ∀ (g : Fin (Fintype.card ι) → (E →L[𝕜] F)) (θ : F [⋀^ι]→L[𝕜] G) (v : ι → E) (i j : ι),
      v i = v j → i ≠ j → P g θ v = 0)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ g : Fin (Fintype.card ι) → (E →L[𝕜] F), ‖P g‖ ≤ C * ∏ i, ‖g i‖) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) :=
  MultilinearMap.mkContinuous (𝕜 := 𝕜) (ι := Fin (Fintype.card ι))
      (E := fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
      (G := (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))
    ({ toFun := fun g ↦ ofDegenerateApply P h C hC g
       map_update_add' := fun g i x y ↦ by ext θ v; simp [P.map_update_add g i x y]
       map_update_smul' := fun g i a x ↦ by ext θ v; simp [P.map_update_smul g i a x] } :
      MultilinearMap (RingHom.id 𝕜) (fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
        ((F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)))
    C fun g ↦ norm_ofDegenerateApply_le P h C hC0 hC g

/-- The alternating-valued candidates are exactly those killed by the degeneracy
evaluations. This is what makes the criterion below an extension problem: `altValued` is an
intersection of kernels of bounded linear evaluations at degenerate tuples. -/
lemma mem_altValued_iff (P : PrecompCandidate 𝕜 ι E F G) :
    P ∈ altValued 𝕜 ι E F G ↔
      ∀ (g : Fin (Fintype.card ι) → (E →L[𝕜] F)) (θ : F [⋀^ι]→L[𝕜] G) (v : ι → E) (i j : ι),
        v i = v j → i ≠ j → P g θ v = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ g θ v i j hv hne
    exact (q g θ).map_eq_zero_of_eq v hv hne
  · intro h
    obtain ⟨C, hC0, hC⟩ := ContinuousMultilinearMap.bound (𝕜 := 𝕜)
      (E := fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
      (G := (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) P
    refine ⟨ofDegenerate P h C hC0.le hC, ?_⟩
    ext g θ v
    rfl

/-- `altValued` is closed: it is an intersection of kernels of bounded linear maps. -/
lemma isClosed_altValued :
    IsClosed (altValued 𝕜 ι E F G : Set (PrecompCandidate 𝕜 ι E F G)) := by
  have hcut : (altValued 𝕜 ι E F G : Set (PrecompCandidate 𝕜 ι E F G)) =
      ⋂ (g : Fin (Fintype.card ι) → (E →L[𝕜] F)) (θ : F [⋀^ι]→L[𝕜] G) (v : ι → E)
        (i : ι) (j : ι) (_ : v i = v j) (_ : i ≠ j), {P | P g θ v = 0} := by
    ext P
    simpa using mem_altValued_iff P
  rw [hcut]
  refine isClosed_iInter fun g ↦ isClosed_iInter fun θ ↦ isClosed_iInter fun v ↦
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq (by fun_prop) continuous_const

/-- `diagVanishing` is closed: it is an intersection of kernels of bounded linear maps. -/
lemma isClosed_diagVanishing :
    IsClosed (diagVanishing 𝕜 ι E F G : Set (PrecompCandidate 𝕜 ι E F G)) := by
  have hcut : (diagVanishing 𝕜 ι E F G : Set (PrecompCandidate 𝕜 ι E F G)) =
      ⋂ f : E →L[𝕜] F, {P | P (fun _ ↦ f) = 0} := by
    ext P
    simpa using mem_diagVanishing_iff P
  rw [hcut]
  exact isClosed_iInter fun f ↦ isClosed_eq (by fun_prop) continuous_const

end PrecompCandidate

variable {𝕜 ι E F G}

open PrecompCandidate in
/-- The `ω` question is membership of one element in the sum of two closed subspaces.
Alternating precomposition is `C^ω` iff the ambient precomposition family differs from an
alternating-valued candidate by one vanishing on the diagonal. -/
lemma contDiff_omega_compContinuousLinearMapCLM_iff_ambient_mem_sup :
    ContDiff 𝕜 ω (fun f : E →L[𝕜] F ↦
        (compContinuousLinearMapCLM (ι := ι) f :
          (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)))
      ↔ ambient 𝕜 ι E F G ∈ altValued 𝕜 ι E F G ⊔ diagVanishing 𝕜 ι E F G := by
  rw [contDiff_omega_compContinuousLinearMapCLM_iff]
  have hX (f : E →L[𝕜] F) :
      (toContinuousMultilinearMapLI (𝕜 := 𝕜) (ι := ι) (E := E) (F := G)).postcomp
        (compContinuousLinearMapCLM f) = ambientCompContinuousLinearMap (ι := ι) (G := G) f := by
    ext; rfl
  constructor
  · rintro ⟨p, hp⟩
    set q : PrecompCandidate 𝕜 ι E F G :=
      ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 _ _ _
        (toContinuousMultilinearMapLI (𝕜 := 𝕜) (ι := ι) (E := E)
          (F := G)).postcomp.toContinuousLinearMap p with hq
    refine Submodule.mem_sup.2 ⟨q, ⟨p, rfl⟩, ambient 𝕜 ι E F G - q, ?_, by abel⟩
    refine (mem_diagVanishing_iff _).2 fun f ↦ ?_
    have hqf : q (fun _ ↦ f) = ambientCompContinuousLinearMap (ι := ι) (G := G) f := by
      rw [hq, ContinuousLinearMap.compContinuousMultilinearMapL_apply,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, ← hp f, hX f]
    simp [ambient_diag f, hqf]
  · intro h
    obtain ⟨q, hq, n, hn, hqn⟩ := Submodule.mem_sup.1 h
    obtain ⟨p, rfl⟩ := hq
    refine ⟨p, fun f ↦ ?_⟩
    have hdiag := congrArg (fun P : PrecompCandidate 𝕜 ι E F G ↦ P fun _ ↦ f) hqn
    simp only [_root_.add_apply, (mem_diagVanishing_iff _).1 hn f, add_zero] at hdiag
    refine ((toContinuousMultilinearMapLI (𝕜 := 𝕜) (ι := ι) (E := E) (F := G)).postcomp.injective
      ?_).symm
    rw [hX f, ← ambient_diag (𝕜 := 𝕜) (ι := ι) (E := E) (F := F) (G := G) f, ← hdiag]
    rfl

open PrecompCandidate in
/-- The `ω` question is one bounded-extension problem. Alternating precomposition is `C^ω`
iff the ambient precomposition family extends, off the diagonal, to a bounded family killing
every degenerate tuple: `P` is prescribed on the diagonal and on the degenerate tuples, and free
elsewhere. -/
lemma contDiff_omega_compContinuousLinearMapCLM_iff_exists_extension :
    ContDiff 𝕜 ω (fun f : E →L[𝕜] F ↦
        (compContinuousLinearMapCLM (ι := ι) f :
          (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)))
      ↔ ∃ P : PrecompCandidate 𝕜 ι E F G,
          (∀ (g : Fin (Fintype.card ι) → (E →L[𝕜] F)) (θ : F [⋀^ι]→L[𝕜] G) (v : ι → E) (i j : ι),
            v i = v j → i ≠ j → P g θ v = 0) ∧
          (∀ (f : E →L[𝕜] F) (θ : F [⋀^ι]→L[𝕜] G) (v : ι → E),
            P (fun _ ↦ f) θ v = θ fun i ↦ f (v i)) := by
  rw [contDiff_omega_compContinuousLinearMapCLM_iff_ambient_mem_sup]
  constructor
  · intro hmem
    obtain ⟨P, hP, n, hn, hPn⟩ := Submodule.mem_sup.1 hmem
    refine ⟨P, (mem_altValued_iff P).1 hP, fun f θ v ↦ ?_⟩
    have hdiag := congrArg (fun Q : PrecompCandidate 𝕜 ι E F G ↦ Q (fun _ ↦ f) θ v) hPn
    simpa [(mem_diagVanishing_iff _).1 hn f] using hdiag
  · rintro ⟨P, hdeg, hdiag⟩
    refine Submodule.mem_sup.2 ⟨P, (mem_altValued_iff P).2 hdeg,
      ambient 𝕜 ι E F G - P, ?_, by abel⟩
    refine (mem_diagVanishing_iff _).2 fun f ↦ ?_
    ext θ v
    simp [hdiag f θ v]

/-- Heredity in the source. If alternating precomposition is `C^ω` for the source `E`, it is
`C^ω` for every bounded retract of `E`, in particular for every complemented subspace:
a counterexample on `E₀` is a counterexample on every `E` retracting onto it. -/
lemma contDiff_omega_compContinuousLinearMapCLM_of_retract {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace 𝕜 E₀] (incl : E₀ →L[𝕜] E) (proj : E →L[𝕜] E₀) (hπ : ∀ x, proj (incl x) = x)
    (h : ContDiff 𝕜 ω (fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)))) :
    ContDiff 𝕜 ω (fun f : E₀ →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E₀ [⋀^ι]→L[𝕜] G))) := by
  obtain ⟨P, hdeg, hdiag⟩ :=
    contDiff_omega_compContinuousLinearMapCLM_iff_exists_extension.1 h
  set Q : ContinuousMultilinearMap 𝕜 (fun _ : Fin (Fintype.card ι) ↦ (E₀ →L[𝕜] F))
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E₀) G) :=
    ((ContinuousLinearMap.compL 𝕜 (F [⋀^ι]→L[𝕜] G)
        (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)
        (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E₀) G)
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : ι ↦ incl))).compContinuousMultilinearMap
      (P.compContinuousLinearMap fun _ ↦ (ContinuousLinearMap.compL 𝕜 E E₀ F).flip proj))
  refine contDiff_omega_compContinuousLinearMapCLM_iff_exists_extension.2 ⟨Q, ?_, ?_⟩
  · intro g θ v i j hv hij
    show P (fun k ↦ (ContinuousLinearMap.compL 𝕜 E E₀ F).flip proj (g k)) θ
      (fun i ↦ incl (v i)) = 0
    exact hdeg _ θ _ i j (by simp [hv]) hij
  · intro f θ v
    show P (fun _ ↦ (ContinuousLinearMap.compL 𝕜 E E₀ F).flip proj f) θ (fun i ↦ incl (v i))
      = θ fun i ↦ f (v i)
    rw [hdiag]
    simp [hπ]

/-- Heredity in the target. If alternating precomposition is `C^ω` for the target `F`, it is
`C^ω` for every bounded retract of `F`. -/
lemma contDiff_omega_compContinuousLinearMapCLM_of_retract_target {F₀ : Type*}
    [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] (incl : F₀ →L[𝕜] F) (proj : F →L[𝕜] F₀)
    (hπ : ∀ x, proj (incl x) = x)
    (h : ContDiff 𝕜 ω (fun f : E →L[𝕜] F ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)))) :
    ContDiff 𝕜 ω (fun f : E →L[𝕜] F₀ ↦
      (compContinuousLinearMapCLM (ι := ι) f :
        (F₀ [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))) := by
  obtain ⟨P, hdeg, hdiag⟩ :=
    contDiff_omega_compContinuousLinearMapCLM_iff_exists_extension.1 h
  set Q : ContinuousMultilinearMap 𝕜 (fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F₀))
      ((F₀ [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) :=
    (((ContinuousLinearMap.compL 𝕜 (F₀ [⋀^ι]→L[𝕜] G) (F [⋀^ι]→L[𝕜] G)
        (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)).flip
      (compContinuousLinearMapCLM (ι := ι) proj)).compContinuousMultilinearMap
      (P.compContinuousLinearMap fun _ ↦ ContinuousLinearMap.compL 𝕜 E F₀ F incl))
  refine contDiff_omega_compContinuousLinearMapCLM_iff_exists_extension.2 ⟨Q, ?_, ?_⟩
  · intro g θ v i j hv hij
    exact hdeg _ _ _ i j hv hij
  · intro f θ v
    show P (fun _ ↦ ContinuousLinearMap.compL 𝕜 E F₀ F incl f)
      (compContinuousLinearMapCLM (ι := ι) proj θ) v = θ fun i ↦ f (v i)
    rw [hdiag]
    show θ (fun i ↦ proj (incl (f (v i)))) = _
    simp [hπ]

end Extension

end ContinuousAlternatingMap

/-!
## D. The algebraic lift, at every arity and in every characteristic
-/

namespace LinearMap

variable {R : Type*} [CommSemiring R] {M N P : Type*}
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul R N]
  [AddCommMonoid P] [Module R P]

/-- Post-composing the values of a continuous linear map with a linear map that need not be
continuous, as a linear map in the continuous one. -/
def postcompCLMₗ (π : N →ₗ[R] P) : (M →L[R] N) →ₗ[R] (M →ₗ[R] P) where
  toFun L := π.comp L.toLinearMap
  map_add' L₁ L₂ := by ext x; simp
  map_smul' a L := by ext x; simp

/-- Post-composition evaluates by applying the linear map to the value. -/
@[simp] lemma postcompCLMₗ_apply (π : N →ₗ[R] P) (L : M →L[R] N) (x : M) :
    postcompCLMₗ π L x = π (L x) := rfl

end LinearMap

namespace ContinuousAlternatingMap

section Algebraic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The inclusion of the continuous alternating forms into the continuous multilinear forms has a
linear left inverse, by extending a basis; boundedness of one is what is at stake at `ω`. -/
lemma exists_linearMap_leftInverse_toContinuousMultilinearMapCLM :
    ∃ π : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G →ₗ[𝕜] (E [⋀^ι]→L[𝕜] G),
      ∀ θ : E [⋀^ι]→L[𝕜] G, π (toContinuousMultilinearMapCLM (R := 𝕜) θ) = θ := by
  obtain ⟨π, hπ⟩ := (toContinuousMultilinearMapCLM
      (R := 𝕜) (E := E) (F := G) (ι := ι)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2
      (toContinuousMultilinearMapLI (𝕜 := 𝕜) (ι := ι) (E := E) (F := G)).injective)
  exact ⟨π, fun θ ↦ congrArg (fun L : (E [⋀^ι]→L[𝕜] G) →ₗ[𝕜] (E [⋀^ι]→L[𝕜] G) ↦ L θ) hπ⟩

/-- The algebraic lift always exists, at every arity and in every characteristic: alternating
precomposition is the diagonal of a `card ι`-linear map in the operator with values in the
*linear*, not necessarily bounded, maps from alternating forms on `F` to alternating forms on `E`.
Nothing divides by `(card ι)!`, so the obstruction at `ω` is purely topological. -/
lemma exists_multilinearMap_compContinuousLinearMapCLM :
    ∃ p : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin (Fintype.card ι) ↦ (E →L[𝕜] F))
      ((F [⋀^ι]→L[𝕜] G) →ₗ[𝕜] (E [⋀^ι]→L[𝕜] G)),
      ∀ (f : E →L[𝕜] F) (θ : F [⋀^ι]→L[𝕜] G),
        p (fun _ ↦ f) θ = compContinuousLinearMapCLM (ι := ι) f θ := by
  obtain ⟨π, hπ⟩ :=
    exists_linearMap_leftInverse_toContinuousMultilinearMapCLM (𝕜 := 𝕜) (ι := ι) (E := E) (G := G)
  refine ⟨(LinearMap.postcompCLMₗ (M := F [⋀^ι]→L[𝕜] G) π).compMultilinearMap
    (PrecompCandidate.ambient 𝕜 ι E F G).toMultilinearMap, fun f θ ↦ ?_⟩
  show π (PrecompCandidate.ambient 𝕜 ι E F G (fun _ ↦ f) θ) = _
  rw [PrecompCandidate.ambient_diag f]
  exact hπ (compContinuousLinearMapCLM (ι := ι) f θ)

end Algebraic

end ContinuousAlternatingMap

/-!
## E. Two slots: the two hypotheses are the two natural lifts
-/

/-- There are two permutations of `Fin 2`, the identity and the transposition. -/
lemma Finset.univ_perm_fin_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide

namespace MultilinearMap

/-- Expanding a two-slot multilinear map, semilinear over any `σ`, on a pair of sums. -/
lemma map_add_fin_two {R S X Y : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
    [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module S Y]
    (p : MultilinearMap σ (fun _ : Fin 2 ↦ X) Y) (a b c d : X) :
    p ![a + b, c + d] = p ![a, c] + p ![a, d] + p ![b, c] + p ![b, d] := by
  have h0 : ∀ x y z : X, Function.update (![x, y] : Fin 2 → X) 0 z = ![z, y] := by
    intro x y z; ext i; fin_cases i <;> simp
  have h1 : ∀ x y z : X, Function.update (![x, y] : Fin 2 → X) 1 z = ![x, z] := by
    intro x y z; ext i; fin_cases i <;> simp
  have e1 : ∀ y : X, p ![a + b, y] = p ![a, y] + p ![b, y] := fun y ↦ by
    simpa [h0] using p.map_update_add ![a, y] 0 a b
  have e2 : ∀ x : X, p ![x, c + d] = p ![x, c] + p ![x, d] := fun x ↦ by
    simpa [h1] using p.map_update_add ![x, c] 1 c d
  rw [e1, e2, e2]
  abel

end MultilinearMap

namespace ContinuousMultilinearMap

/-- Two-slot polarization: a continuous bilinear family at the constant tuple of a sum. -/
lemma map_const_add_fin_two {R X Y : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module R Y] [TopologicalSpace Y]
    (p : ContinuousMultilinearMap R (fun _ : Fin 2 ↦ X) Y) (a b : X) :
    p (fun _ ↦ a + b) = p (fun _ ↦ a) + p ![a, b] + p ![b, a] + p (fun _ ↦ b) := by
  have hc : ∀ x : X, (fun _ : Fin 2 ↦ x) = ![x, x] := by
    intro x; ext i; fin_cases i <;> simp
  rw [hc, hc, hc]
  exact p.toMultilinearMap.map_add_fin_two a b a b

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The alternatization of a two-slot map is the map minus its transpose. -/
lemma alternatization_fin_two_apply (m : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ X) Y)
    (v : Fin 2 → X) : alternatization m v = m v - m (v ∘ Equiv.swap 0 1) := by
  rw [alternatization_apply_apply, Finset.univ_perm_fin_two, Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg]

variable (𝕜 X Y) in
/-- The mixed block `m ↦ (((x, y), (x', y')) ↦ m (x, y') - m (x', y))`: the alternatization
on `X × X` of the map read in the first coordinate of one slot and the second of the other. -/
noncomputable def mixedProdCLM :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ X) Y →L[𝕜] ((X × X) [⋀^Fin 2]→L[𝕜] Y) :=
  (alternatizationCLM 𝕜 (Fin 2) (X × X) Y).comp
    (compContinuousLinearMapL (𝕜 := 𝕜) (F := Y)
      (![ContinuousLinearMap.fst 𝕜 X X, ContinuousLinearMap.snd 𝕜 X X] :
        ∀ _ : Fin 2, X × X →L[𝕜] X))

/-- The mixed block, evaluated on a pair of pairs. -/
lemma mixedProdCLM_apply (m : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ X) Y)
    (w : Fin 2 → X × X) :
    mixedProdCLM 𝕜 X Y m w = m ![(w 0).1, (w 1).2] - m ![(w 1).1, (w 0).2] := by
  have hm : mixedProdCLM 𝕜 X Y m = alternatization
      (m.compContinuousLinearMap (![ContinuousLinearMap.fst 𝕜 X X,
        ContinuousLinearMap.snd 𝕜 X X] : ∀ _ : Fin 2, X × X →L[𝕜] X)) := by
    rw [← alternatizationCLM_apply]; rfl
  rw [hm, alternatization_fin_two_apply]
  congr 1
  · show m _ = m _
    congr 1; funext i; fin_cases i <;> simp
  · show m _ = m _
    congr 1; funext i; fin_cases i <;> simp

end ContinuousMultilinearMap

namespace ContinuousAlternatingMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A lift natural in the source gives a bounded section of the alternatization. `p` is a
lift for the pair `(F × F, F)` and naturality is asked only for the swap of `F × F`; the section
comes out by polarizing at `(fst, snd)` and evaluating at `((x, 0), (0, y))`. -/
lemma exists_alternatization_section_of_swap_natural_lift
    (p : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ (F × F →L[𝕜] F))
      ((F [⋀^Fin 2]→L[𝕜] G) →L[𝕜] ((F × F) [⋀^Fin 2]→L[𝕜] G)))
    (hdiag : ∀ f : F × F →L[𝕜] F,
      (compContinuousLinearMapCLM (ι := Fin 2) f :
        (F [⋀^Fin 2]→L[𝕜] G) →L[𝕜] ((F × F) [⋀^Fin 2]→L[𝕜] G)) = p fun _ ↦ f)
    (hnat : ∀ (g : Fin 2 → (F × F →L[𝕜] F)) (θ : F [⋀^Fin 2]→L[𝕜] G),
      p (fun i ↦ (g i).comp (ContinuousLinearEquiv.prodComm 𝕜 F F : F × F →L[𝕜] F × F)) θ =
        (p g θ).compContinuousLinearMap
          (ContinuousLinearEquiv.prodComm 𝕜 F F : F × F →L[𝕜] F × F)) :
    ∃ s : (F [⋀^Fin 2]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ F) G,
      ∀ θ : F [⋀^Fin 2]→L[𝕜] G, ContinuousMultilinearMap.alternatization (s θ) = θ := by
  classical
  set pr1 : F × F →L[𝕜] F := ContinuousLinearMap.fst 𝕜 F F with hpr1
  set pr2 : F × F →L[𝕜] F := ContinuousLinearMap.snd 𝕜 F F with hpr2
  let J : ∀ _ : Fin 2, F →L[𝕜] F × F :=
    ![ContinuousLinearMap.inl 𝕜 F F, ContinuousLinearMap.inr 𝕜 F F]
  refine ⟨(ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := 𝕜) (F := G) J).comp
    ((toContinuousMultilinearMapCLM 𝕜).comp (p ![pr1, pr2])), fun θ ↦ ?_⟩
  ext v
  rw [ContinuousMultilinearMap.alternatization_fin_two_apply]
  have hpol := congrArg (fun T ↦ T θ) (p.map_const_add_fin_two pr1 pr2)
  simp only [← hdiag, _root_.add_apply] at hpol
  have hfun : (fun i ↦ ((![pr1, pr2] : Fin 2 → (F × F →L[𝕜] F)) i).comp
      (ContinuousLinearEquiv.prodComm 𝕜 F F : F × F →L[𝕜] F × F)) = ![pr2, pr1] := by
    funext i
    fin_cases i <;> (ext z <;> simp [hpr1, hpr2])
  have hsw : p ![pr2, pr1] θ = (p ![pr1, pr2] θ).compContinuousLinearMap
      (ContinuousLinearEquiv.prodComm 𝕜 F F : F × F →L[𝕜] F × F) := by
    rw [← hnat ![pr1, pr2] θ, hfun]
  set σ := p ![pr1, pr2] θ with hσ
  have hv := congrArg (fun A : (F × F) [⋀^Fin 2]→L[𝕜] G ↦ A ![(v 0, 0), (0, v 1)]) hpol
  simp only [hsw] at hv
  have h12 : (compContinuousLinearMapCLM (ι := Fin 2) (pr1 + pr2) θ :
      (F × F) [⋀^Fin 2]→L[𝕜] G) ![(v 0, 0), (0, v 1)] = θ v := by
    show θ _ = θ v
    congr 1
    funext i
    fin_cases i <;> simp [hpr1, hpr2]
  have h1 : (compContinuousLinearMapCLM (ι := Fin 2) pr1 θ :
      (F × F) [⋀^Fin 2]→L[𝕜] G) ![(v 0, 0), (0, v 1)] = 0 :=
    θ.map_coord_zero 1 (by simp [hpr1])
  have h2 : (compContinuousLinearMapCLM (ι := Fin 2) pr2 θ :
      (F × F) [⋀^Fin 2]→L[𝕜] G) ![(v 0, 0), (0, v 1)] = 0 :=
    θ.map_coord_zero 0 (by simp [hpr2])
  have hswap : (σ.compContinuousLinearMap
      (ContinuousLinearEquiv.prodComm 𝕜 F F : F × F →L[𝕜] F × F)) ![(v 0, 0), (0, v 1)] =
      - σ ![(v 1, 0), (0, v 0)] := by
    have hsg : σ (![(v 1, 0), (0, v 0)] ∘ Equiv.swap 0 1) = - σ ![(v 1, 0), (0, v 0)] :=
      σ.toAlternatingMap.map_swap ![(v 1, 0), (0, v 0)] (i := 0) (j := 1) (by decide)
    rw [← hsg]
    show σ _ = σ _
    congr 1
    funext i
    fin_cases i <;> simp
  simp only [ContinuousAlternatingMap.add_apply] at hv
  rw [h12, h1, h2, hswap] at hv
  have e1 : ((ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := 𝕜) (F := G) J).comp
      ((toContinuousMultilinearMapCLM 𝕜).comp (p ![pr1, pr2]))) θ v = σ ![(v 0, 0), (0, v 1)] := by
    show σ _ = σ _
    congr 1
    funext i
    fin_cases i <;> simp [J]
  have e2 : ((ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := 𝕜) (F := G) J).comp
      ((toContinuousMultilinearMapCLM 𝕜).comp (p ![pr1, pr2]))) θ (v ∘ Equiv.swap 0 1) =
      σ ![(v 1, 0), (0, v 0)] := by
    show σ _ = σ _
    congr 1
    funext i
    fin_cases i <;> simp [J]
  rw [e1, e2, hv]
  abel

/-- Two slots: a lift natural in the source exists iff the alternatization on `F` has a bounded
linear section. Naturality is tested on the swap of `F × F` only, and the lift it produces is
natural for every operator and every arity (`liftOfSection_natural`). -/
lemma exists_swap_natural_lift_iff_exists_alternatization_section :
    (∃ p : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ (F × F →L[𝕜] F))
        ((F [⋀^Fin 2]→L[𝕜] G) →L[𝕜] ((F × F) [⋀^Fin 2]→L[𝕜] G)),
      (∀ f : F × F →L[𝕜] F,
        (compContinuousLinearMapCLM (ι := Fin 2) f :
          (F [⋀^Fin 2]→L[𝕜] G) →L[𝕜] ((F × F) [⋀^Fin 2]→L[𝕜] G)) = p fun _ ↦ f) ∧
      ∀ (g : Fin 2 → (F × F →L[𝕜] F)) (θ : F [⋀^Fin 2]→L[𝕜] G),
        p (fun i ↦ (g i).comp (ContinuousLinearEquiv.prodComm 𝕜 F F : F × F →L[𝕜] F × F)) θ =
          (p g θ).compContinuousLinearMap
            (ContinuousLinearEquiv.prodComm 𝕜 F F : F × F →L[𝕜] F × F)) ↔
    ∃ s : (F [⋀^Fin 2]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ F) G,
      ∀ θ : F [⋀^Fin 2]→L[𝕜] G, ContinuousMultilinearMap.alternatization (s θ) = θ :=
  ⟨fun ⟨p, hd, hn⟩ ↦ exists_alternatization_section_of_swap_natural_lift p hd hn,
    fun ⟨s, hs⟩ ↦ ⟨liftOfSection (E := F × F) s, liftOfSection_diag s hs,
      fun g θ ↦ liftOfSection_natural s _ g θ⟩⟩

/-- The lift built from a bounded left inverse of the alternating inclusion. -/
noncomputable def liftOfProjection
    (π : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G →L[𝕜] (E [⋀^ι]→L[𝕜] G)) :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ (E →L[𝕜] F))
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) :=
  (((ContinuousLinearMap.compL 𝕜 (F [⋀^ι]→L[𝕜] G)
        (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) (E [⋀^ι]→L[𝕜] G)) π).comp
      ((ContinuousLinearMap.compL 𝕜 (F [⋀^ι]→L[𝕜] G)
        (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
        (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)).flip
          (toContinuousMultilinearMapCLM 𝕜))).compContinuousMultilinearMap
      (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
        𝕜 (fun _ : ι ↦ E) (fun _ : ι ↦ F) G)

/-- The lift of a projection, evaluated: project the composite of the alternating form. -/
lemma liftOfProjection_apply
    (π : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G →L[𝕜] (E [⋀^ι]→L[𝕜] G))
    (g : ι → (E →L[𝕜] F)) (θ : F [⋀^ι]→L[𝕜] G) :
    liftOfProjection (F := F) π g θ =
      π (θ.toContinuousMultilinearMap.compContinuousLinearMap g) := rfl

/-- The lift of a projection is natural in the target, for every operator and every arity. -/
lemma liftOfProjection_natural
    (π : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G →L[𝕜] (E [⋀^ι]→L[𝕜] G))
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] (u : F →L[𝕜] F')
    (g : ι → (E →L[𝕜] F)) (θ : F' [⋀^ι]→L[𝕜] G) :
    liftOfProjection (F := F') π (fun i ↦ u.comp (g i)) θ =
      liftOfProjection (F := F) π g (θ.compContinuousLinearMap u) := rfl

/-- On the diagonal the lift of a projection is precomposition: the composite is already
alternating, so the projection returns it. -/
lemma liftOfProjection_diag
    (π : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G →L[𝕜] (E [⋀^ι]→L[𝕜] G))
    (hπ : ∀ θ : E [⋀^ι]→L[𝕜] G, π θ.toContinuousMultilinearMap = θ) (f : E →L[𝕜] F) :
    (compContinuousLinearMapCLM (ι := ι) f :
      (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) = liftOfProjection π fun _ ↦ f := by
  ext θ v
  rw [liftOfProjection_apply]
  exact congrArg (fun A : E [⋀^ι]→L[𝕜] G ↦ A v) (hπ (θ.compContinuousLinearMap f)).symm

/-- A lift natural in the target gives a bounded left inverse of the alternating inclusion.
`pE` is a lift for `(E, E)` and `pE₂` any bounded bilinear family for `(E, E × E)`; naturality is
asked only for `fst`, `snd` and `fst + snd` at the pair `(inl, inr)`. -/
lemma exists_projection_of_target_natural_lift
    (pE : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ (E →L[𝕜] E))
      ((E [⋀^Fin 2]→L[𝕜] G) →L[𝕜] (E [⋀^Fin 2]→L[𝕜] G)))
    (pE₂ : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ (E →L[𝕜] E × E))
      (((E × E) [⋀^Fin 2]→L[𝕜] G) →L[𝕜] (E [⋀^Fin 2]→L[𝕜] G)))
    (hdiag : (compContinuousLinearMapCLM (ι := Fin 2) (ContinuousLinearMap.id 𝕜 E) :
        (E [⋀^Fin 2]→L[𝕜] G) →L[𝕜] (E [⋀^Fin 2]→L[𝕜] G)) =
      pE fun _ ↦ ContinuousLinearMap.id 𝕜 E)
    (hnat : ∀ u ∈ ({ContinuousLinearMap.fst 𝕜 E E, ContinuousLinearMap.snd 𝕜 E E,
        ContinuousLinearMap.fst 𝕜 E E + ContinuousLinearMap.snd 𝕜 E E} : Set (E × E →L[𝕜] E)),
      ∀ θ : E [⋀^Fin 2]→L[𝕜] G,
        pE (fun i ↦ u.comp ((![ContinuousLinearMap.inl 𝕜 E E, ContinuousLinearMap.inr 𝕜 E E] :
            Fin 2 → (E →L[𝕜] E × E)) i)) θ =
          pE₂ ![ContinuousLinearMap.inl 𝕜 E E, ContinuousLinearMap.inr 𝕜 E E]
            (θ.compContinuousLinearMap u)) :
    ∃ π : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ E) G →L[𝕜] (E [⋀^Fin 2]→L[𝕜] G),
      ∀ θ : E [⋀^Fin 2]→L[𝕜] G, π θ.toContinuousMultilinearMap = θ := by
  classical
  set J : Fin 2 → (E →L[𝕜] E × E) :=
    ![ContinuousLinearMap.inl 𝕜 E E, ContinuousLinearMap.inr 𝕜 E E] with hJ
  refine ⟨(pE₂ J).comp (ContinuousMultilinearMap.mixedProdCLM 𝕜 E G), fun θ ↦ ?_⟩
  have hsum := hnat (ContinuousLinearMap.fst 𝕜 E E + ContinuousLinearMap.snd 𝕜 E E)
    (by simp) θ
  have hfst := hnat (ContinuousLinearMap.fst 𝕜 E E) (by simp) θ
  have hsnd := hnat (ContinuousLinearMap.snd 𝕜 E E) (by simp) θ
  have e0 : (fun i ↦ (ContinuousLinearMap.fst 𝕜 E E + ContinuousLinearMap.snd 𝕜 E E).comp (J i))
      = fun _ ↦ ContinuousLinearMap.id 𝕜 E := by
    funext i; fin_cases i <;> (ext z; simp [hJ])
  have e1 : (fun i ↦ (ContinuousLinearMap.fst 𝕜 E E).comp (J i)) 1 = 0 := by
    ext z; simp [hJ]
  have e2 : (fun i ↦ (ContinuousLinearMap.snd 𝕜 E E).comp (J i)) 0 = 0 := by
    ext z; simp [hJ]
  rw [e0, ← hdiag] at hsum
  rw [pE.map_coord_zero 1 e1] at hfst
  rw [pE.map_coord_zero 0 e2] at hsnd
  have hblock : θ.compContinuousLinearMap
        (ContinuousLinearMap.fst 𝕜 E E + ContinuousLinearMap.snd 𝕜 E E) =
      θ.compContinuousLinearMap (ContinuousLinearMap.fst 𝕜 E E) +
        θ.compContinuousLinearMap (ContinuousLinearMap.snd 𝕜 E E) +
        ContinuousMultilinearMap.mixedProdCLM 𝕜 E G θ.toContinuousMultilinearMap := by
    ext w
    have hsw : θ ![(w 0).2, (w 1).1] = - θ ![(w 1).1, (w 0).2] := by
      have hmap := θ.toAlternatingMap.map_swap ![(w 1).1, (w 0).2] (i := 0) (j := 1) (by decide)
      rw [← (show θ (![(w 1).1, (w 0).2] ∘ Equiv.swap 0 1) = - θ ![(w 1).1, (w 0).2] from hmap)]
      congr 1; funext i; fin_cases i <;> simp
    have hadd := θ.toMultilinearMap.map_add_fin_two (w 0).1 (w 0).2 (w 1).1 (w 1).2
    simp only [ContinuousAlternatingMap.add_apply, ContinuousMultilinearMap.mixedProdCLM_apply]
    show θ _ = θ _ + θ _ + (θ _ - θ _)
    have l0 : (fun i ↦ (ContinuousLinearMap.fst 𝕜 E E + ContinuousLinearMap.snd 𝕜 E E) (w i)) =
        ![(w 0).1 + (w 0).2, (w 1).1 + (w 1).2] := by
      funext i; fin_cases i <;> simp
    have l1 : (fun i ↦ (ContinuousLinearMap.fst 𝕜 E E) (w i)) = ![(w 0).1, (w 1).1] := by
      funext i; fin_cases i <;> simp
    have l2 : (fun i ↦ (ContinuousLinearMap.snd 𝕜 E E) (w i)) = ![(w 0).2, (w 1).2] := by
      funext i; fin_cases i <;> simp
    have key : θ ![(w 0).1 + (w 0).2, (w 1).1 + (w 1).2] =
        θ ![(w 0).1, (w 1).1] + θ ![(w 0).2, (w 1).2] +
          (θ ![(w 0).1, (w 1).2] - θ ![(w 1).1, (w 0).2]) := by
      change θ _ = θ _ + θ _ + θ _ + θ _ at hadd
      rw [hadd, hsw]; abel
    rw [← l0, ← l1, ← l2] at key
    exact key
  rw [hblock, map_add, map_add, ← hfst, ← hsnd] at hsum
  simp only [_root_.zero_apply, zero_add, add_zero] at hsum
  have hid : (compContinuousLinearMapCLM (ι := Fin 2) (ContinuousLinearMap.id 𝕜 E) :
      (E [⋀^Fin 2]→L[𝕜] G) →L[𝕜] (E [⋀^Fin 2]→L[𝕜] G)) θ = θ := by
    ext v; rfl
  rw [hid] at hsum
  exact hsum.symm

/-- Two slots: a lift natural in the target exists iff the alternating maps on `E` are the
range of a bounded projection of the bilinear maps. The lift it produces is natural for every
operator and every arity (`liftOfProjection_natural`). -/
lemma exists_target_natural_lift_iff_exists_projection :
    (∃ (pE : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ (E →L[𝕜] E))
          ((E [⋀^Fin 2]→L[𝕜] G) →L[𝕜] (E [⋀^Fin 2]→L[𝕜] G)))
       (pE₂ : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ (E →L[𝕜] E × E))
          (((E × E) [⋀^Fin 2]→L[𝕜] G) →L[𝕜] (E [⋀^Fin 2]→L[𝕜] G))),
      (compContinuousLinearMapCLM (ι := Fin 2) (ContinuousLinearMap.id 𝕜 E) :
          (E [⋀^Fin 2]→L[𝕜] G) →L[𝕜] (E [⋀^Fin 2]→L[𝕜] G)) =
        (pE fun _ ↦ ContinuousLinearMap.id 𝕜 E) ∧
      ∀ u ∈ ({ContinuousLinearMap.fst 𝕜 E E, ContinuousLinearMap.snd 𝕜 E E,
          ContinuousLinearMap.fst 𝕜 E E + ContinuousLinearMap.snd 𝕜 E E} : Set (E × E →L[𝕜] E)),
        ∀ θ : E [⋀^Fin 2]→L[𝕜] G,
          pE (fun i ↦ u.comp ((![ContinuousLinearMap.inl 𝕜 E E, ContinuousLinearMap.inr 𝕜 E E] :
              Fin 2 → (E →L[𝕜] E × E)) i)) θ =
            pE₂ ![ContinuousLinearMap.inl 𝕜 E E, ContinuousLinearMap.inr 𝕜 E E]
              (θ.compContinuousLinearMap u)) ↔
    ∃ π : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ E) G →L[𝕜] (E [⋀^Fin 2]→L[𝕜] G),
      ∀ θ : E [⋀^Fin 2]→L[𝕜] G, π θ.toContinuousMultilinearMap = θ :=
  ⟨fun ⟨pE, pE₂, hd, hn⟩ ↦ exists_projection_of_target_natural_lift pE pE₂ hd hn,
    fun ⟨π, hπ⟩ ↦ ⟨liftOfProjection (F := E) π, liftOfProjection (F := E × E) π,
      liftOfProjection_diag π hπ _, fun u _ θ ↦ liftOfProjection_natural π u _ θ⟩⟩

end ContinuousAlternatingMap
