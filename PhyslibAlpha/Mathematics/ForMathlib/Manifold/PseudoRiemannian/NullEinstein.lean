/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.NullCone
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.LocallyConstant
public import PhyslibAlpha.Mathematics.Geometry.Lorentzian
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.NullConvergence

/-!
# Einstein's equation from its null–null part

Let `∇` be a torsion-free metric connection on a manifold whose tangent spaces contain nonzero null
vectors (every Lorentzian manifold of dimension at least two), or of dimension at most one.

## i. Overview

Then
`G + Λ g = κ T` holds for a locally constant `Λ` if and only if `Ric(k, k) = κ T(k, k)` for every
null `k` and `κ T` is symmetric, differentiable and divergence-free; on a preconnected manifold `Λ`
is a constant. The cosmological constant is thus an integration constant: `Φ = G - κ T` is symmetric
and vanishes on the null cone, so `Φ = φ g` pointwise, and the contracted Bianchi identity and
conservation give `dφ = 0`, so that `Λ = -φ`. This is the step of Jacobson's derivation of
Einstein's equation that passes from the null–null equation to the full equation.

**Implementation notes**

The pointwise theorem is about any torsion-free metric connection; the global ones are about
Einstein's equation of the metric, `PseudoRiemannian.SatisfiesEinstein`, read on its Levi-Civita
connection. The null-vector hypothesis is sharp pointwise: on a space of rank at least two without
nonzero null vectors, some symmetric form vanishing on the null cone is not a multiple of the
metric (`PseudoInnerProductSpace.forall_exists_eq_smul_pseudoInnerSL_iff`).

## ii. Key results

* `PseudoRiemannian.rank_le_one_or_forall_exists_isNull`: every tangent space of a Lorentzian
  manifold of dimension at least two contains a nonzero null vector.
* `CovariantDerivative.exists_isLocallyConstant_einsteinTensor_add_smul_eq_iff`: Einstein's
  equation with a locally constant `Λ` is its null–null part plus conservation.
* `PseudoRiemannian.exists_satisfiesEinstein_iff`: Einstein's equation of the metric with a
  constant `Λ`, on a preconnected manifold.
* `PseudoRiemannian.exists_satisfiesEinstein_of_ricci_null`: the form with hypotheses on `T`.

## iii. Table of contents

- A. Einstein's equation from its null–null part

## iv. References

* T. Jacobson, *Thermodynamics of spacetime: the Einstein equation of state*, Phys. Rev. Lett.
  75 (1995), 1260.
-/

/-!
## A. Einstein's equation from its null–null part
-/
public section

open Bundle FiberBundle Filter Module PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- Every tangent space of a Lorentzian manifold of dimension at least two contains a nonzero
null vector: a form of coindex one on a space of dimension at least two is indefinite
(`PseudoInnerProductSpace.exists_isNull_of_coindex_eq_one`). -/
lemma rank_le_one_or_forall_exists_isNull [FiniteDimensional ℝ E] [IsLorentzian I M] :
    Module.rank ℝ E ≤ 1 ∨ ∀ x : M, ∃ k : TangentSpace I x, IsNull k := by
  rcases le_or_gt 2 (finrank ℝ E) with h | h
  · exact Or.inr fun x ↦ exists_isNull_of_coindex_eq_one (coindex_eq_one (I := I) x) h
  · left
    rw [← finrank_eq_rank]
    exact_mod_cast Nat.lt_succ_iff.mp h

end PseudoRiemannian

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 2]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- Einstein's equation is its null–null part plus conservation: on a manifold with nonzero
null vectors at every point (or of dimension at most one), for a torsion-free metric connection,
`G + Λ g = κ T` holds for some locally constant `Λ : M → ℝ` if and only if
`Ric(k, k) = κ T(k, k)` for all null `k` and `κ T` is symmetric, differentiable and
divergence-free. `Λ` is the integration constant of `d (tr_g (G - κ T) / n) = 0`. -/
lemma exists_isLocallyConstant_einsteinTensor_add_smul_eq_iff
    (hcov : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) (hiso : Module.rank ℝ E ≤ 1 ∨ ∀ x : M, ∃ k : TangentSpace I x, IsNull k)
    (κ : ℝ) (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (∃ Λ : M → ℝ, IsLocallyConstant Λ ∧ ∀ x, cov.einsteinTensor x +
        (Λ x • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T x) ↔
      (∀ x (v : TangentSpace I x), pseudoInner ℝ v v = 0 → cov.ricci x v v = κ * T x v v) ∧
      (∀ x (u v : TangentSpace I x), κ * T x u v = κ * T x v u) ∧
      (∀ x, MDiffAt (TB% (κ • T)) x) ∧ ∀ x, cov.divergenceBilin (κ • T) x = 0 := by
  have hg (x : M) := mdifferentiableAt_pseudoInnerSL (I := I) x
  have hG (x : M) := mdifferentiableAt_einsteinTensor (cov := cov) x
  constructor
  · rintro ⟨Λ, hΛc, he⟩
    have hT : κ • T = cov.einsteinTensor + Λ • fun y ↦
        (pseudoInnerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := by
      funext y
      exact (he y).symm
    have hΛe (x : M) : Λ =ᶠ[𝓝 x] fun _ ↦ Λ x := hΛc.eventually_eq x
    have hΛd (x : M) : MDifferentiableAt I 𝓘(ℝ) Λ x :=
      (mdifferentiableAt_const (c := Λ x)).congr_of_eventuallyEq (hΛe x)
    have hΛ (x : M) := (hΛd x).smul_section (hg x)
    refine ⟨fun x v hv ↦ ?_, fun x u v ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · have h := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B v v)
        (he x)
      simp only [add_apply, smul_apply, smul_eq_mul, einsteinTensor_apply, hv, mul_zero,
        sub_zero] at h
      rwa [pseudoInnerSL_apply, hv, mul_zero, add_zero] at h
    · have huv := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B u v)
        (he x)
      have hvu := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B v u)
        (he x)
      simp only [add_apply, smul_apply, smul_eq_mul] at huv hvu
      rw [← huv, ← hvu, hcov.einsteinTensor_comm ht x u v, pseudoInnerSL_apply, pseudoInnerSL_apply,
        real_pseudoInner_comm v u]
    · rw [hT]
      exact mdifferentiableAt_add_section (hG x) (hΛ x)
    · have hdg : cov.divergenceBilin (Λ • fun y ↦
          (pseudoInnerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x = 0 := by
        have := hcov.divergenceBilin_smul_pseudoInnerSL (hΛd x)
        rw [(hΛe x).mvfderiv_eq, mvfderiv_const] at this
        exact this
      rw [hT, divergenceBilin_add (hG x) (hΛ x), divergenceBilin_einsteinTensor hcov ht, hdg,
        add_zero]
  · rintro ⟨hRT, hsym, hdiff, hdiv⟩
    -- `Φ = G - κ T` is symmetric and vanishes on the null cone, hence a multiple of `g`
    set Φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
      cov.einsteinTensor - κ • T with hΦ
    set φ : M → ℝ := fun y ↦ metricTrace (Φ y) / finrank ℝ E with hφ
    have hΦφ (y : M) : Φ y = φ y • (pseudoInnerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ]
      ℝ) := by
      have hs (u v : TangentSpace I y) : Φ y u v = Φ y v u := by
        simp only [hΦ, Pi.sub_apply, Pi.smul_apply, sub_apply, smul_apply,
          smul_eq_mul, hcov.einsteinTensor_comm ht y u v, hsym y u v]
      have hn (v : TangentSpace I y) (hv : pseudoInner ℝ v v = 0) : Φ y v v = 0 := by
        simp only [hΦ, Pi.sub_apply, Pi.smul_apply, sub_apply, smul_apply,
          smul_eq_mul, einsteinTensor_apply, hv, mul_zero, sub_zero, hRT y v hv, sub_self]
      obtain ⟨c, hc⟩ : ∃ c : ℝ, Φ y = c •
          (pseudoInnerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := by
        rcases hiso with h | h
        · have h' : Module.rank ℝ (TangentSpace I y) ≤ 1 := h
          exact exists_eq_smul_pseudoInnerSL_of_rank_le_one h' (Φ y)
        · obtain ⟨k, hk⟩ := h y
          exact exists_eq_smul_pseudoInnerSL_of_isNull hs hk hn
      exact eq_metricTrace_div_smul_pseudoInnerSL hc
    have hΦd (y : M) : MDiffAt (TB% Φ) y := mdifferentiableAt_sub_section (hG y) (hdiff y)
    have hφd (y : M) : MDifferentiableAt I 𝓘(ℝ) φ y := by
      have h := (mdifferentiableAt_sharpL_comp (hΦd y)).trace_bundle
      have e : φ = (finrank ℝ E : ℝ)⁻¹ • fun z ↦ LinearMap.trace ℝ (TangentSpace I z)
          ((sharpL (TangentSpace I z)).comp (Φ z)).toLinearMap := by
        funext z
        simp only [hφ, Pi.smul_apply, smul_eq_mul, metricTrace_eq_trace_sharpL, div_eq_inv_mul]
      rw [e]
      exact h.const_smul _
    -- `0 = div Φ = dφ`
    have hdφ (y : M) : mvfderiv I φ y = 0 := by
      have h1 : cov.divergenceBilin Φ y = 0 := by
        rw [hΦ, divergenceBilin_sub (hG y) (hdiff y), divergenceBilin_einsteinTensor hcov ht,
          hdiv y, sub_zero]
      have h2 : Φ = fun z ↦ φ z • (pseudoInnerSL : TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ]
        ℝ) :=
        funext hΦφ
      rw [h2, hcov.divergenceBilin_smul_pseudoInnerSL (hφd y)] at h1
      exact h1
    have hφc : IsLocallyConstant φ := isLocallyConstant_of_mfderiv_eq_zero (fun z ↦ hφd z)
      fun z ↦ mvfderiv_eq_zero_iff.mp (hdφ z)
    refine ⟨fun y ↦ -φ y, hφc.comp fun r ↦ -r, fun y ↦ ?_⟩
    have h := hΦφ y
    ext u v
    have huv := congrArg (fun B : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ ↦ B u v) h
    simp only [hΦ, Pi.sub_apply, Pi.smul_apply, sub_apply, smul_apply, smul_eq_mul] at huv
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [pseudoInnerSL_apply] at huv ⊢
    linarith

end CovariantDerivative

namespace PseudoRiemannian

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 2]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- Einstein's equation is its null–null part plus conservation, on a preconnected manifold
with nonzero null vectors at every point (or of dimension at most one): `G + Λ g = κ T` holds for
some constant `Λ` if and only if `Ric(k, k) = κ T(k, k)` for all null `k` and `κ T` is symmetric,
differentiable and divergence-free. A locally constant function on a preconnected space is
constant (`IsLocallyConstant.apply_eq_of_preconnectedSpace`). -/
lemma exists_satisfiesEinstein_iff [PreconnectedSpace M]
    (hiso : Module.rank ℝ E ≤ 1 ∨ ∀ x : M, ∃ k : TangentSpace I x, IsNull k)
    (κ : ℝ) (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (∃ Λ : ℝ, SatisfiesEinstein I M Λ κ T) ↔
      (∀ x (v : TangentSpace I x), pseudoInner ℝ v v = 0 →
        (pseudoLeviCivitaConnection I M).ricci x v v = κ * T x v v) ∧
      (∀ x (u v : TangentSpace I x), κ * T x u v = κ * T x v u) ∧
      (∀ x, MDiffAt (TB% (κ • T)) x) ∧
        ∀ x, (pseudoLeviCivitaConnection I M).divergenceBilin (κ • T) x = 0 := by
  rw [← exists_isLocallyConstant_einsteinTensor_add_smul_eq_iff
    (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
    (torsion_pseudoLeviCivitaConnection_eq_zero I) hiso κ T]
  constructor
  · rintro ⟨Λ, he⟩
    exact ⟨fun _ ↦ Λ, IsLocallyConstant.const Λ, he⟩
  · rintro ⟨Λ, hΛ, he⟩
    obtain hM | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty M
    · exact ⟨0, fun x ↦ isEmptyElim x⟩
    · refine ⟨Λ x₀, fun y ↦ ?_⟩
      rw [← hΛ.apply_eq_of_preconnectedSpace y x₀]
      exact he y

/-- Einstein's equation with a free cosmological constant from the null–null equation (the
classical step of Jacobson's derivation): for a symmetric, differentiable, divergence-free
stress-energy field `T`, `Ric(k, k) = κ T(k, k)` for every null `k` gives `G + Λ g = κ T` for a
constant `Λ`. -/
lemma exists_satisfiesEinstein_of_ricci_null [PreconnectedSpace M]
    (hiso : Module.rank ℝ E ≤ 1 ∨ ∀ x : M, ∃ k : TangentSpace I x, IsNull k) {κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hTs : ∀ x (u v : TangentSpace I x), T x u v = T x v u) (hTd : ∀ x, MDiffAt (TB% T) x)
    (hTc : ∀ x, (pseudoLeviCivitaConnection I M).divergenceBilin T x = 0)
    (hRT : ∀ x (v : TangentSpace I x), pseudoInner ℝ v v = 0 →
      (pseudoLeviCivitaConnection I M).ricci x v v = κ * T x v v) :
    ∃ Λ : ℝ, SatisfiesEinstein I M Λ κ T :=
  (exists_satisfiesEinstein_iff hiso κ T).2 ⟨hRT, fun x u v ↦ by rw [hTs x u v],
    fun x ↦ (mdifferentiableAt_const (c := κ)).smul_section (hTd x),
    fun x ↦ by rw [divergenceBilin_const_smul κ (hTd x), hTc x, smul_zero]⟩

end PseudoRiemannian
