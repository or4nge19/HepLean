/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Quadric
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Einstein
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.Instances.Pseudosphere
public import Mathlib.Geometry.Manifold.Immersion

/-!
# Pseudospheres

The pseudosphere `pseudosphere V c = {v | ⟪v, v⟫ = c}`, `c ≠ 0`, of an `(n + 1)`-dimensional
pseudo-inner product space `V` is a quadric hypersurface, so its induced metric has index
`index V - [c < 0]`, coindex `coindex V - [0 < c]` and constant curvature `1 / c`. It is therefore
an Einstein space, `Ric = ((n - 1) / c) g`, with Einstein tensor `G = -Λ g`,
`Λ = (n - 1)(n - 2) / (2c)`, in every signature, and so is every open subset of it, such as a
sheet `{x | ⟪x, e⟫ < 0}`.

## i. Overview

In Minkowski space `ℝ × F` (`PseudoInnerProductSpace.prodDiff ℝ F`, coindex one), de Sitter
space, the pseudosphere of `c < 0`, is Lorentzian. In `F × G` with `finrank F = 2` (coindex two),
anti-de Sitter space, the pseudosphere of `c > 0`, is Lorentzian. In `F × ℝ` (index one, the
opposite sign), hyperbolic space, a sheet of the pseudosphere of `c < 0`, is Riemannian. The round
sphere of radius `a` in a Euclidean space has `Λ = (n - 1)(n - 2) / (2a²)`. In general relativity,
`G + Λ g = 0` is Einstein's vacuum equation with cosmological constant `Λ`.

* `PseudoRiemannian.pseudosphere.metric`: the metric induced on `pseudosphere V c`, installed as
  a global instance on its tangent spaces, so that
  `pseudoLeviCivitaConnection (𝓡 n) (pseudosphere V c)` is its Levi-Civita connection. The round
  unit sphere `Metric.sphere (0 : V) 1` carries its own instance, `PseudoRiemannian.sphere.metric`.

**Conventions**

The curvature tensor is `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`, the negative of O'Neill's
(Lemma 3.35 and Remark 3.55), and `Ric(u, v) = tr (w ↦ R(w, u) v)`, so that the unit sphere has
`Ric = (n - 1) g` and, for `n ≥ 3`, `Λ` has the sign of `c`. The vacuum equation
`PseudoRiemannian.SatisfiesEinstein I M Λ κ 0` is `G + Λ g = 0`, with `G = Ric - (scal / 2) g`
the Einstein tensor of the Levi-Civita connection. A Lorentzian metric has coindex one, signature
`(+, -, …, -)`. O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by
`g ↦ -g`.

## ii. Key results

In `PseudoRiemannian.IsQuadricImmersion`:
* `restrict`: an open subset of a quadric is a quadric.
* `index_eq_sub`, `coindex_eq_sub`: `index M = index W - [c < 0]` and
  `coindex M = coindex W - [0 < c]`.
* `einsteinTensor_eq`: `G = -Λ g`, with `Λ = (n - 1)(n - 2) / (2c)`, for every Levi-Civita
  connection of the induced metric; `isEinstein`, `satisfiesEinstein`: the induced metric is
  Einstein, `Ric = ((n - 1) / c) g`, and solves `G + Λ g = 0`.

In `PseudoRiemannian`:
* `isQuadricImmersion_coe_pseudosphere`, `isIsometricImmersion_coe_pseudosphere`: the
  pseudosphere of `c` is an analytic quadric, isometrically immersed in `V`.
* `index_coe_pseudosphere`, `coindex_coe_pseudosphere`: the metric has index
  `index V - [c < 0]` and coindex `coindex V - [0 < c]`;
  `isLorentzian_coe_pseudosphere_of_neg`, `isLorentzian_coe_pseudosphere_of_pos`,
  `index_coe_pseudosphere_eq_zero_of_neg`: the Lorentzian and Riemannian cases.
* `hasConstantCurvature_pseudoLeviCivitaConnection_pseudosphere`,
  `scalarCurvature_pseudoLeviCivitaConnection_pseudosphere`,
  `einsteinTensor_pseudoLeviCivitaConnection_pseudosphere`: constant curvature `1 / c`,
  `scal = n (n - 1) / c` and `G = -Λ g`, for `CovariantDerivative.pseudoLeviCivitaConnection`;
  `isEinstein_pseudosphere`, `satisfiesEinstein_pseudosphere`: the metric is Einstein,
  `Ric = ((n - 1) / c) g`, and solves `G + Λ g = 0`.
* `satisfiesEinstein_pseudosphere_sheet`: a sheet solves `G + Λ g = 0`.
* `isLorentzian_deSitter`, `isLorentzian_antiDeSitter`, `index_hyperbolic`: de Sitter and
  anti-de Sitter space are Lorentzian, hyperbolic space is Riemannian.
* `satisfiesEinstein_smul_coe_sphere`: the round sphere of radius `a`, `G + Λ g = 0`;
  `isEinstein_sphere`, `satisfiesEinstein_sphere`: the unit sphere, `Ric = (n - 1) g` and
  `Λ = (n - 1)(n - 2) / 2`.

## iii. Table of contents

- A. Pseudospheres
- B. Einstein's equation
- C. Pseudospheres
- D. de Sitter, anti-de Sitter and hyperbolic space
- E. Round spheres

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983): Lemma 3.35, Remark 3.55, Exercises 3.5 and 3.21, Proposition 4.29, and
  chapter 12 (Einstein's equation).
-/

/-!
## A. Pseudospheres
-/

public section

open Bundle Module PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace PseudoRiemannian

namespace IsQuadricImmersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {n : ℕ∞ω} {c : ℝ}

/-- An open subset of a quadric is a quadric: the inclusion of an open subset is an
immersion. -/
lemma restrict [IsManifold I 1 M] {ι : M → W} (h : IsQuadricImmersion I n ι c)
    (U : TopologicalSpace.Opens M) : IsQuadricImmersion I n (fun x : U ↦ ι x) c :=
  .of_injective (h.contMDiff.comp contMDiff_subtype_val) h.ne_zero (fun x ↦ h.inner_self x)
    (fun x ↦ by
      have hval : MDiffAt (Subtype.val : U → M) x :=
        (contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero
      change Function.Injective (mvfderiv I (ι ∘ Subtype.val) x)
      rw [mvfderiv_comp x (h.mdifferentiableAt x) hval]
      exact (h.injective x).comp
        ((Manifold.IsImmersion.of_opens (n := 1) U).mfderiv_injective one_ne_zero x))
    h.finrank_eq

attribute [local instance] tangentPseudoInnerProductSpace

variable [FiniteDimensional ℝ E] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯}

/-- The index of a quadric: `index M = index W - [c < 0]`. -/
lemma index_eq_sub (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (x : M) :
    index I x = PseudoInnerProductSpace.index W - if c < 0 then 1 else 0 := by
  have := h.index_add_ite hι x
  lia

/-- The coindex of a quadric: `coindex M = coindex W - [0 < c]`. -/
lemma coindex_eq_sub (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (x : M) :
    coindex I x = PseudoInnerProductSpace.coindex W - if 0 < c then 1 else 0 := by
  have := h.coindex_add_ite hι x
  lia

/-!
## B. Einstein's equation
-/

section Einstein

open CovariantDerivative

variable [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The Einstein tensor of a quadric of dimension `n` is `-((n - 1)(n - 2) / (2c)) g`, for
every Levi-Civita connection of the induced metric and in every signature. -/
lemma einsteinTensor_eq (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) (x : M) :
    cov.einsteinTensor x = (-(((finrank ℝ E : ℝ) - 1) * ((finrank ℝ E : ℝ) - 2) / (2 * c))) •
      PseudoInnerProductSpace.pseudoInnerSL := by
  rw [einsteinTensor_eq_smul_of_ricci_eq_smul (h.ricci_eq hι hcov x)]
  congr 1
  field_simp
  ring

/-- A quadric is an Einstein space in the sense of O'Neill, Exercise 3.21: constant curvature
`1 / c` gives `Ric = ((n - 1) / c) g` (O'Neill, Exercise 3.5). -/
lemma isEinstein [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]
    (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c) :
    IsEinstein I M (c⁻¹ * ((finrank ℝ E : ℝ) - 1)) :=
  h.ricci_eq hι (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I)

/-- Einstein's vacuum equation of a quadric: in dimension `n` the induced metric satisfies
`G + Λ g = 0` with `Λ = (n - 1)(n - 2) / (2c)`. -/
lemma satisfiesEinstein [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]
    (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c) (κ : ℝ) :
    SatisfiesEinstein I M (((finrank ℝ E : ℝ) - 1) * ((finrank ℝ E : ℝ) - 2) / (2 * c)) κ 0 :=
  satisfiesEinstein_zero_iff.2 fun x ↦ by
    rw [h.einsteinTensor_eq hι (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) x]
    ext u v
    simp

end Einstein

end IsQuadricImmersion

/-!
## C. Pseudospheres
-/

section Pseudosphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ} [NeZero c] {n : ℕ} [Fact (finrank ℝ V = n + 1)]

/-- The pseudosphere of `c` is an analytic quadric, through its inclusion. -/
lemma isQuadricImmersion_coe_pseudosphere :
    IsQuadricImmersion (𝓡 n) ω ((↑) : pseudosphere V c → V) c :=
  .of_injective contMDiff_coe_pseudosphere (NeZero.ne c) inner_coe_pseudosphere
    injective_mvfderiv_subtypeVal_pseudosphere
    (by rw [Fact.out (p := finrank ℝ V = n + 1), finrank_euclideanSpace_fin])

variable (V c n) in
/-- The metric of the pseudosphere `⟪v, v⟫ = c`, induced by its inclusion in `V`; it is the
global instance on the tangent spaces of `pseudosphere V c`. -/
@[expose] noncomputable def pseudosphere.metric :
    PseudoRiemannianMetric (𝓡 n) ∞ (pseudosphere V c) :=
  (isQuadricImmersion_coe_pseudosphere.of_le (m := ∞) le_top).metric

/-- The metric `pseudosphere.metric` on each tangent space of `pseudosphere V c`. -/
noncomputable instance pseudosphere.instPseudoInnerProductSpaceTangentSpace
    (x : pseudosphere V c) : PseudoInnerProductSpace ℝ (TangentSpace (𝓡 n) x) :=
  (pseudosphere.metric V c n).toPseudoInnerProductSpace x

/-- The metric of `pseudosphere V c` is smooth. -/
instance pseudosphere.instIsContMDiffPseudoRiemannianBundle :
    IsContMDiffPseudoRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : pseudosphere V c → Type _) :=
  ⟨(pseudosphere.metric V c n).pseudoInner, (pseudosphere.metric V c n).contMDiff, fun _ _ _ ↦ rfl⟩

section Isometric

attribute [local instance] tangentPseudoInnerProductSpace

/-- The inclusion of the pseudosphere is an isometric immersion. -/
lemma isIsometricImmersion_coe_pseudosphere :
    IsIsometricImmersion (𝓡 n) 𝓘(ℝ, V) ∞ ((⟨(↑), contMDiff_coe_pseudosphere⟩ :
      C^1⟮(𝓡 n), pseudosphere V c; 𝓘(ℝ, V), V⟯) : pseudosphere V c → V) :=
  (isQuadricImmersion_coe_pseudosphere.of_le (m := ∞) le_top).isIsometricImmersion_metric

end Isometric

/-- The index of a pseudosphere is `index V - [c < 0]`. -/
lemma index_coe_pseudosphere (x : pseudosphere V c) :
    index (𝓡 n) x = PseudoInnerProductSpace.index V - if c < 0 then 1 else 0 :=
  isQuadricImmersion_coe_pseudosphere.index_eq_sub isIsometricImmersion_coe_pseudosphere x

/-- The coindex of a pseudosphere is `coindex V - [0 < c]`. -/
lemma coindex_coe_pseudosphere (x : pseudosphere V c) :
    coindex (𝓡 n) x = PseudoInnerProductSpace.coindex V - if 0 < c then 1 else 0 :=
  isQuadricImmersion_coe_pseudosphere.coindex_eq_sub isIsometricImmersion_coe_pseudosphere x

/-- A pseudosphere of `c < 0` in a Lorentzian space is Lorentzian: in Minkowski space, de Sitter
space. -/
lemma isLorentzian_coe_pseudosphere_of_neg (hc : c < 0)
    (hV : PseudoInnerProductSpace.coindex V = 1) : IsLorentzian (𝓡 n) (pseudosphere V c) := by
  refine ⟨fun x ↦ ?_⟩
  rw [coindex_coe_pseudosphere, hV]
  simp [not_lt.mpr hc.le]

/-- A pseudosphere of `c > 0` in a space of coindex two is Lorentzian: anti-de Sitter space. -/
lemma isLorentzian_coe_pseudosphere_of_pos (hc : 0 < c)
    (hV : PseudoInnerProductSpace.coindex V = 2) : IsLorentzian (𝓡 n) (pseudosphere V c) := by
  refine ⟨fun x ↦ ?_⟩
  rw [coindex_coe_pseudosphere, hV]
  simp [hc]

/-- A pseudosphere of `c < 0` in a space of index one is Riemannian: the two-sheeted
hyperboloid. -/
lemma index_coe_pseudosphere_eq_zero_of_neg (hc : c < 0)
    (hV : PseudoInnerProductSpace.index V = 1) (x : pseudosphere V c) : index (𝓡 n) x = 0 := by
  rw [index_coe_pseudosphere, hV]
  simp [hc]

open CovariantDerivative


/-- A pseudosphere has constant curvature `1 / c` (O'Neill, Proposition 4.29). -/
lemma hasConstantCurvature_pseudoLeviCivitaConnection_pseudosphere :
    (pseudoLeviCivitaConnection (𝓡 n) (pseudosphere V c)).HasConstantCurvature c⁻¹ :=
  isQuadricImmersion_coe_pseudosphere.hasConstantCurvature isIsometricImmersion_coe_pseudosphere
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)

/-- Scalar curvature of a pseudosphere: `scal = n (n - 1) / c`. -/
lemma scalarCurvature_pseudoLeviCivitaConnection_pseudosphere (x : pseudosphere V c) :
    (pseudoLeviCivitaConnection (𝓡 n) (pseudosphere V c)).scalarCurvature x = n * (n - 1) / c := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_pseudosphere.scalarCurvature_eq
    isIsometricImmersion_coe_pseudosphere
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) x

/-- The Einstein tensor of a pseudosphere is `-((n - 1)(n - 2) / (2c)) g`. -/
lemma einsteinTensor_pseudoLeviCivitaConnection_pseudosphere (x : pseudosphere V c) :
    (pseudoLeviCivitaConnection (𝓡 n) (pseudosphere V c)).einsteinTensor x =
      (-(((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c))) • PseudoInnerProductSpace.pseudoInnerSL := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_pseudosphere.einsteinTensor_eq
    isIsometricImmersion_coe_pseudosphere
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) x

/-- A pseudosphere is an Einstein space, `Ric = ((n - 1) / c) g`. -/
lemma isEinstein_pseudosphere :
    IsEinstein (𝓡 n) (pseudosphere V c) (c⁻¹ * ((n : ℝ) - 1)) := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_pseudosphere.isEinstein
    isIsometricImmersion_coe_pseudosphere

/-- A pseudosphere satisfies `G + Λ g = 0` with `Λ = (n - 1)(n - 2) / (2c)`. -/
lemma satisfiesEinstein_pseudosphere (κ : ℝ) :
    SatisfiesEinstein (𝓡 n) (pseudosphere V c) (((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c)) κ 0 := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_pseudosphere.satisfiesEinstein
    isIsometricImmersion_coe_pseudosphere κ

/-- A sheet of a pseudosphere solves the vacuum equation: the open subset `{x | ⟪x, e⟫ < 0}` of
the pseudosphere of `c` is a quadric (`IsQuadricImmersion.restrict`), so its induced metric
satisfies `G + Λ g = 0` with `Λ = (n - 1)(n - 2) / (2c)`, for every `c ≠ 0`, every `e` and every
signature. In `F × ℝ`, of index one, with `c < 0` the sheet is hyperbolic space
(`index_hyperbolic`). -/
lemma satisfiesEinstein_pseudosphere_sheet (e : V) (κ : ℝ) :
    letI h := (isQuadricImmersion_coe_pseudosphere (V := V) (c := c) (n := n)).restrict
      (pseudosphere.sheet e) |>.of_le (m := ∞) le_top
    letI := h.metric.toPseudoInnerProductSpace
    letI := Bundle.ContMDiffPseudoRiemannianMetric.instIsContMDiffPseudoRiemannianBundle h.metric
    SatisfiesEinstein (𝓡 n) (pseudosphere.sheet (c := c) e)
      (((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c)) κ 0 := by
  let h := (isQuadricImmersion_coe_pseudosphere (V := V) (c := c) (n := n)).restrict
    (pseudosphere.sheet e) |>.of_le (m := ∞) le_top
  let _ := h.metric.toPseudoInnerProductSpace
  let _ := Bundle.ContMDiffPseudoRiemannianMetric.instIsContMDiffPseudoRiemannianBundle h.metric
  simpa [finrank_euclideanSpace_fin] using h.satisfiesEinstein h.isIsometricImmersion_metric κ

end Pseudosphere

/-!
## D. de Sitter, anti-de Sitter and hyperbolic space
-/

section Spacetimes

open CovariantDerivative

variable (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {c : ℝ} [NeZero c] {n : ℕ}

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- de Sitter space is Lorentzian: the pseudosphere of `c < 0` in Minkowski space `ℝ × F`. -/
lemma isLorentzian_deSitter [FiniteDimensional ℝ F] [Fact (finrank ℝ (ℝ × F) = n + 1)]
    (hc : c < 0) : IsLorentzian (𝓡 n) (pseudosphere (ℝ × F) c) :=
  isLorentzian_coe_pseudosphere_of_neg hc (by rw [coindex_prodDiff, finrank_self])

/-- Anti-de Sitter space is Lorentzian: the pseudosphere of `c > 0` in `F × G`, of coindex
`finrank F = 2`. -/
lemma isLorentzian_antiDeSitter [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [Fact (finrank ℝ (F × G) = n + 1)] (hF : finrank ℝ F = 2) (hc : 0 < c) :
    IsLorentzian (𝓡 n) (pseudosphere (F × G) c) :=
  isLorentzian_coe_pseudosphere_of_pos hc (by rw [coindex_prodDiff, hF])

variable [Fact (finrank ℝ (F × ℝ) = n + 1)] (e : F × ℝ)

/-- Hyperbolic space is Riemannian: a sheet `{x | ⟪x, e⟫ < 0}` of the pseudosphere of `c < 0`
in `F × ℝ`, of index one, with the metric induced through `F × ℝ`. -/
lemma index_hyperbolic [FiniteDimensional ℝ F] (hc : c < 0)
    (x : pseudosphere.sheet (c := c) e) :
    letI := (isQuadricImmersion_coe_pseudosphere (V := F × ℝ) (c := c) (n := n)).restrict
      (pseudosphere.sheet e) |>.of_le (m := ∞) le_top |>.metric |>.toPseudoInnerProductSpace
    index (𝓡 n) x = 0 := by
  let h := (isQuadricImmersion_coe_pseudosphere (V := F × ℝ) (c := c) (n := n)).restrict
    (pseudosphere.sheet e) |>.of_le (m := ∞) le_top
  let _ := h.metric.toPseudoInnerProductSpace
  rw [h.index_eq_sub h.isIsometricImmersion_metric x, index_prodDiff, finrank_self]
  simp [hc]

end Spacetimes

/-!
## E. Round spheres
-/

section Sphere

open CovariantDerivative

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)]

/-- The round `n`-sphere of radius `a` solves the vacuum equation: its metric satisfies
`G + Λ g = 0` with `Λ = (n - 1)(n - 2) / (2a²)`. -/
lemma satisfiesEinstein_smul_coe_sphere {a : ℝ} (ha : a ≠ 0) (κ : ℝ) :
    letI h := isQuadricImmersion_smul_coe_sphere (V := V) (n := n) ha
    letI := h.metric.toPseudoInnerProductSpace
    letI := Bundle.ContMDiffPseudoRiemannianMetric.instIsContMDiffPseudoRiemannianBundle h.metric
    SatisfiesEinstein (𝓡 n) (Metric.sphere (0 : V) 1)
      (((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * a ^ 2)) κ 0 := by
  let h := isQuadricImmersion_smul_coe_sphere (V := V) (n := n) ha
  let _ := h.metric.toPseudoInnerProductSpace
  let _ := Bundle.ContMDiffPseudoRiemannianMetric.instIsContMDiffPseudoRiemannianBundle h.metric
  simpa [finrank_euclideanSpace_fin] using h.satisfiesEinstein h.isIsometricImmersion_metric κ

/-- The round unit `n`-sphere is an Einstein space, `Ric = (n - 1) g`. -/
lemma isEinstein_sphere :
    IsEinstein (𝓡 n) (Metric.sphere (0 : V) 1) ((n : ℝ) - 1) := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_sphere.isEinstein
    isIsometricImmersion_coe_sphere

/-- The round unit `n`-sphere satisfies `G + Λ g = 0` with `Λ = (n - 1)(n - 2) / 2`. -/
lemma satisfiesEinstein_sphere (κ : ℝ) :
    SatisfiesEinstein (𝓡 n) (Metric.sphere (0 : V) 1) (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) κ 0 := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_sphere.satisfiesEinstein
    isIsometricImmersion_coe_sphere κ

end Sphere

end PseudoRiemannian
