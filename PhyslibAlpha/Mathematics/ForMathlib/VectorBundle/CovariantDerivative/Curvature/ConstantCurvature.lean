/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Scalar
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Sectional
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Symmetries
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tangent

/-!
# Sectional curvature determines the curvature tensor

For a torsion-free metric connection, in every signature, the sectional curvatures of the
nondegenerate planes at a point determine the curvature tensor there (O'Neill, Proposition 3.41
and Corollary 3.42).

## i. Overview

In particular constant curvature `K`, every nondegenerate plane having
sectional curvature `K`, is the curvature formula `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` (O'Neill,
Corollary 3.43), which contracts to `Ric = (n - 1) K g` and `scal = n (n - 1) K`; and the curvature
vanishes exactly when every nondegenerate plane is flat (O'Neill, Proposition 3.41).

The proof follows O'Neill. The difference `F` of the lowered curvature and the lowered
constant-curvature tensor is curvaturelike: alternating in its first and last pairs, cyclic in its
first three slots, and symmetric by pairs (O'Neill, Proposition 3.36). On a nondegenerate plane
`F(v, w, w, v) = 0`. In an indefinite signature degenerate planes exist, and `F(v, w, w, v) = 0`
is extended to them by approximation (O'Neill, Lemma 3.40): along the line from `(v, w)` to a
nondegenerate pair, `Q = ⟪v, v⟫⟪w, w⟫ - ⟪v, w⟫²` is a nonzero polynomial, so its zeros are
isolated and continuity concludes. Two polarizations and the first Bianchi identity then give
`F = 0`. In dimension at most one every pair is dependent and both sides vanish.

## ii. Key results

* `CovariantDerivative.inner_curvatureTensor_eq_of_hasConstantCurvatureAt`: for any connection,
  constant curvature `K` on the nondegenerate planes gives
  `⟪R(v, w)w, v⟫ = K (⟪v, v⟫⟪w, w⟫ - ⟪v, w⟫²)` on every pair (O'Neill, Lemma 3.40).

For a torsion-free metric connection:
* `CovariantDerivative.IsPseudoMetricCompatible.curvatureTensor_eq_of_hasConstantCurvatureAt`,
  `CovariantDerivative.IsPseudoMetricCompatible.hasConstantCurvatureAt_iff_curvatureTensor_eq`,
  `CovariantDerivative.IsPseudoMetricCompatible.hasConstantCurvature_iff_curvatureTensor_eq`:
  constant curvature `K` is the curvature formula `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` (O'Neill,
  Corollary 3.43).
* `CovariantDerivative.IsPseudoMetricCompatible.ricci_eq_of_hasConstantCurvatureAt`,
  `CovariantDerivative.IsPseudoMetricCompatible.scalarCurvature_eq_of_hasConstantCurvatureAt`:
  `Ric = (n - 1) K g` and `scal = n (n - 1) K`.
* `IsPseudoMetricCompatible.curvatureTensor_eq_zero_iff_sectionalCurvature_eq_zero`:
  flat exactly when every nondegenerate plane has zero sectional curvature (O'Neill,
  Proposition 3.41).

## iii. Table of contents

- A. Sectional curvature determines the curvature tensor

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Propositions 3.36 and 3.41, Lemma 3.40, Corollaries 3.42 and 3.43).
-/

/-!
## A. Sectional curvature determines the curvature tensor
-/

public section

open Bundle Filter Topology
open scoped Manifold ContDiff

namespace CovariantDerivative

section Numerator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- **Constant curvature on every pair** (O'Neill, Lemma 3.40): if every nondegenerate plane at
`x` has sectional curvature `K`, then `⟪R(v, w)w, v⟫ = K (⟪v, v⟫⟪w, w⟫ - ⟪v, w⟫²)` for every pair,
degenerate ones included, in every signature. Neither metric compatibility nor torsion-freeness
is used. -/
lemma inner_curvatureTensor_eq_of_hasConstantCurvatureAt {K : ℝ} {x : M}
    (h : cov.HasConstantCurvatureAt K x) (v w : TangentSpace I x) :
    pseudoInner ℝ (cov.curvatureTensor x v w w) v =
      K * (pseudoInner ℝ v v * pseudoInner ℝ w w - pseudoInner ℝ v w ^ 2) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨G, hG⟩ : ∃ G : TangentSpace I x → TangentSpace I x → ℝ, ∀ a b,
      G a b = pseudoInner ℝ (cov.curvatureTensor x a b b) a -
        K * (pseudoInner ℝ a a * pseudoInner ℝ b b - pseudoInner ℝ a b ^ 2) :=
    ⟨_, fun _ _ ↦ rfl⟩
  -- the defect `G` vanishes on nondegenerate pairs
  have hnd (v w : TangentSpace I x) (hvw : pseudoInner ℝ v v * pseudoInner ℝ w w -
    pseudoInner ℝ v w ^ 2 ≠ 0) : G v w = 0 := by
    have hs := h v w hvw
    rw [sectionalCurvature, div_eq_iff hvw] at hs
    rw [hG, hs, sub_self]
  -- and on degenerate ones, by approximation
  suffices hG0 : G v w = 0 by
    rw [hG, sub_eq_zero] at hG0
    exact hG0
  by_cases hdim : 2 ≤ Module.finrank ℝ (TangentSpace I x)
  · -- an orthogonal basis provides a nondegenerate pair `(a, c)`
    obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
      (K := ℝ) (B := (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ)
        (E := TangentSpace I x)).toBilinForm)
      (LinearMap.BilinForm.isSymm_iff.mp PseudoInnerProductSpace.toBilinForm_isSymm)
    have hnd' := PseudoInnerProductSpace.toBilinForm_nondegenerate (E := TangentSpace I x)
    let i₀ : Fin (Module.finrank ℝ (TangentSpace I x)) := ⟨0, by omega⟩
    let i₁ : Fin (Module.finrank ℝ (TangentSpace I x)) := ⟨1, by omega⟩
    have hself (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        pseudoInner ℝ (b i) (b i) ≠ 0 := fun h0 ↦
      hb.not_isOrtho_basis_self_of_separatingLeft hnd'.1 i
        ((PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) (b i) (b i)).trans h0)
    have h₀₁ : pseudoInner ℝ (b i₀) (b i₁) = 0 :=
      (PseudoInnerProductSpace.pseudoInnerSL_apply (𝕜 := ℝ) (b i₀) (b i₁)).symm.trans
        (hb (by simp [i₀, i₁, Fin.ext_iff] : i₀ ≠ i₁))
    -- along the line from `(v, w)` to `(b i₀, b i₁)`, `Q` is a nonzero polynomial
    let q : ℝ → ℝ := fun t ↦
      pseudoInner ℝ (v + t • (b i₀ - v)) (v + t • (b i₀ - v)) *
          pseudoInner ℝ (w + t • (b i₁ - w)) (w + t • (b i₁ - w)) -
        pseudoInner ℝ (v + t • (b i₀ - v)) (w + t • (b i₁ - w)) ^ 2
    let g : ℝ → ℝ := fun t ↦
      G (v + t • (b i₀ - v)) (w + t • (b i₁ - w))
    have hq : AnalyticOnNhd ℝ q Set.univ := by
      intro t _
      simp only [q, pseudoInner_add_left,
        pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right]
      fun_prop
    have hg : Continuous g := by
      simp only [g, hG, map_add, map_smul, add_apply, smul_apply,
        pseudoInner_add_left, pseudoInner_add_right,
        real_pseudoInner_smul_left, pseudoInner_smul_right]
      fun_prop
    have hq1 : q 1 ≠ 0 := by
      simp only [q, one_smul, add_sub_cancel, h₀₁]
      simpa using mul_ne_zero (hself i₀) (hself i₁)
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), q t ≠ 0 := by
      rcases (hq 0 (Set.mem_univ 0)).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
      · exact absurd (hq.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (Set.mem_univ 0) h0 (Set.mem_univ 1)) hq1
      · exact h0
    have hlim₁ : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 (g 0)) :=
      (hg.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim₂ : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with t ht
      exact (hnd _ _ ht).symm
    have h0 := tendsto_nhds_unique hlim₁ hlim₂
    simpa [g] using h0
  · -- in dimension at most one, `v` and `w` are dependent
    obtain ⟨e, he⟩ := finrank_le_one_iff.mp (by omega : Module.finrank ℝ (TangentSpace I x) ≤ 1)
    obtain ⟨s, rfl⟩ := he v
    obtain ⟨r, rfl⟩ := he w
    rw [hG]
    simp only [map_smul, smul_apply, cov.curvatureTensor_self, smul_zero, zero_apply,
      pseudoInner_zero_left, real_pseudoInner_smul_left,
      pseudoInner_smul_right]
    ring

end Numerator

end CovariantDerivative

namespace CovariantDerivative.IsPseudoMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The curvature of constant curvature (O'Neill, Corollary 3.43): for a torsion-free metric
connection, if every nondegenerate plane at `x` has sectional curvature `K`, then
`R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` at `x`, in every signature. -/
lemma curvatureTensor_eq_of_hasConstantCurvatureAt (hcov : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) {K : ℝ} {x : M} (h : cov.HasConstantCurvatureAt K x)
    (u v w : TangentSpace I x) :
    cov.curvatureTensor x u v w = K • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  -- the lowered difference of the curvature and the constant-curvature tensor
  obtain ⟨F, hF⟩ : ∃ F : TangentSpace I x → TangentSpace I x → TangentSpace I x →
      TangentSpace I x → ℝ, ∀ a b c d, F a b c d = pseudoInner ℝ (cov.curvatureTensor x a b c) d -
        K * (pseudoInner ℝ b c * pseudoInner ℝ a d - pseudoInner ℝ a c * pseudoInner ℝ b d) :=
    ⟨_, fun _ _ _ _ ↦ rfl⟩
  -- the symmetries of a curvaturelike function (O'Neill, Proposition 3.36)
  have F1 (a b c d : TangentSpace I x) : F a b c d = -F b a c d := by
    rw [hF, hF, cov.curvatureTensor_swap x a b]
    simp only [neg_apply, pseudoInner_neg_left]
    ring
  have F2 (a b c d : TangentSpace I x) : F a b c d = -F a b d c := by
    rw [hF, hF, hcov.inner_curvatureTensor x a b c d,
      real_pseudoInner_comm (cov.curvatureTensor x a b d) c,
      real_pseudoInner_comm c b, real_pseudoInner_comm c a,
      real_pseudoInner_comm d b, real_pseudoInner_comm d a]
    ring
  have F3 (a b c d : TangentSpace I x) : F a b c d + F b c a d + F c a b d = 0 := by
    have hb := congrArg (fun t ↦ pseudoInner ℝ t d) (cov.curvatureTensor_firstBianchi ht x a b c)
    simp only [pseudoInner_add_left,
      pseudoInner_zero_left] at hb
    rw [hF, hF, hF, real_pseudoInner_comm a c, real_pseudoInner_comm a b,
      real_pseudoInner_comm b c]
    linear_combination hb
  have F4 (a b c d : TangentSpace I x) : F a b c d = F c d a b := by
    rw [hF, hF, hcov.inner_curvatureTensor_pair_swap ht x a b c d,
      real_pseudoInner_comm c b, real_pseudoInner_comm c a,
      real_pseudoInner_comm d b, real_pseudoInner_comm d a]
    ring
  -- `F(v, w, w, v)` vanishes on every pair (O'Neill, Lemma 3.40)
  have F0 (v w : TangentSpace I x) : F v w w v = 0 := by
    rw [hF, inner_curvatureTensor_eq_of_hasConstantCurvatureAt h v w, real_pseudoInner_comm v w]
    ring
  -- polarizations (O'Neill, proof of Proposition 3.41, steps (2) and (3))
  have step2 (v w y : TangentSpace I x) : F v w y v = 0 := by
    have hexp : F v (w + y) (w + y) v = F v w w v + F v w y v + F v y w v + F v y y v := by
      simp only [hF, map_add, add_apply, pseudoInner_add_left,
        pseudoInner_add_right]
      ring
    have hsym : F v y w v = F v w y v := by
      rw [F4 v y w v, F1 w v v y, F2 v w v y, neg_neg]
    linarith [F0 v (w + y), F0 v w, F0 v y]
  have step3 (v w y z : TangentSpace I x) : F v w y z = -F z w y v := by
    have hexp : F (v + z) w y (v + z) = F v w y v + F v w y z + F z w y v + F z w y z := by
      simp only [hF, map_add, add_apply, pseudoInner_add_left,
        pseudoInner_add_right]
      ring
    linarith [step2 (v + z) w y, step2 v w y, step2 z w y]
  have cyc (a b c d : TangentSpace I x) : F a b c d = F c a b d := by
    rw [step3 a b c d, F4 d b c a, F2 c a d b, neg_neg]
  have step4 (a b c d : TangentSpace I x) : F a b c d = 0 := by
    linarith [F3 a b c d, cyc a b c d, cyc b c a d]
  refine sub_eq_zero.mp (PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun d ↦ ?_)
  have h4 := step4 u v w d
  rw [hF] at h4
  simp only [pseudoInner_sub_left, real_pseudoInner_smul_left]
  linear_combination h4

/-- Constant curvature is the curvature formula (O'Neill, Corollary 3.43): for a torsion-free
metric connection, every nondegenerate plane at `x` has sectional curvature `K` exactly when
`R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` at `x`. -/
lemma hasConstantCurvatureAt_iff_curvatureTensor_eq (hcov : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) {K : ℝ} {x : M} :
    cov.HasConstantCurvatureAt K x ↔ ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = K • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v) :=
  ⟨hcov.curvatureTensor_eq_of_hasConstantCurvatureAt ht,
    hasConstantCurvatureAt_of_curvatureTensor_eq⟩

/-- For a torsion-free metric connection, constant curvature `K` everywhere is the curvature
formula at every point (O'Neill, Corollary 3.43). -/
lemma hasConstantCurvature_iff_curvatureTensor_eq (hcov : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) {K : ℝ} :
    cov.HasConstantCurvature K ↔ ∀ (x : M) (u v w : TangentSpace I x),
      cov.curvatureTensor x u v w = K • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v) :=
  forall_congr' fun _ ↦ hcov.hasConstantCurvatureAt_iff_curvatureTensor_eq ht

/-- Constant curvature `K` contracts to `Ric = (n - 1) K g`, for a torsion-free metric connection
in every signature. -/
lemma ricci_eq_of_hasConstantCurvatureAt (hcov : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) {K : ℝ} {x : M} (h : cov.HasConstantCurvatureAt K x) :
    cov.ricci x = (K * ((Module.finrank ℝ E : ℝ) - 1)) • PseudoInnerProductSpace.pseudoInnerSL :=
  ricci_eq_of_curvatureTensor_eq (hcov.curvatureTensor_eq_of_hasConstantCurvatureAt ht h)

/-- Constant curvature `K` has scalar curvature `n (n - 1) K` in dimension `n`, for a
torsion-free metric connection. -/
lemma scalarCurvature_eq_of_hasConstantCurvatureAt (hcov : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) {K : ℝ} {x : M} (h : cov.HasConstantCurvatureAt K x) :
    cov.scalarCurvature x = K * Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) :=
  scalarCurvature_eq_of_curvatureTensor_eq (hcov.curvatureTensor_eq_of_hasConstantCurvatureAt ht h)

/-- A torsion-free metric connection is flat at a point exactly when every nondegenerate plane
there has zero sectional curvature (O'Neill, Proposition 3.41), in every signature. -/
lemma curvatureTensor_eq_zero_iff_sectionalCurvature_eq_zero (hcov : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) {x : M} :
    cov.curvatureTensor x = 0 ↔ ∀ v w : TangentSpace I x,
      pseudoInner ℝ v v * pseudoInner ℝ w w - pseudoInner ℝ v w ^ 2 ≠ 0 →
        cov.sectionalCurvature x v w = 0 := by
  rw [← hasConstantCurvatureAt_iff, hcov.hasConstantCurvatureAt_iff_curvatureTensor_eq ht]
  constructor
  · intro h0 u v w
    simp [h0]
  · intro h0
    ext u v w
    simp [h0 u v w]

end CovariantDerivative.IsPseudoMetricCompatible
