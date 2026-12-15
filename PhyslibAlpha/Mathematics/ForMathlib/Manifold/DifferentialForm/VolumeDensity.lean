/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.VectorBundle.Riemannian
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Multipliers
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Matrix.SesquilinearForm
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Density

/-!
# The volume density of a field of bilinear forms

A field `g` of bilinear forms on the tangent spaces of `M`, of any signature, has the *volume
density* `Module.Density.ofBilin (g x)` at every point, `b ↦ √|det (g x (b i) (b j))|` on tangent
frames: a density field in the sense of `Manifold.densityIntegral`, the frame reading of the
volume element of a metric (O'Neill 7.19).

## i. Overview

This file computes it on special frames and proves
that its chart density is as regular as `g` at the points where `g` is nondegenerate.

* `Manifold.volumeDensity`: the volume density of `g`.

**Implementation notes**

No symmetry, nondegeneracy or sign of `g` is asked: the Gram identity uses none. The frame
values need a basis of the tangent space indexed by `Fin n`, as under `[FiniteDimensional ℝ E]`
and `[Fact (finrank ℝ E = n)]`, off which the density is `0`. Smoothness of the chart density
asks nondegeneracy at the point, as `√|·|` is not differentiable at `0` (the smooth field
`t dx²` on `ℝ` has volume density `√|t|`); only `IsManifold I 1 M` is asked, the section
predicate being read in the trivialization at the point.

## ii. Key results

* `Manifold.volumeDensity_eq_abs_det_mul`: the Gram identity on the model basis.
* `Manifold.volumeDensity_ne_zero_iff`: it is nonzero on `b` iff `b` is linearly independent and
  `g x` is nondegenerate; `Manifold.volumeDensity_pos` for a Riemannian metric.
* `Manifold.volumeDensity_eq_one`: it is `1` on an orthonormal frame of any signature.
* `Manifold.volumeDensity_pullback`: its pullback along a fibrewise map is the volume density of
  the pulled-back form; in particular isometries preserve it.
* `Manifold.continuousWithinAt_chartDensity_volumeDensity`,
  `Manifold.contDiffWithinAt_chartDensity_volumeDensity`: its chart density at the chart centre is
  continuous for `g` continuous, and `C^k`, `k = ω` included, for `g` of class `C^k` and
  nondegenerate at the point.

## iii. Table of contents

- A. The volume density of a field of bilinear forms

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 7.18 and Lemma 7.19.
* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1.5 and
  10.1.6.
-/

/-!
## A. The volume density of a field of bilinear forms
-/

@[expose] public section

open Set Module Function Bundle
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The *volume density* of a field of bilinear forms of any signature: at `x`, the volume
density `Module.Density.ofBilin` of `g x`, `b ↦ √|det (g x (b i) (b j))|` on tangent frames
(`Manifold.volumeDensity_apply`). No symmetry or nondegeneracy is asked. -/
def Manifold.volumeDensity (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) : Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n) :=
  Module.Density.ofBilin (g x).toLinearMap₁₂

/-- On a tangent frame `b`, the volume density is `√|det (g x (b i) (b j))|`, once the tangent
space has a basis indexed by `Fin n` (in particular under `[FiniteDimensional ℝ E]` and
`[Fact (finrank ℝ E = n)]`); otherwise it is `0`. -/
@[simp]
lemma Manifold.volumeDensity_apply
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    [Nonempty (Basis (Fin n) ℝ (TangentSpace I x))] (b : Fin n → TangentSpace I x) :
    Manifold.volumeDensity I g x b = √|(Matrix.of fun i j ↦ g x (b i) (b j)).det| :=
  Module.Density.ofBilin_apply _ b

/-- Compute a volume density on a frame written in the model space. -/
@[simp]
lemma Manifold.volumeDensity_apply_model
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    [Nonempty (Basis (Fin n) ℝ E)] (b : Fin n → E) :
    Manifold.volumeDensity I g x b = √|(Matrix.of fun i j ↦ g x (b i) (b j)).det| :=
  Module.Density.ofBilin_apply (V := E) _ b

/-- The volume density is nonnegative. -/
lemma Manifold.volumeDensity_nonneg
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (b : Fin n → TangentSpace I x) : 0 ≤ Manifold.volumeDensity I g x b := by
  rcases isEmpty_or_nonempty (Basis (Fin n) ℝ (TangentSpace I x)) with h | h
  · rw [Module.Density.apply_eq_zero_of_isEmpty]
  · rw [Manifold.volumeDensity, Module.Density.ofBilin_apply]
    exact Real.sqrt_nonneg _

/-- The Gram identity: on a frame `b`, the volume density is `|det_e b|` times `√|det G|`, where
`G` is the matrix of `g x` on the model basis `e`. -/
lemma Manifold.volumeDensity_eq_abs_det_mul [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n)]
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) (b : Fin n → E) :
    Manifold.volumeDensity I g x b =
      |(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).det b| *
        √|(LinearMap.toMatrix₂ (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) (g x).toLinearMap₁₂).det| :=
  (Manifold.volumeDensity_apply I g x b).trans
    ((congrArg (fun t : ℝ ↦ √|t|) (LinearMap.det_of_apply_eq (g x).toLinearMap₁₂
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) b b)).trans (by
        rw [mul_right_comm, abs_mul, Real.sqrt_mul (abs_nonneg _), abs_mul_self,
          Real.sqrt_mul_self_eq_abs]
        rfl))

/-- The volume density is nonzero on `b` exactly when `b` is linearly independent and `g x` is
nondegenerate. -/
lemma Manifold.volumeDensity_ne_zero_iff [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n)]
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (b : Fin n → TangentSpace I x) :
    Manifold.volumeDensity I g x b ≠ 0 ↔
      LinearIndependent ℝ b ∧ ∀ v : TangentSpace I x, (∀ w, g x v w = 0) → v = 0 :=
  (Iff.of_eq (congrArg (· ≠ 0) (Manifold.volumeDensity_eq_abs_det_mul I g x b))).trans
    (mul_ne_zero_iff.trans (and_congr (abs_ne_zero.trans (isUnit_iff_ne_zero.symm.trans
      ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).is_basis_iff_det.symm.trans
        ⟨And.left, fun h ↦ ⟨h, LinearIndependent.span_eq_top_of_card_eq_finrank' (V := E) h
          ((Fintype.card_fin n).trans (Fact.out : finrank ℝ E = n).symm)⟩⟩)))
      (Real.sqrt_ne_zero'.trans (abs_pos.trans (LinearMap.separatingLeft_iff_det_ne_zero
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))).symm))))

/-- On an orthogonal frame the volume density is `√|∏ g (b i) (b i)|`. -/
lemma Manifold.volumeDensity_eq_sqrt_prod
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    [Nonempty (Basis (Fin n) ℝ (TangentSpace I x))] (b : Fin n → TangentSpace I x)
    (hb : ∀ i j, i ≠ j → g x (b i) (b j) = 0) :
    Manifold.volumeDensity I g x b = √|∏ i, g x (b i) (b i)| := by
  have hdiag : (Matrix.of fun i j ↦ g x (b i) (b j)) = Matrix.diagonal fun i ↦ g x (b i) (b i) :=
    Matrix.ext fun i j ↦ by
      by_cases h : i = j
      · subst h
        simp
      · simp [Matrix.diagonal_apply_ne _ h, hb i j h]
  rw [Manifold.volumeDensity_apply, hdiag, Matrix.det_diagonal]

/-- An orthonormal frame of any signature (`g (b i) (b j) = ε i δ_ij`, `|ε i| = 1`) has volume
`1`. -/
lemma Manifold.volumeDensity_eq_one
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    [Nonempty (Basis (Fin n) ℝ (TangentSpace I x))] (b : Fin n → TangentSpace I x)
    (ε : Fin n → ℝ)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) (hε : ∀ i, |ε i| = 1) :
    Manifold.volumeDensity I g x b = 1 := by
  rw [Manifold.volumeDensity_eq_sqrt_prod I g x b fun i j h ↦ by rw [hb, ite_eq_right h]]
  simp [hb, Finset.abs_prod, hε]

/-- The volume density is natural: its pullback along a fibrewise linear map `D x` is the volume
density of any field `g'` with `g' x u w = g (f x) (D x u) (D x w)`; at `D = mfderiv f`, an
isometry carries volume densities to volume densities. The target tangent space is asked to have
a basis indexed by `Fin n`; the source need not. -/
lemma Manifold.volumeDensity_pullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (g : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) {f : M → N}
    (D : Π x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x))
    (g' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {x : M}
    [Nonempty (Basis (Fin n) ℝ (TangentSpace J (f x)))]
    (hg : ∀ u w : TangentSpace I x, g (f x) (D x u) (D x w) = g' x u w) :
    (Manifold.volumeDensity (n := n) J g (f x)).comap
        (D x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) =
      Manifold.volumeDensity I g' x := by
  rw [Manifold.volumeDensity, Manifold.volumeDensity, ← Module.Density.ofBilin_compl₁₂]
  exact congrArg Module.Density.ofBilin (LinearMap.ext₂ hg)

/-- For a Riemannian metric on `TM`, with no continuity asked, the volume density is positive on
every basis. -/
lemma Manifold.volumeDensity_pos [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n)] (G : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (x : M) {b : Fin n → TangentSpace I x} (hb : LinearIndependent ℝ b) :
    0 < Manifold.volumeDensity I G.inner x b :=
  (Manifold.volumeDensity_nonneg I _ x b).lt_of_ne
    (((Manifold.volumeDensity_ne_zero_iff I G.inner x b).2 ⟨hb, fun v hv ↦
      Classical.byContradiction fun h ↦ (G.pos x v h).ne' (hv v)⟩).symm)

/-- At a point of the chart at `x`, the chart density of the volume density is `√|det A|`, `A` the
matrix of the reading of `g` in the trivialization at `x` on the model basis. -/
lemma Manifold.chartDensity_volumeDensity_eq [IsManifold I 1 M] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n)] (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {x : M} {z : E} (hz : z ∈ (extChartAt I x).target) :
    Manifold.chartDensity I (Manifold.volumeDensity (n := n) I g) x z =
      √|(Matrix.of fun i j ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
          ⟨(extChartAt I x).symm z, g ((extChartAt I x).symm z)⟩).2
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)).det| := by
  simp only [Manifold.chartDensity, Manifold.volumeDensity_apply,
    TangentBundle.bilin_trivializationAt_apply
      (extChartAt_source I x ▸ (extChartAt I x).map_target hz)]
  rfl

/-- If `g` is continuous at `x` as a section of the bundle of bilinear forms, the chart density
of its volume density is continuous at the chart centre, within the model range. No
nondegeneracy is asked. -/
lemma Manifold.continuousWithinAt_chartDensity_volumeDensity [IsManifold I 1 M]
    [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n)]
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hg : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x) :
    ContinuousWithinAt (Manifold.chartDensity I (Manifold.volumeDensity (n := n) I g) x) (range I)
      (extChartAt I x x) :=
  ((Real.continuous_sqrt.comp continuous_abs).continuousAt.comp_continuousWithinAt
    (ContDiffWithinAt.matrix_det (A := fun z ↦ Matrix.of fun i j ↦
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
          ⟨(extChartAt I x).symm z, g ((extChartAt I x).symm z)⟩).2
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)) fun _ _ ↦
      (hg.contDiffWithinAt_bilin_trivializationAt.clm_apply contDiffWithinAt_const).clm_apply
        contDiffWithinAt_const).continuousWithinAt).congr_of_eventuallyEq_of_mem
    (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin x) fun _ hz ↦
      Manifold.chartDensity_volumeDensity_eq I g hz) (mem_range_self _)

/-- If `g` is of class `C^k` at `x` and nondegenerate there, the chart density of its volume
density is `C^k` at the chart centre, within the model range (`k = ω` included). -/
lemma Manifold.contDiffWithinAt_chartDensity_volumeDensity [IsManifold I 1 M]
    [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n)] {k : ℕ∞ω}
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hg : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x)
    (hnd : ∀ v : TangentSpace I x, (∀ w, g x v w = 0) → v = 0) :
    ContDiffWithinAt ℝ k (Manifold.chartDensity I (Manifold.volumeDensity (n := n) I g) x)
      (range I)
      (extChartAt I x x) := by
  have hd : (Matrix.of fun i j ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        ⟨(extChartAt I x).symm (extChartAt I x x),
          g ((extChartAt I x).symm (extChartAt I x x))⟩).2
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)).det ≠ 0 := by
    rw [extChartAt_to_inv x]
    simp only [TangentBundle.bilin_trivializationAt_apply (mem_chart_source H x),
      tangentCoordChange_self (mem_extChartAt_source x)]
    have h0 := (Manifold.volumeDensity_ne_zero_iff I g x
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))).2
        ⟨(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).linearIndependent, hnd⟩
    exact abs_pos.1 (Real.sqrt_ne_zero'.1
      (ne_of_eq_of_ne (Manifold.volumeDensity_apply I g x _).symm h0))
  exact (((ContDiffWithinAt.matrix_det (A := fun z ↦ Matrix.of fun i j ↦
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
          ⟨(extChartAt I x).symm z, g ((extChartAt I x).symm z)⟩).2
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)) fun _ _ ↦
      (hg.contDiffWithinAt_bilin_trivializationAt.clm_apply contDiffWithinAt_const).clm_apply
        contDiffWithinAt_const).norm ℝ hd).sqrt
          (norm_ne_zero_iff.2 hd)).congr_of_eventuallyEq_of_mem
    (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin x) fun _ hz ↦
      Manifold.chartDensity_volumeDensity_eq I g hz) (mem_range_self _)
