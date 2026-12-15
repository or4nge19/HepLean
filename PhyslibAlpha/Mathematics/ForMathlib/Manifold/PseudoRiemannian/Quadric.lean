/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Submanifold
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoSum
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Scalar
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Quadric hypersurfaces

A quadric immersion `ι : M → W` maps a manifold, in codimension one, into a level set
`⟪y, y⟫ = c ≠ 0` of a pseudo-inner product space `W`; it is `C^n` and an immersion in the sense
of differentials (Mathlib's `IsDiffImmersionAt`).

## i. Overview

The position vector is normal, so the image
of `dι` is `(ι x)^⊥`, which is nondegenerate: the induced form `⟪dι u, dι v⟫` is a metric, of
index `index W - [c < 0]` and coindex `coindex W - [0 < c]`.

Every Levi-Civita connection of the induced metric is the tangential part of the ambient
derivative (`CovariantDerivative.IsPseudoLeviCivitaConnection.inner_apply_eq_inner_mvfderiv`), and
the normal part is the second fundamental form `-(g / c) ι`: this is the **Gauss formula**
`D_u (dι Y) = dι (∇_u Y) - (⟪u, Y⟫ / c) ι`. Pairing the curvature with a tangent vector and
applying the Gauss formula at nearby points, the ambient second derivatives cancel by the
derivation identity of the Lie bracket (`VectorField.mvfderiv_mlieBracket`), and what remains is
constant curvature `1 / c`: `R(u, v) w = c⁻¹ (⟪v, w⟫ u - ⟪u, w⟫ v)`. Ricci and scalar curvature
follow (`CovariantDerivative.ricci_eq_of_curvatureTensor_eq`,
`CovariantDerivative.scalarCurvature_eq_of_curvatureTensor_eq`).

Nothing depends on the signature of `W` or on the sign of `c`. Round spheres of radius `a`
(`c = a²` in a Euclidean space, through Mathlib's `Metric.sphere`), de Sitter space (`c < 0` in
Minkowski space of signature `(+, -, …, -)`), anti-de Sitter space (`c > 0` in coindex two) and
hyperbolic space (`c < 0` in index one) are all instances; the last three are pseudospheres
`pseudosphere V c`.

* `PseudoRiemannian.IsQuadricImmersion I n ι c`: `ι : M → W` is a `C^n` immersion of codimension
  one into the quadric `⟪y, y⟫ = c`, `c ≠ 0`.
* `PseudoRiemannian.IsQuadricImmersion.metric`: the induced metric of a smooth quadric.
* `PseudoRiemannian.sphere.metric`: the metric of the round unit sphere, a global instance on the
  tangent spaces of `Metric.sphere (0 : V) 1`.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`.

**Implementation notes**

Theorems about the induced metric take the fibrewise instance
`[∀ x, PseudoInnerProductSpace ℝ (TangentSpace I x)]` with the hypothesis that `ι` is an isometric
immersion (`PseudoRiemannian.IsIsometricImmersion`, O'Neill, Definition 4.42) into `W` with its
constant metric; `IsQuadricImmersion.metric` installs the pullback metric and
`IsQuadricImmersion.isIsometricImmersion_metric` discharges the hypothesis. The isometric
immersion comes before the quadric hypothesis, so that `h.curvatureTensor_eq hι` reads the
bundled map from `hι`.

The unit sphere of a Euclidean space `V` has two carriers, Mathlib's `Metric.sphere (0 : V) 1` with
the instance `PseudoRiemannian.sphere.metric` and `pseudosphere V 1` with
`PseudoRiemannian.pseudosphere.metric`, and the analytic diffeomorphism
`pseudosphere.diffeomorphSphere` between them is not shown to be an isometry.

O'Neill states Lemma 4.27 and Proposition 4.29 for the hyperquadrics of `ℝ^{n+1}_ν`; here `ι` is
any isometric immersion of codimension one into a level set `⟪y, y⟫ = c`, not necessarily
injective.

## ii. Key results

In `PseudoRiemannian.IsQuadricImmersion`:
* `finiteDimensional`, `inner_self_ne_zero`, `contMDiffAt`, `mdifferentiableAt`, `injective`,
  `of_le`: basic API; `of_injective` builds a quadric from injectivity of `dι`.
* `inner_mvfderiv`: the position vector is normal, `⟪ι x, dι u⟫ = 0`.
* `range_mvfderiv`: the image of `dι` is `(ι x)^⊥`; `exists_mvfderiv_eq`,
  `exists_eq_smul_add_mvfderiv` split `W` into normal and tangent parts.
* `eq_zero_of_inner_mvfderiv`: the induced form is nondegenerate.
* `inner_mvfderiv_mvfderiv`: the normal part of `D_u (dι Y)` is `-⟪dι Y, dι u⟫`.
* `smul`: `a • ι` is a quadric immersion into `⟪y, y⟫ = a² c`.
* `inner_metric`, `isIsometricImmersion_metric`: the installed metric makes `ι` isometric.
* `index_add_ite`, `coindex_add_ite`: `index M + [c < 0] = index W` and
  `coindex M + [0 < c] = coindex W`.
* `mvfderiv_cov`: the **Gauss formula**.
* `inner_cov_cov`: second covariant derivatives paired with a tangent vector.
* `curvatureTensor_eq`, `hasConstantCurvature`: `R(u, v) w = c⁻¹ (⟪v, w⟫ u - ⟪u, w⟫ v)`,
  constant curvature `1 / c` (O'Neill, Proposition 4.29).
* `ricci_eq`, `scalarCurvature_eq`: `Ric = ((n - 1) / c) g` and `scal = n (n - 1) / c`.

Round spheres, in `PseudoRiemannian`:
* `isQuadricImmersion_coe_sphere`, `isQuadricImmersion_smul_coe_sphere`: the unit sphere and
  the sphere of radius `a` are quadrics, `c = 1` and `c = a²`.
* `isIsometricImmersion_coe_sphere`, `index_coe_sphere`,
  `hasConstantCurvature_pseudoLeviCivitaConnection_sphere`,
  `scalarCurvature_pseudoLeviCivitaConnection_sphere`: the unit sphere is Riemannian, of constant
  curvature `1` and scalar curvature `n (n - 1)`.
* `index_smul_coe_sphere`, `scalarCurvature_smul_coe_sphere`: the metric of the sphere of radius
  `a` is Riemannian, with scalar curvature `n (n - 1) / a²`.

## iii. Table of contents

- A. Quadric hypersurfaces
- B. The induced metric
- C. Isometric quadrics
- D. The Gauss formula
- E. Curvature
- F. Round spheres

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 4.27, Proposition 4.29 and Definition 4.42.
-/

/-!
## A. Quadric hypersurfaces
-/

open Bundle NormedSpace PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]

@[expose] public section

/-- A _quadric immersion_ `ι : M → W` into a level set `⟪y, y⟫ = c ≠ 0` of a pseudo-inner
product space: a `C^n` map which is an immersion in the sense of differentials, of codimension
one, taking values in the quadric. The round sphere of radius `a` (`c = a²`), de Sitter space
(`c = -ℓ²` in a Lorentzian `W`, of signature `(+, -, …, -)`), anti-de Sitter space and hyperbolic
space are the examples. -/
structure IsQuadricImmersion (n : ℕ∞ω) (ι : M → W) (c : ℝ) : Prop where
  /-- The immersion is `C^n`. -/
  contMDiff : ContMDiff I 𝓘(ℝ, W) n ι
  /-- The differential has a continuous left inverse everywhere (Mathlib's `IsDiffImmersionAt`);
  in finite dimension this is injectivity of `dι` (`IsQuadricImmersion.of_injective`). -/
  isDiffImmersionAt : ∀ x, IsDiffImmersionAt I 𝓘(ℝ, W) ι x
  /-- The quadric is not the null cone. -/
  ne_zero : c ≠ 0
  /-- The image lies on the quadric `⟪y, y⟫ = c`. -/
  inner_self : ∀ x, pseudoInner ℝ (ι x) (ι x) = c
  /-- The codimension is one. -/
  finrank_eq : Module.finrank ℝ W = Module.finrank ℝ E + 1

end

namespace IsQuadricImmersion

variable {I} {n m : ℕ∞ω} {ι : M → W} {c : ℝ}

public section

/-- The ambient space of a quadric immersion is finite-dimensional. -/
lemma finiteDimensional (h : IsQuadricImmersion I n ι c) : FiniteDimensional ℝ W :=
  Module.finite_of_finrank_pos (by rw [h.finrank_eq]; exact Nat.succ_pos _)

/-- A quadric from an injective differential: in finite dimension an injective `dι` has a
continuous left inverse. -/
lemma of_injective (hι : ContMDiff I 𝓘(ℝ, W) n ι) (hc : c ≠ 0)
    (hself : ∀ x, pseudoInner ℝ (ι x) (ι x) = c) (hinj : ∀ x, Function.Injective (mvfderiv I ι x))
    (hdim : Module.finrank ℝ W = Module.finrank ℝ E + 1) : IsQuadricImmersion I n ι c where
  contMDiff := hι
  isDiffImmersionAt x := by
    have : FiniteDimensional ℝ W :=
      Module.finite_of_finrank_pos (by rw [hdim]; exact Nat.succ_pos _)
    exact .of_injective_of_finiteDimensional fun u v huv ↦ hinj x (by
      simp only [mvfderiv, ContinuousLinearMap.comp_apply, huv])
  ne_zero := hc
  inner_self := hself
  finrank_eq := hdim

/-- A `C^n` quadric immersion is `C^m` for `m ≤ n`. -/
lemma of_le (h : IsQuadricImmersion I n ι c) (hmn : m ≤ n) : IsQuadricImmersion I m ι c :=
  { h with contMDiff := h.contMDiff.of_le hmn }

lemma inner_self_ne_zero (h : IsQuadricImmersion I n ι c) (x : M) :
    pseudoInner ℝ (ι x) (ι x) ≠ 0 := by
  rw [h.inner_self]
  exact h.ne_zero

lemma contMDiffAt (h : IsQuadricImmersion I n ι c) (x : M) (hm : m ≤ n) :
    ContMDiffAt I 𝓘(ℝ, W) m ι x :=
  (h.contMDiff x).of_le hm

lemma mdifferentiableAt (h : IsQuadricImmersion I n ι c) (x : M) : MDiffAt ι x :=
  (h.isDiffImmersionAt x).mdifferentiableAt

/-- The differential of a quadric immersion is injective. -/
lemma injective (h : IsQuadricImmersion I n ι c) (x : M) :
    Function.Injective (mvfderiv I ι x) := fun u v huv ↦
  (h.isDiffImmersionAt x).mfderiv_injective (by simpa [mvfderiv] using huv)

/-- The position vector is normal: differentiating `⟪ι, ι⟫ = c` gives `⟪ι x, dι u⟫ = 0`. -/
lemma inner_mvfderiv (h : IsQuadricImmersion I n ι c) (x : M) (u : TangentSpace I x) :
    pseudoInner ℝ (ι x) (mvfderiv I ι x u) = 0 := by
  have hconst : (fun y ↦ pseudoInner ℝ (ι y) (ι y)) = fun _ ↦ c := funext h.inner_self
  have hd := mvfderiv_inner_apply (h.mdifferentiableAt x) (h.mdifferentiableAt x) u
  rw [hconst, mvfderiv_const, zero_apply,
    real_pseudoInner_comm _ (mvfderiv I ι x u)] at hd
  linarith

/-- The tangent space is the orthogonal complement of the position vector: the image of
`dι` is `(ι x)^⊥`, by codimension one. -/
lemma range_mvfderiv [FiniteDimensional ℝ E] (h : IsQuadricImmersion I n ι c) (x : M) :
    (mvfderiv I ι x).range =
        (pseudoInnerSL (𝕜 := ℝ) (E := W)).toBilinForm.orthogonal (ℝ ∙ ι x) := by
  have := h.finiteDimensional
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact range_eq_orthogonal_span_singleton (A := (mvfderiv I ι x).toLinearMap) (h.injective x)
    (h.inner_mvfderiv x) (h.inner_self_ne_zero x) (by rw [h.finrank_eq]; rfl)

/-- Every vector orthogonal to the position vector is tangent. -/
lemma exists_mvfderiv_eq [FiniteDimensional ℝ E] (h : IsQuadricImmersion I n ι c) {x : M}
    {w : W} (hw : pseudoInner ℝ (ι x) w = 0) : ∃ u, mvfderiv I ι x u = w := by
  have hmem : w ∈ (mvfderiv I ι x).range := by
    rw [h.range_mvfderiv x]
    exact mem_orthogonal_span_singleton.mpr hw
  exact hmem

/-- Every vector splits as a multiple of the position vector plus a tangent vector. -/
lemma exists_eq_smul_add_mvfderiv [FiniteDimensional ℝ E] (h : IsQuadricImmersion I n ι c)
    (x : M) (z : W) : ∃ u, z = (pseudoInner ℝ (ι x) z / c) • ι x + mvfderiv I ι x u := by
  have := h.finiteDimensional
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have key := exists_eq_smul_add_of_injective (A := (mvfderiv I ι x).toLinearMap)
    (h.injective x) (h.inner_mvfderiv x) (h.inner_self_ne_zero x)
    (by rw [h.finrank_eq]; rfl) z
  rwa [h.inner_self] at key

/-- The induced form is nondegenerate: `x^⊥` is a nondegenerate hyperplane. -/
lemma eq_zero_of_inner_mvfderiv [FiniteDimensional ℝ E] (h : IsQuadricImmersion I n ι c)
    {x : M} {v : TangentSpace I x}
    (hv : ∀ w, pseudoInner ℝ (mvfderiv I ι x v) (mvfderiv I ι x w) = 0) : v = 0 := by
  refine h.injective x ?_
  rw [map_zero]
  refine eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun z ↦ ?_
  obtain ⟨w, hw⟩ := h.exists_eq_smul_add_mvfderiv x z
  rw [hw, pseudoInner_add_right, pseudoInner_smul_right,
    real_pseudoInner_comm (ι x) _, h.inner_mvfderiv, mul_zero, zero_add, hv]

/-- The normal component of the ambient derivative of a tangent field `dι Y` is the second
fundamental form: `⟪D_u (dι Y), ι x⟫ = -⟪dι Y, dι u⟫`, where `ι` is `C²` at `x`. -/
lemma inner_mvfderiv_mvfderiv [IsManifold I 1 M] (h : IsQuadricImmersion I n ι c) {x : M}
    (hι : ContMDiffAt I 𝓘(ℝ, W) 2 ι x) {Y : Π y, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    pseudoInner ℝ (mvfderiv I (fun y ↦ mvfderiv I ι y (Y y)) x u) (ι x) =
      -pseudoInner ℝ (mvfderiv I ι x (Y x)) (mvfderiv I ι x u) := by
  have hzero : (fun y ↦ pseudoInner ℝ (mvfderiv I ι y (Y y)) (ι y)) = fun _ ↦ 0 :=
    funext fun y ↦ by rw [real_pseudoInner_comm, h.inner_mvfderiv]
  have hd := mvfderiv_inner_apply (hι.mdifferentiableAt_mvfderiv hY) (h.mdifferentiableAt x) u
  rw [hzero, mvfderiv_const, zero_apply] at hd
  linarith

/-- Rescaling a quadric: `a • ι` lies on `⟪y, y⟫ = a² c`. -/
lemma smul (h : IsQuadricImmersion I n ι c) {a : ℝ} (ha : a ≠ 0) :
    IsQuadricImmersion I n (fun x ↦ a • ι x) (a ^ 2 * c) :=
  .of_injective ((a • ContinuousLinearMap.id ℝ W).contMDiff.comp h.contMDiff)
    (mul_ne_zero (pow_ne_zero 2 ha) h.ne_zero) (fun x ↦ by
      rw [real_pseudoInner_smul_left, pseudoInner_smul_right,
        h.inner_self]
      ring)
    (fun x ↦ by
      have hd : mvfderiv I (fun y ↦ a • ι y) x = a • mvfderiv I ι x := by
        rw [mvfderiv_fun_smul mdifferentiableAt_const (h.mdifferentiableAt x), mvfderiv_const]
        simp
      rw [hd]
      exact (smul_right_injective W ha).comp (h.injective x))
    h.finrank_eq

end

/-!
## B. The induced metric
-/

variable [FiniteDimensional ℝ E]

section Metric

attribute [local instance] tangentPseudoInnerProductSpace

@[expose] public section

/-- The metric induced on a smooth quadric, the pullback `⟪u, v⟫ = ⟪dι u, dι v⟫` of the
metric of `W`. -/
noncomputable def metric [IsManifold I ∞ M] (h : IsQuadricImmersion I ∞ ι c) :
    PseudoRiemannianMetric I ∞ M :=
  haveI : IsManifold I (∞ + 1) M := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
    infer_instance
  Bundle.ContMDiffPseudoRiemannianMetric.pullback (J := 𝓘(ℝ, W)) ι (by simpa using h.contMDiff)
    fun _ _ hv ↦ h.eq_zero_of_inner_mvfderiv fun w ↦ by
      simpa only [pullbackForm_vectorSpace_apply] using hv w

end

public section

/-- The installed metric is `⟪u, v⟫ = ⟪dι u, dι v⟫`. -/
lemma inner_metric [IsManifold I ∞ M] (h : IsQuadricImmersion I ∞ ι c) (x : M)
    (u v : TangentSpace I x) :
    letI := h.metric.toPseudoInnerProductSpace
    pseudoInner ℝ u v = pseudoInner ℝ (mvfderiv I ι x u) (mvfderiv I ι x v) :=
  haveI : IsManifold I (∞ + 1) M := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
    infer_instance
  Bundle.ContMDiffPseudoRiemannianMetric.inner_pullback_vectorSpace _ _ x u v

/-- The installed metric makes a smooth quadric an isometric immersion: the hypothesis of the
theorems below. -/
lemma isIsometricImmersion_metric [IsManifold I ∞ M] (h : IsQuadricImmersion I ∞ ι c) :
    letI := h.metric.toPseudoInnerProductSpace
    IsIsometricImmersion I 𝓘(ℝ, W) ∞
      ((⟨ι, h.contMDiff.of_le (by simp)⟩ : C^1⟮I, M; 𝓘(ℝ, W), W⟯) : M → W) :=
  letI := h.metric.toPseudoInnerProductSpace
  .of_inner_mvfderiv h.contMDiff fun x u v ↦ (h.inner_metric x u v).symm

end

end Metric

end IsQuadricImmersion

/-!
## C. Isometric quadrics
-/

namespace IsQuadricImmersion

attribute [local instance] tangentPseudoInnerProductSpace

variable {I} {n : ℕ∞ω} {c : ℝ} [FiniteDimensional ℝ E]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯}

public section

/-- The index of a quadric: `index M + [c < 0] = index W`. A quadric with `c > 0` keeps the
index of `W`; one with `c < 0` loses the negative normal direction. -/
lemma index_add_ite (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (x : M) :
    index I x + (if c < 0 then 1 else 0) = PseudoInnerProductSpace.index W := by
  have := h.finiteDimensional
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have key := index_eq_add_of_isometry (mvfderiv I ι x).toLinearMap (hι.inner_mvfderiv x)
    (h.inner_mvfderiv x) (h.inner_self_ne_zero x) (by rw [h.finrank_eq]; rfl)
  rw [h.inner_self] at key
  exact key.symm

/-- The coindex of a quadric: `coindex M + [0 < c] = coindex W`. A quadric with `c < 0` keeps the
coindex of `W`, as de Sitter space in Minkowski space of coindex one does; one with `c > 0` loses
the positive normal direction. -/
lemma coindex_add_ite (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (x : M) :
    coindex I x + (if 0 < c then 1 else 0) = PseudoInnerProductSpace.coindex W := by
  have hi := h.index_add_ite hι x
  have hM := coindex_add_index_eq_finrank (I := I) x
  have hW := PseudoInnerProductSpace.coindex_add_index_eq_finrank W
  rw [h.finrank_eq] at hW
  rcases h.ne_zero.lt_or_gt with hc | hc
  · simp only [hc, not_lt.mpr hc.le, ↓reduceIte] at hi ⊢
    omega
  · simp only [hc, not_lt.mpr hc.le, ↓reduceIte] at hi ⊢
    omega

/-!
## D. The Gauss formula
-/

variable [IsManifold I 2 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- **The Gauss formula of a quadric**: the ambient derivative of a tangent field splits as
`D_u (dι Y) = dι (∇_u Y) - (⟪u, Y⟫ / c) ι`, the second fundamental form being `-g / c` times the
position vector (O'Neill, Lemma 4.27: the hyperquadric is totally umbilic). Here `∇` is any
Levi-Civita connection of the induced metric. -/
lemma mvfderiv_cov (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) {Y : Π y, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    mvfderiv I ι x (cov Y x u) =
      mvfderiv I (fun y ↦ mvfderiv I ι y (Y y)) x u + (pseudoInner ℝ u (Y x) / c) • ι x := by
  have hg (y : M) (u v : TangentSpace I y) := (hι.inner_mvfderiv y u v).symm
  have hn := h.inner_mvfderiv_mvfderiv (hι.contMDiffAt x (by simp)) hY u
  have hLC (w : TangentSpace I x) := hcov.inner_apply_eq_inner_mvfderiv hg
    (hι.contMDiffAt x (by simp)) hY u w
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun z ↦ ?_)
  obtain ⟨w, hw⟩ := h.exists_eq_smul_add_mvfderiv x z
  rw [hw]
  simp only [pseudoInner_sub_left, pseudoInner_add_left,
    pseudoInner_add_right, pseudoInner_smul_right,
    real_pseudoInner_smul_left]
  rw [real_pseudoInner_comm (ι x) (mvfderiv I ι x (cov Y x u)), h.inner_mvfderiv,
    ← hg, hn, h.inner_self, h.inner_mvfderiv, hLC, hg x u (Y x),
    real_pseudoInner_comm _ (mvfderiv I ι x u)]
  field_simp [h.ne_zero]
  ring

end

/-!
## E. Curvature
-/

section Curvature

open CovariantDerivative FiberBundle VectorField

variable [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

public section

/-- The second covariant derivative of a quadric, paired with a tangent vector: by the Gauss
formula at nearby points, `⟪∇_X ∇_V Z, t⟫ = ⟪D_X D_V (dι Z), dι t⟫ + (⟪V, Z⟫ / c) ⟪X, t⟫`. The
derivative of the coefficient `⟪V, Z⟫ / c` multiplies the normal `ι x` and drops out. -/
lemma inner_cov_cov (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) {X V Z : Π y, TangentSpace I y} {x : M}
    (hV : MDiffAt (T% V) x) (hZ : CMDiffAt 2 (T% Z) x) (t : TangentSpace I x) :
    pseudoInner ℝ (cov (fun y ↦ cov Z y (V y)) x (X x)) t =
      pseudoInner ℝ (mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ mvfderiv I ι z (Z z)) y (V y)) x (X x))
          (mvfderiv I ι x t) +
        pseudoInner ℝ (V x) (Z x) / c * pseudoInner ℝ (X x) t := by
  have hg (y : M) (u v : TangentSpace I y) := (hι.inner_mvfderiv y u v).symm
  have hZ1 : MDiffAt (T% Z) x := hZ.mdifferentiableAt two_ne_zero
  have hN : MDiffAt (T% (fun y ↦ cov Z y (V y))) x := cov.mdifferentiableAt_apply hZ hV
  have hιZ : CMDiffAt 2 (fun y ↦ mvfderiv I ι y (Z y)) x :=
    (hι.contMDiffAt x (n := 3) (by simp)).mvfderiv hZ (by norm_num)
  have hA : MDiffAt (fun y ↦ mvfderiv I (fun z ↦ mvfderiv I ι z (Z z)) y (V y)) x :=
    hιZ.mdifferentiableAt_mvfderiv hV
  have hs : MDiffAt (fun y ↦ pseudoInner ℝ (V y) (Z y) / c) x := by
    have : (fun y ↦ pseudoInner ℝ (V y) (Z y) / c) = c⁻¹ • fun y ↦ pseudoInner ℝ (V y) (Z y) := by
      funext y
      simp [div_eq_inv_mul]
    rw [this]
    exact (hV.pseudoInner_bundle hZ1).const_smul c⁻¹
  have hsι : MDiffAt (fun y ↦ (pseudoInner ℝ (V y) (Z y) / c) • ι y) x :=
    hs.smul (h.mdifferentiableAt x)
  have hZev : ∀ᶠ y in 𝓝 x, MDiffAt (T% Z) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hZ).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  have hev : (fun y ↦ mvfderiv I ι y (cov Z y (V y))) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I (fun z ↦ mvfderiv I ι z (Z z)) y (V y) +
        (pseudoInner ℝ (V y) (Z y) / c) • ι y := by
    filter_upwards [hZev] with y hy
    rw [h.mvfderiv_cov hι hcov hy (V y)]
  rw [hcov.inner_apply_eq_inner_mvfderiv hg (hι.contMDiffAt x (by simp)) hN, hev.mvfderiv_eq,
    mvfderiv_fun_add hA hsι, mvfderiv_fun_smul hs (h.mdifferentiableAt x)]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, pseudoInner_add_left,
    real_pseudoInner_smul_left, h.inner_mvfderiv, mul_zero, add_zero, ← hg]

/-- A quadric has constant curvature `1 / c` (O'Neill, Proposition 4.29, through the Gauss
equation): `R(u, v) w = c⁻¹ (⟪v, w⟫ u - ⟪u, w⟫ v)`, for every Levi-Civita connection of the induced
metric and in every signature. Pairing with a tangent vector `t`, the Gauss formula reduces each
term to `⟪D D (dι Z), dι t⟫` plus a multiple of the metric; the second derivatives cancel by the
derivation identity of the Lie bracket. -/
lemma curvatureTensor_eq (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) (x : M) (u v w : TangentSpace I x) :
    cov.curvatureTensor x u v w = c⁻¹ • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v) := by
  have hg (y : M) (u v : TangentSpace I y) := (hι.inner_mvfderiv y u v).symm
  set X : Π y, TangentSpace I y := extend E u
  set Y : Π y, TangentSpace I y := extend E v
  set Z : Π y, TangentSpace I y := extend E w
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hZ : CMDiffAt 2 (T% Z) x := contMDiffAt_extend I E w
  have hιZ : CMDiffAt 2 (fun y ↦ mvfderiv I ι y (Z y)) x :=
    (hι.contMDiffAt x (n := 3) (by simp)).mvfderiv hZ (by norm_num)
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun t ↦ ?_)
  rw [pseudoInner_sub_left, curvatureTensor_apply_eq_extend, curvature_apply,
    pseudoInner_sub_left, pseudoInner_sub_left,
    h.inner_cov_cov hι hcov hY hZ t, h.inner_cov_cov hι hcov hX hZ t,
    hcov.inner_apply_eq_inner_mvfderiv hg (hι.contMDiffAt x (by simp))
      (hZ.mdifferentiableAt two_ne_zero), mvfderiv_mlieBracket hιZ hX hY]
  simp only [pseudoInner_sub_left, real_pseudoInner_smul_left,
    X, Y, Z, extend_apply_self]
  ring

/-- A quadric has constant curvature `1 / c` (O'Neill, Proposition 4.29): every nondegenerate
plane has sectional curvature `1 / c`. -/
lemma hasConstantCurvature (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) : cov.HasConstantCurvature c⁻¹ :=
  fun x ↦ hasConstantCurvatureAt_of_curvatureTensor_eq (h.curvatureTensor_eq hι hcov x)

/-- Ricci curvature of a quadric: `Ric = ((n - 1) / c) g` in dimension `n`. -/
lemma ricci_eq (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) (x : M) :
    cov.ricci x = (c⁻¹ * ((Module.finrank ℝ E : ℝ) - 1)) • PseudoInnerProductSpace.pseudoInnerSL :=
  ricci_eq_of_curvatureTensor_eq (h.curvatureTensor_eq hι hcov x)

/-- Scalar curvature of a quadric: `scal = n (n - 1) / c` in dimension `n`. -/
lemma scalarCurvature_eq (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι)
    (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) (x : M) :
    cov.scalarCurvature x =
      Module.finrank ℝ E * ((Module.finrank ℝ E : ℝ) - 1) / c := by
  rw [scalarCurvature_eq_of_curvatureTensor_eq (h.curvatureTensor_eq hι hcov x)]
  field_simp

end

end Curvature

end IsQuadricImmersion

/-!
## F. Round spheres
-/

section Sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (Module.finrank ℝ V = n + 1)]

public section

/-- The unit sphere is a quadric, `⟪p, p⟫ = 1`, through Mathlib's inclusion. -/
lemma isQuadricImmersion_coe_sphere :
    IsQuadricImmersion (𝓡 n) ∞ ((↑) : Metric.sphere (0 : V) 1 → V) 1 :=
  .of_injective contMDiff_coe_sphere one_ne_zero
    (fun p ↦ by rw [pseudoInner_eq_inner, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p,
      one_pow])
    injective_mvfderiv_subtypeVal_sphere
    (by rw [Fact.out (p := Module.finrank ℝ V = n + 1), finrank_euclideanSpace_fin])

variable (V n) in
/-- The metric of the round unit sphere, induced by its inclusion in `V`; it is the global
instance on the tangent spaces of `Metric.sphere (0 : V) 1`, so that
`pseudoLeviCivitaConnection (𝓡 n) (Metric.sphere (0 : V) 1)` is its Levi-Civita connection. -/
@[expose] noncomputable def sphere.metric :
    PseudoRiemannianMetric (𝓡 n) ∞ (Metric.sphere (0 : V) 1) :=
  isQuadricImmersion_coe_sphere.metric

/-- The metric `sphere.metric` on each tangent space of the round unit sphere. -/
noncomputable instance sphere.instPseudoInnerProductSpaceTangentSpace
    (p : Metric.sphere (0 : V) 1) : PseudoInnerProductSpace ℝ (TangentSpace (𝓡 n) p) :=
  (sphere.metric V n).toPseudoInnerProductSpace p

/-- The metric of the round unit sphere is smooth. -/
instance sphere.instIsContMDiffPseudoRiemannianBundle :
    IsContMDiffPseudoRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : Metric.sphere (0 : V) 1 → Type _) :=
  ⟨(sphere.metric V n).pseudoInner, (sphere.metric V n).contMDiff, fun _ _ _ ↦ rfl⟩

section Isometric

attribute [local instance] tangentPseudoInnerProductSpace

/-- The inclusion of the round unit sphere is an isometric immersion. -/
lemma isIsometricImmersion_coe_sphere :
    IsIsometricImmersion (𝓡 n) 𝓘(ℝ, V) ∞ ((⟨(↑), contMDiff_coe_sphere (n := n)⟩ :
      C^1⟮(𝓡 n), Metric.sphere (0 : V) 1; 𝓘(ℝ, V), V⟯) : Metric.sphere (0 : V) 1 → V) :=
  isQuadricImmersion_coe_sphere.isIsometricImmersion_metric

end Isometric

/-- The round unit sphere is Riemannian. -/
lemma index_coe_sphere (p : Metric.sphere (0 : V) 1) : index (𝓡 n) p = 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ (n := n) Fact.out
  have key := (isQuadricImmersion_coe_sphere (V := V) (n := n)).index_add_ite
    isIsometricImmersion_coe_sphere p
  simpa [PseudoInnerProductSpace.index_eq_zero_of_innerProductSpace] using key

/-- The round unit sphere has constant curvature `1` (O'Neill, Proposition 4.29). -/
lemma hasConstantCurvature_pseudoLeviCivitaConnection_sphere :
    (CovariantDerivative.pseudoLeviCivitaConnection (𝓡 n)
      (Metric.sphere (0 : V) 1)).HasConstantCurvature 1 := by
  simpa using isQuadricImmersion_coe_sphere.hasConstantCurvature isIsometricImmersion_coe_sphere
    (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)

/-- The round unit `n`-sphere has scalar curvature `n (n - 1)`. -/
lemma scalarCurvature_pseudoLeviCivitaConnection_sphere (p : Metric.sphere (0 : V) 1) :
    (CovariantDerivative.pseudoLeviCivitaConnection (𝓡 n)
      (Metric.sphere (0 : V) 1)).scalarCurvature p = n * (n - 1) := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_sphere.scalarCurvature_eq
    isIsometricImmersion_coe_sphere
    (CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) p

/-- The sphere of radius `a` is a quadric, `⟪p, p⟫ = a²`. -/
lemma isQuadricImmersion_smul_coe_sphere {a : ℝ} (ha : a ≠ 0) :
    IsQuadricImmersion (𝓡 n) ∞ (fun p : Metric.sphere (0 : V) 1 ↦ a • (p : V)) (a ^ 2) := by
  simpa using isQuadricImmersion_coe_sphere.smul ha

/-- The metric induced on the round sphere of radius `a` is Riemannian. -/
lemma index_smul_coe_sphere {a : ℝ} (ha : a ≠ 0) (p : Metric.sphere (0 : V) 1) :
    letI := (isQuadricImmersion_smul_coe_sphere (V := V) (n := n) ha).metric
      |>.toPseudoInnerProductSpace
    index (𝓡 n) p = 0 := by
  let h := isQuadricImmersion_smul_coe_sphere (V := V) (n := n) ha
  let _ := h.metric.toPseudoInnerProductSpace
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ (n := n) Fact.out
  have key := h.index_add_ite h.isIsometricImmersion_metric p
  have ha2 : ¬a ^ 2 < 0 := not_lt.mpr (sq_nonneg a)
  simpa [ha2] using key

/-- The round `n`-sphere of radius `a` has scalar curvature `n (n - 1) / a²`, for every
Levi-Civita connection of the induced metric (for instance `pseudoLeviCivitaConnection`). -/
lemma scalarCurvature_smul_coe_sphere {a : ℝ} (ha : a ≠ 0) :
    letI := (isQuadricImmersion_smul_coe_sphere (V := V) (n := n) ha).metric
      |>.toPseudoInnerProductSpace
    ∀ {cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : Metric.sphere (0 : V) 1 → Type _)}
      [CovariantDerivative.ContMDiffCovariantDerivative cov 1],
      cov.IsPseudoLeviCivitaConnection → ∀ p, cov.scalarCurvature p = n * (n - 1) / a ^ 2 := by
  let h := isQuadricImmersion_smul_coe_sphere (V := V) (n := n) ha
  let _ := h.metric.toPseudoInnerProductSpace
  intro cov _ hcov p
  have key := h.scalarCurvature_eq h.isIsometricImmersion_metric hcov p
  simpa [finrank_euclideanSpace_fin] using key

end

end Sphere

end PseudoRiemannian
