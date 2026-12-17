/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Ricci
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Einstein
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.StressEnergy
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.FinrankOne

/-!
# Einstein's equation on warped products

The Einstein tensor `G = Ric - (scal / 2) g` of a warped product `B ×_f F` splits along horizontal
and vertical vectors by O'Neill's Corollary 7.43.

## i. Overview

With `d = dim F`,
* `G(X, Y) = Ric^B(X, Y) - (d / f) H^f(X, Y) - (scal / 2) ⟪X, Y⟫` on horizontal vectors;
* `G(X, V) = G(V, X) = 0`;
* `G(V, W) = Ric^F(V, W) - (f^# + scal / 2) ⟪V, W⟫` on vertical vectors, with
  `f^# = Δf / f + (d - 1) ⟪grad f, grad f⟫ / f²` and the warped pairing `⟪V, W⟫`.

An Einstein fibre, `Ric^F = λ g_F`, makes the vertical block a multiple of the metric. A base of
dimension one is flat, and its data at a point are two numbers along any nonzero `t`, `ȧ = df(t)`
and `ä = H^f(t, t)`. With `ε = ⟪t, t⟫` and an Einstein fibre,
`G(t, t) = d ((d - 1) ȧ² - ε λ) / (2 f²)` contains no second derivative, and the vertical block is
`((d - 1) ä / (ε f) + (2 - d) λ / (2 f²) + (d - 1)(d - 2) ȧ² / (2 ε f²)) ⟪V, W⟫`.

For a Lorentzian base (`ε = -1`) and a perfect fluid comoving with `t`, Einstein's equation
`G + Λ g = κ T` at a point is equivalent to the two **Friedmann equations**
* `d (λ + (d - 1) ȧ²) / (2 f²) - Λ = κ ρ`,
* `-(d - 1) ä / f + (2 - d) (λ + (d - 1) ȧ²) / (2 f²) + Λ = κ p`,

for every fibre dimension `d ≥ 1` and every Einstein fibre. For spatial sections of dimension
three and constant curvature `k` (`λ = 2k`) these are `3 (ȧ² + k) / f² - Λ = κ ρ` and
`-2 ä / f - (ȧ² + k) / f² + Λ = κ p`. No coordinates enter: on an interval with `t = ∂_t`, `ȧ`
and `ä` are `f'` and `f''`.

**Implementation notes**

O'Neill derives the Friedmann equations for `d = 3`, a fibre of constant curvature and `Λ = 0`
(Theorem 12.11); here `d ≥ 1`, the fibre is any Einstein manifold, and `Λ` and `κ` are arbitrary.

## ii. Key results

In `PseudoRiemannian.IsWarpedProduct`:
* `isEinstein_fiber` recovers the fibre Einstein constant from any one base point.
* `einsteinTensor_inlT_inlT`, `einsteinTensor_inlT_inrT`, `einsteinTensor_inrT_inlT`,
  `einsteinTensor_inrT_inrT`: the Einstein tensor of a warped product;
  `einsteinTensor_inrT_inrT_of_ricci_eq` for an Einstein fibre.
* `einsteinTensor_inlT_inlT_of_finrank_eq_one`, `einsteinTensor_inrT_inrT_of_finrank_eq_one`: the
  two blocks over a one-dimensional base.
* `einsteinTensor_add_smul_eq_smul_perfectFluid_iff`: Einstein's equation for a comoving perfect
  fluid on a Robertson–Walker spacetime is the pair of Friedmann equations.
* `satisfiesEinstein_perfectFluid_iff`: the same for the metric, at every point.
* `einsteinTensor_add_smul_eq_zero_iff_of_finrank_eq_two`: the vacuum equation over a
  two-dimensional base.

## iii. Table of contents

- A. Einstein's equation on warped products
- B. The Einstein tensor of a warped product
- C. One-dimensional bases
- D. Robertson–Walker spacetimes
- E. Two-dimensional bases

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Corollary 7.43, Definition 12.7 and Theorem 12.11.
-/

/-!
## A. Einstein's equation on warped products
-/

open Bundle Module NormedSpace VectorField FiberBundle Filter CovariantDerivative
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

section Ext

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

public section

/-- A bilinear form on a product tangent space is determined by its four blocks: its values on
horizontal and vertical vectors (`inlT_add_inrT`). -/
lemma ext_inlT_inrT {x : B × F}
    {h k : TangentSpace (IB.prod IF) x →L[ℝ] TangentSpace (IB.prod IF) x →L[ℝ] W}
    (hhh : ∀ a b, h (inlT IB IF x a) (inlT IB IF x b) = k (inlT IB IF x a) (inlT IB IF x b))
    (hhv : ∀ a v, h (inlT IB IF x a) (inrT IB IF x v) = k (inlT IB IF x a) (inrT IB IF x v))
    (hvh : ∀ v a, h (inrT IB IF x v) (inlT IB IF x a) = k (inrT IB IF x v) (inlT IB IF x a))
    (hvv : ∀ v w, h (inrT IB IF x v) (inrT IB IF x w) = k (inrT IB IF x v) (inrT IB IF x w)) :
    h = k := by
  ext u w
  rw [← inlT_add_inrT x u, ← inlT_add_inrT x w]
  simp only [map_add, add_apply, hhh, hhv, hvh, hvv]

end

end Ext

section Reduction

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB 2 B]
  [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [∀ b : B, PseudoInnerProductSpace ℝ (TangentSpace IB b)]
  [IsContMDiffPseudoRiemannianBundle IB 1 EB (TangentSpace IB : B → Type _)]
  {covB : CovariantDerivative IB EB (TangentSpace IB : B → Type _)}
  [ContMDiffCovariantDerivative covB 1]

public section

variable (covB) in
/-- The reduced vacuum equations on a two-dimensional base with Einstein fibre.
Here `d` is the fibre dimension and `lam` its Einstein constant. -/
@[expose] def IsReducedEinsteinAt (d : ℕ) (lam Λ : ℝ) (f : B → ℝ) (y : B) : Prop :=
  (covB.hessian (trivial IB B ℝ) f y :
      TangentSpace IB y →L[ℝ] TangentSpace IB y →L[ℝ] ℝ) =
    (laplacian IB f y / 2) • PseudoInnerProductSpace.pseudoInnerSL ∧
  laplacian IB f y = (lam - (d - 1) *
      pseudoInner ℝ (gradient IB f y) (gradient IB f y)) / f y -
    2 * Λ * f y / d ∧
  (2 - d) * lam / (2 * f y ^ 2) +
      (d - 1) * laplacian IB f y / f y +
      (d - 1) * (d - 2) *
        pseudoInner ℝ (gradient IB f y) (gradient IB f y) / (2 * f y ^ 2) -
      covB.scalarCurvature y / 2 + Λ = 0

variable {d : ℕ} {lam Λ : ℝ} {f : B → ℝ} {y : B}

/-- The trace-free horizontal equation. -/
lemma IsReducedEinsteinAt.hessian_eq (h : IsReducedEinsteinAt covB d lam Λ f y) :
    covB.hessian (trivial IB B ℝ) f y =
      (laplacian IB f y / 2) • PseudoInnerProductSpace.pseudoInnerSL := h.1

/-- The horizontal trace equation determines the intrinsic Laplacian of the warp. -/
lemma IsReducedEinsteinAt.laplacian_eq (h : IsReducedEinsteinAt covB d lam Λ f y) :
    laplacian IB f y = (lam - (d - 1) * pseudoInner ℝ (gradient IB f y) (gradient IB f y)) /
      f y - 2 * Λ * f y / d := h.2.1

/-- The vertical equation, including the scalar curvature of the base. -/
lemma IsReducedEinsteinAt.fiber_eq (h : IsReducedEinsteinAt covB d lam Λ f y) :
    (2 - (d : ℝ)) * lam / (2 * f y ^ 2) + (d - 1) * laplacian IB f y / f y +
      (d - 1) * (d - 2) * pseudoInner ℝ (gradient IB f y) (gradient IB f y) / (2 * f y ^ 2) -
      covB.scalarCurvature y / 2 + Λ = 0 := h.2.2

end

end Reduction

end PseudoRiemannian

namespace PseudoRiemannian.IsWarpedProduct

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB 2 B]
  [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [T2Space F] [IsManifold IF 2 F]
  [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffVectorBundle 2 (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _) (IB.prod IF)]
  [∀ b : B, PseudoInnerProductSpace ℝ (TangentSpace IB b)]
  [∀ p : F, PseudoInnerProductSpace ℝ (TangentSpace IF p)]
  [∀ x : B × F, PseudoInnerProductSpace ℝ (TangentSpace (IB.prod IF) x)]
  [IsContMDiffPseudoRiemannianBundle IB 1 EB (TangentSpace IB : B → Type _)]
  [IsContMDiffPseudoRiemannianBundle IF 1 EF (TangentSpace IF : F → Type _)]
  [IsContMDiffPseudoRiemannianBundle (IB.prod IF) 1 (EB × EF)
    (TangentSpace (IB.prod IF) : B × F → Type _)]
  {f : B → ℝ} (hW : IsWarpedProduct IB IF F f)
  {cov : CovariantDerivative (IB.prod IF) (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _)}
  {covB : CovariantDerivative IB EB (TangentSpace IB : B → Type _)}
  {covF : CovariantDerivative IF EF (TangentSpace IF : F → Type _)}
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative covB 1]
  [ContMDiffCovariantDerivative covF 1]
  (hcov : cov.IsPseudoLeviCivitaConnection) (hcovB : covB.IsPseudoLeviCivitaConnection)
  (hcovF : covF.IsPseudoLeviCivitaConnection)

include hW hcov hcovB hcovF

public section

variable {x : B × F}

/-!
## B. The Einstein tensor of a warped product
-/

omit [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffCovariantDerivative covF 1] in
/-- The horizontal block of the Einstein tensor:
`G(X, Y) = Ric^B(X, Y) - (d / f) H^f(X, Y) - (scal / 2) ⟪X, Y⟫`. -/
lemma einsteinTensor_inlT_inlT (hf : CMDiffAt 2 f x.1) (a b : TangentSpace IB x.1) :
    cov.einsteinTensor x (inlT IB IF x a) (inlT IB IF x b) =
      covB.ricci x.1 a b -
        (finrank ℝ EF / f x.1) * (covB.hessian (trivial IB B ℝ) f x.1 a b : ℝ) -
        cov.scalarCurvature x / 2 * pseudoInner ℝ a b := by
  rw [einsteinTensor_apply, hW.ricci_inlT_inlT hcov hcovB hcovF hf, hW.inner_inlT_inlT]

omit [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [ContMDiffCovariantDerivative covB 1] in
/-- The mixed blocks of the Einstein tensor of a warped product vanish. -/
lemma einsteinTensor_inlT_inrT (hf : CMDiffAt 2 f x.1) (a : TangentSpace IB x.1)
    (v : TangentSpace IF x.2) :
    cov.einsteinTensor x (inlT IB IF x a) (inrT IB IF x v) = 0 := by
  rw [einsteinTensor_apply, hW.ricci_inlT_inrT hcov hcovB hcovF hf, hW.inner_inlT_inrT,
    mul_zero, sub_zero]

omit [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffCovariantDerivative covF 1] in
/-- The mixed blocks of the Einstein tensor of a warped product vanish. -/
lemma einsteinTensor_inrT_inlT (hf : CMDiffAt 2 f x.1) (v : TangentSpace IF x.2)
    (a : TangentSpace IB x.1) :
    cov.einsteinTensor x (inrT IB IF x v) (inlT IB IF x a) = 0 := by
  rw [einsteinTensor_apply, hW.ricci_inrT_inlT hcov hcovB hcovF hf, hW.inner_inrT_inlT,
    mul_zero, sub_zero]

omit [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [ContMDiffCovariantDerivative covB 1] in
/-- The vertical block of the Einstein tensor:
`G(V, W) = Ric^F(V, W) - (f^# + scal / 2) ⟪V, W⟫`, with
`f^# = Δf / f + (d - 1) ⟪grad f, grad f⟫ / f²` and the warped pairing `⟪V, W⟫`. -/
lemma einsteinTensor_inrT_inrT (hf : CMDiffAt 2 f x.1) (v w : TangentSpace IF x.2) :
    cov.einsteinTensor x (inrT IB IF x v) (inrT IB IF x w) =
      covF.ricci x.2 v w - pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x w) *
        (laplacian IB f x.1 / f x.1 + (finrank ℝ EF - 1) *
          pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1) / f x.1 ^ 2 +
          cov.scalarCurvature x / 2) := by
  rw [einsteinTensor_apply, hW.ricci_inrT_inrT hcov hcovB hcovF hf]
  ring

omit [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [ContMDiffCovariantDerivative covB 1] in
/-- The vertical block over an Einstein fibre `Ric^F = λ g_F`:
`G(V, W) = (λ / f² - f^# - scal / 2) ⟪V, W⟫`. -/
lemma einsteinTensor_inrT_inrT_of_ricci_eq (hf : CMDiffAt 2 f x.1) {lam : ℝ}
    (hRicF : covF.ricci x.2 = lam • PseudoInnerProductSpace.pseudoInnerSL)
    (v w : TangentSpace IF x.2) :
    cov.einsteinTensor x (inrT IB IF x v) (inrT IB IF x w) =
      (lam / f x.1 ^ 2 - (laplacian IB f x.1 / f x.1 + (finrank ℝ EF - 1) *
          pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1) / f x.1 ^ 2) -
          cov.scalarCurvature x / 2) * pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x w) := by
  have hf0 := hW.ne_zero x.1
  have hi : (PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace IF x.2 →L[ℝ] TangentSpace IF x.2 →L[ℝ] ℝ) v w = pseudoInner ℝ v w :=
    PseudoInnerProductSpace.pseudoInnerSL_apply v w
  rw [hW.einsteinTensor_inrT_inrT hcov hcovB hcovF hf, hRicF, hW.inner_inrT_inrT]
  simp only [smul_apply, smul_eq_mul, hi]
  field_simp
  ring

omit hcov hcovB hcovF [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB] in
/-- The vertical block at a single point determines the Ricci tensor of the fibre there. -/
lemma ricci_inrT_eq_smul_iff
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection (IB.prod IF) (B × F)) 1]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IF F) 1]
    {b : B} {q : F} (hf : CMDiffAt 2 f b) (c : ℝ) :
    (∀ v w : TangentSpace IF q,
      (pseudoLeviCivitaConnection (IB.prod IF) (B × F)).ricci (b, q)
        (inrT IB IF (b, q) v) (inrT IB IF (b, q) w) =
        c * pseudoInner ℝ (inrT IB IF (b, q) v) (inrT IB IF (b, q) w)) ↔
    (pseudoLeviCivitaConnection IF F).ricci q =
      (c * f b ^ 2 + f b * laplacian IB f b + (finrank ℝ EF - 1) *
        pseudoInner ℝ (gradient IB f b) (gradient IB f b)) •
      PseudoInnerProductSpace.pseudoInnerSL := by
  have h0 := hW.ne_zero b
  have he (v w : TangentSpace IF q) :
      (pseudoLeviCivitaConnection (IB.prod IF) (B × F)).ricci (b, q)
        (inrT IB IF (b, q) v) (inrT IB IF (b, q) w) =
        c * pseudoInner ℝ (inrT IB IF (b, q) v) (inrT IB IF (b, q) w) ↔
      (pseudoLeviCivitaConnection IF F).ricci q v w =
        (c * f b ^ 2 + f b * laplacian IB f b + (finrank ℝ EF - 1) *
          pseudoInner ℝ (gradient IB f b) (gradient IB f b)) * pseudoInner ℝ v w := by
    rw [hW.ricci_inrT_inrT
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) hf, hW.inner_inrT_inrT]
    field_simp
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro h
    ext v w
    exact (he v w).mp (h v w)
  · intro h v w
    apply (he v w).mpr
    rw [h]
    rfl

omit hcov hcovB hcovF [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB] in
/-- The vertical Ricci equation of an Einstein warped product forces its fibre to be
Einstein. Evaluating at any one base point fixes the Einstein constant on the entire fibre. -/
lemma isEinstein_fiber
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection (IB.prod IF) (B × F)) 1]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IF F) 1]
    {b : B} (hf : CMDiffAt 2 f b) {c : ℝ} (h : IsEinstein (IB.prod IF) (B × F) c) :
    IsEinstein IF F (c * f b ^ 2 + f b * laplacian IB f b + (finrank ℝ EF - 1) *
      pseudoInner ℝ (gradient IB f b) (gradient IB f b)) := by
  exact fun q ↦ (hW.ricci_inrT_eq_smul_iff hf c).mp fun v w ↦ h.ricci_apply (b, q) _ _

omit hW hcov hcovB hcovF in
/-- A constant warp gives an Einstein metric exactly when the two factors are
Einstein with the scale dictated by the warp. The dimensions are unrestricted. -/
lemma isEinstein_const_iff [Nonempty B] [Nonempty F]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection (IB.prod IF) (B × F)) 1]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IB B) 1]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IF F) 1]
    {r : ℝ} (hW : IsWarpedProduct IB IF F (fun _ : B ↦ r)) (c : ℝ) :
    IsEinstein (IB.prod IF) (B × F) c ↔ IsEinstein IB B c ∧ IsEinstein IF F (c * r ^ 2) := by
  have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := B × F) (IB.prod IF)
  have hB := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := B) IB
  have hF := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := F) IF
  have hf (x : B) : ContMDiffAt IB 𝓘(ℝ) 2 (fun _ ↦ r) x := contMDiffAt_const
  have hh (x : B × F) (u w : TangentSpace IB x.1) :
      (pseudoLeviCivitaConnection (IB.prod IF) (B × F)).ricci x (inlT IB IF x u) (inlT IB IF x w) =
        (pseudoLeviCivitaConnection IB B).ricci x.1 u w := by
    rw [hW.ricci_inlT_inlT hc hB hF (hf _),
      hB.isPseudoMetricCompatible.hessian_eq_inner_cov_gradient (hf _)]
    simp [gradient_const]
  constructor
  · intro h
    obtain ⟨b⟩ := (inferInstance : Nonempty B)
    obtain ⟨q⟩ := (inferInstance : Nonempty F)
    refine ⟨fun y ↦ ?_, ?_⟩
    · ext u w
      have he := h.ricci_apply (y, q) (inlT IB IF (y, q) u) (inlT IB IF (y, q) w)
      rw [hh, hW.inner_inlT_inlT] at he
      exact he
    · simpa only [laplacian_const, gradient_const, Pi.zero_apply,
        pseudoInner_zero_left, mul_zero, add_zero] using
        hW.isEinstein_fiber (hf b) h
  · rintro ⟨h, h'⟩ x
    refine ext_inlT_inrT (fun u w ↦ ?_) (fun u w ↦ ?_) (fun u w ↦ ?_) (fun u w ↦ ?_)
    · rw [hh, h.ricci_apply, smul_apply, smul_apply, smul_eq_mul,
        PseudoInnerProductSpace.pseudoInnerSL_apply, hW.inner_inlT_inlT]
    · rw [hW.ricci_inlT_inrT hc hB hF (hf _), smul_apply, smul_apply, smul_eq_mul,
        PseudoInnerProductSpace.pseudoInnerSL_apply, hW.inner_inlT_inrT, mul_zero]
    · rw [hW.ricci_inrT_inlT hc hB hF (hf _), smul_apply, smul_apply, smul_eq_mul,
        PseudoInnerProductSpace.pseudoInnerSL_apply, hW.inner_inrT_inlT, mul_zero]
    · have hq := (hW.ricci_inrT_eq_smul_iff (q := x.2) (hf x.1) c).mpr
        (by simpa only [laplacian_const, gradient_const, Pi.zero_apply,
          pseudoInner_zero_left, mul_zero, add_zero] using h' x.2)
      exact hq u w

/-!
## C. One-dimensional bases
-/

section FinrankOne

variable (hB : finrank ℝ EB = 1) {lam : ℝ}
  (hRicF : covF.ricci x.2 = lam • PseudoInnerProductSpace.pseudoInnerSL)
  {t : TangentSpace IB x.1} (ht : pseudoInner ℝ t t ≠ 0)
include hB hRicF ht

/-- The scalar curvature of a warped product over a one-dimensional base with an Einstein fibre,
`scal = -2d ä / (ε f) + d λ / f² - d (d - 1) ȧ² / (ε f²)` with `ε = ⟪t, t⟫`, `ȧ = df(t)`,
`ä = H^f(t, t)`. -/
lemma scalarCurvature_eq_of_finrank_eq_one (hf : CMDiffAt 2 f x.1) :
    cov.scalarCurvature x =
      -2 * finrank ℝ EF * (covB.hessian (trivial IB B ℝ) f x.1 t t : ℝ) /
          (pseudoInner ℝ t t * f x.1) + finrank ℝ EF * lam / f x.1 ^ 2 -
        finrank ℝ EF * (finrank ℝ EF - 1) * mvfderiv IB f x.1 t ^ 2 /
          (pseudoInner ℝ t t * f x.1 ^ 2) := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht (pseudoInner_zero_left _)
  have hf0 := hW.ne_zero x.1
  rw [hW.scalarCurvature_eq hcov hcovB hcovF hf, scalarCurvature_eq_zero_of_finrank_eq_one hB,
    covF.scalarCurvature_eq_mul_finrank hRicF,
    ← hcovB.divergence_gradient_eq_laplacian hf.mdifferentiableAt_gradient,
    hcovB.isPseudoMetricCompatible.divergence_gradient_eq_of_finrank_eq_one hB hf ht0,
    inner_gradient_self_of_finrank_eq_one hB f ht0]
  field_simp
  ring

/-- The horizontal block over a one-dimensional base with an Einstein fibre:
`G(t, t) = d ((d - 1) ȧ² - ε λ) / (2 f²)` with `ε = ⟪t, t⟫` and `ȧ = df(t)`. It contains no
second derivative of `f`: it is the Hamiltonian constraint. -/
lemma einsteinTensor_inlT_inlT_of_finrank_eq_one (hf : CMDiffAt 2 f x.1) :
    cov.einsteinTensor x (inlT IB IF x t) (inlT IB IF x t) =
      finrank ℝ EF * ((finrank ℝ EF - 1) * mvfderiv IB f x.1 t ^ 2 - pseudoInner ℝ t t * lam) /
        (2 * f x.1 ^ 2) := by
  have hf0 := hW.ne_zero x.1
  rw [hW.einsteinTensor_inlT_inlT hcov hcovB hcovF hf,
    hW.scalarCurvature_eq_of_finrank_eq_one hcov hcovB hcovF hB hRicF ht hf,
    ricci_eq_zero_of_finrank_eq_one hB]
  simp only [zero_apply]
  field_simp
  ring

/-- The vertical block over a one-dimensional base with an Einstein fibre:
`G(V, W) = ((d - 1) ä / (ε f) + (2 - d) λ / (2 f²) + (d - 1)(d - 2) ȧ² / (2 ε f²)) ⟪V, W⟫`. -/
lemma einsteinTensor_inrT_inrT_of_finrank_eq_one (hf : CMDiffAt 2 f x.1)
    (v w : TangentSpace IF x.2) :
    cov.einsteinTensor x (inrT IB IF x v) (inrT IB IF x w) =
      ((finrank ℝ EF - 1) * (covB.hessian (trivial IB B ℝ) f x.1 t t : ℝ) /
          (pseudoInner ℝ t t * f x.1) + (2 - finrank ℝ EF) * lam / (2 * f x.1 ^ 2) +
        (finrank ℝ EF - 1) * (finrank ℝ EF - 2) * mvfderiv IB f x.1 t ^ 2 /
          (2 * pseudoInner ℝ t t * f x.1 ^ 2)) * pseudoInner ℝ (inrT IB IF x v)
              (inrT IB IF x w) := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht (pseudoInner_zero_left _)
  have hf0 := hW.ne_zero x.1
  rw [hW.einsteinTensor_inrT_inrT_of_ricci_eq hcov hcovB hcovF hf hRicF,
    hW.scalarCurvature_eq_of_finrank_eq_one hcov hcovB hcovF hB hRicF ht hf,
    ← hcovB.divergence_gradient_eq_laplacian hf.mdifferentiableAt_gradient,
    hcovB.isPseudoMetricCompatible.divergence_gradient_eq_of_finrank_eq_one hB hf ht0,
    inner_gradient_self_of_finrank_eq_one hB f ht0]
  field_simp
  ring

end FinrankOne

/-!
## D. Robertson–Walker spacetimes
-/

section RobertsonWalker

variable [Nontrivial EF] (hB : finrank ℝ EB = 1) {lam : ℝ}
  (hRicF : covF.ricci x.2 = lam • PseudoInnerProductSpace.pseudoInnerSL)
  {T : Π b : B, TangentSpace IB b} (hT : pseudoInner ℝ (T x.1) (T x.1) = -1)
include hB hRicF hT

/-- **Friedmann's equations** are Einstein's equation on a Robertson–Walker spacetime: on a
warped product over a one-dimensional base with a unit timelike field `T` and an Einstein fibre
`Ric^F = λ g_F` of dimension `d ≥ 1`, Einstein's equation `G + Λ g = κ T` at `x` for a perfect
fluid comoving with `T` holds iff
`d (λ + (d - 1) ȧ²) / (2 a²) - Λ = κ ρ` and
`-(d - 1) ä / a + (2 - d) (λ + (d - 1) ȧ²) / (2 a²) + Λ = κ p`,
with `ȧ = da(T)` and `ä = H^a(T, T)`. -/
lemma einsteinTensor_add_smul_eq_smul_perfectFluid_iff (hf : CMDiffAt 2 f x.1) (Λ κ : ℝ)
    (ρ p : B × F → ℝ) :
    cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace (IB.prod IF) x →L[ℝ] TangentSpace (IB.prod IF) x →L[ℝ] ℝ) =
      κ • perfectFluid ρ p (liftB IB IF T) x ↔
    finrank ℝ EF * (lam + (finrank ℝ EF - 1) * mvfderiv IB f x.1 (T x.1) ^ 2) /
          (2 * f x.1 ^ 2) - Λ = κ * ρ x ∧
      -(finrank ℝ EF - 1) * (covB.hessian (trivial IB B ℝ) f x.1 (T x.1) (T x.1) : ℝ) / f x.1 +
          (2 - finrank ℝ EF) * (lam + (finrank ℝ EF - 1) * mvfderiv IB f x.1 (T x.1) ^ 2) /
            (2 * f x.1 ^ 2) + Λ = κ * p x := by
  have hT0' : pseudoInner ℝ (T x.1) (T x.1) ≠ 0 := by rw [hT]; norm_num
  have hT0 : T x.1 ≠ 0 := by
    rintro h
    rw [h, pseudoInner_zero_left] at hT
    norm_num at hT
  have hf0 := hW.ne_zero x.1
  have hB' : finrank ℝ (TangentSpace IB x.1) = 1 := hB
  have hi : ∀ u w : TangentSpace (IB.prod IF) x, (PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace (IB.prod IF) x →L[ℝ] TangentSpace (IB.prod IF) x →L[ℝ] ℝ) u w =
        pseudoInner ℝ u w := fun u w ↦ PseudoInnerProductSpace.pseudoInnerSL_apply u w
  have hUU : pseudoInner ℝ (liftB IB IF T x) (liftB IB IF T x) = -1 := by
    rw [liftB_apply, hW.inner_inlT_inlT, hT]
  have hGtt := hW.einsteinTensor_inlT_inlT_of_finrank_eq_one hcov hcovB hcovF hB hRicF hT0' hf
  have hGvv := hW.einsteinTensor_inrT_inrT_of_finrank_eq_one hcov hcovB hcovF hB hRicF hT0' hf
  rw [hT] at hGtt hGvv
  have hPtt : perfectFluid ρ p (liftB IB IF T) x (inlT IB IF x (T x.1)) (inlT IB IF x (T x.1)) =
      ρ x := perfectFluid_apply_self hUU
  have hPv : ∀ (v : TangentSpace IF x.2) (u : TangentSpace (IB.prod IF) x),
      perfectFluid ρ p (liftB IB IF T) x (inrT IB IF x v) u = p x *
        pseudoInner ℝ (inrT IB IF x v) u :=
    fun v u ↦ perfectFluid_apply_of_inner_eq_zero (by rw [liftB_apply, hW.inner_inlT_inrT]) u
  have hPhv : ∀ (a : TangentSpace IB x.1) (v : TangentSpace IF x.2),
      perfectFluid ρ p (liftB IB IF T) x (inlT IB IF x a) (inrT IB IF x v) = 0 := by
    intro a v
    rw [perfectFluid_apply_comm, hPv, hW.inner_inrT_inlT, mul_zero]
  constructor
  · intro h
    have e1 := congrArg (fun φ : TangentSpace (IB.prod IF) x →L[ℝ]
      TangentSpace (IB.prod IF) x →L[ℝ] ℝ ↦ φ (inlT IB IF x (T x.1)) (inlT IB IF x (T x.1))) h
    have : Nontrivial (TangentSpace IF x.2) := inferInstanceAs (Nontrivial EF)
    obtain ⟨v, hv⟩ := PseudoInnerProductSpace.exists_inner_self_ne_zero (E := TangentSpace IF x.2)
    have e2 := congrArg (fun φ : TangentSpace (IB.prod IF) x →L[ℝ]
      TangentSpace (IB.prod IF) x →L[ℝ] ℝ ↦ φ (inrT IB IF x v) (inrT IB IF x v)) h
    simp only [add_apply, smul_apply, smul_eq_mul, hi] at e1 e2
    rw [hGtt, hW.inner_inlT_inlT, hT, hPtt] at e1
    rw [hGvv, hPv] at e2
    have hN : pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x v) ≠ 0 := by
      rw [hW.inner_inrT_inrT]
      exact mul_ne_zero (pow_ne_zero 2 hf0) hv
    refine ⟨by linear_combination e1, mul_right_cancel₀ hN ?_⟩
    linear_combination e2
  · rintro ⟨h1, h2⟩
    refine ext_inlT_inrT (fun a b ↦ ?_) (fun a v ↦ ?_) (fun v a ↦ ?_) (fun v w ↦ ?_)
    · obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (T x.1) hT0).mp hB' a
      obtain ⟨c', rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (T x.1) hT0).mp hB' b
      simp only [map_smul, add_apply, smul_apply, smul_eq_mul, hi, hGtt, hW.inner_inlT_inlT, hT,
        hPtt]
      linear_combination c * c' * h1
    · simp only [add_apply, smul_apply, smul_eq_mul, hi, hW.einsteinTensor_inlT_inrT hcov hcovB
        hcovF hf, hW.inner_inlT_inrT, hPhv]
      ring
    · simp only [add_apply, smul_apply, smul_eq_mul, hi, hW.einsteinTensor_inrT_inlT hcov hcovB
        hcovF hf, hW.inner_inrT_inlT, hPv]
      ring
    · simp only [add_apply, smul_apply, smul_eq_mul, hi, hGvv, hPv]
      linear_combination pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x w) * h2

end RobertsonWalker

/-- **Friedmann's equations** in dimension `1 + 3`: for spatial sections of constant curvature `k`
(`Ric^F = 2k g_F`), Einstein's equation for a comoving perfect fluid holds at `x` iff
`3 (ȧ² + k) / a² - Λ = κ ρ` and `-2 ä / a - (ȧ² + k) / a² + Λ = κ p`. -/
lemma einsteinTensor_add_smul_eq_smul_perfectFluid_iff_of_finrank_eq_three
    (hB : finrank ℝ EB = 1) (hd : finrank ℝ EF = 3) {k : ℝ}
    (hRicF : covF.ricci x.2 = (2 * k) • PseudoInnerProductSpace.pseudoInnerSL)
    {T : Π b : B, TangentSpace IB b} (hT : pseudoInner ℝ (T x.1) (T x.1) = -1)
    (hf : CMDiffAt 2 f x.1) (Λ κ : ℝ) (ρ p : B × F → ℝ) :
    cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace (IB.prod IF) x →L[ℝ] TangentSpace (IB.prod IF) x →L[ℝ] ℝ) =
      κ • perfectFluid ρ p (liftB IB IF T) x ↔
    3 * (mvfderiv IB f x.1 (T x.1) ^ 2 + k) / f x.1 ^ 2 - Λ = κ * ρ x ∧
      -2 * (covB.hessian (trivial IB B ℝ) f x.1 (T x.1) (T x.1) : ℝ) / f x.1 -
          (mvfderiv IB f x.1 (T x.1) ^ 2 + k) / f x.1 ^ 2 + Λ = κ * p x := by
  have : Nontrivial EF := Module.nontrivial_of_finrank_eq_succ hd
  rw [hW.einsteinTensor_add_smul_eq_smul_perfectFluid_iff hcov hcovB hcovF hB hRicF hT hf, hd]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2⟩

omit hcov hcovB hcovF in
/-- **Friedmann's equations** are Einstein's equation of the metric, at every point of a
Robertson–Walker spacetime: a warped product over a one-dimensional base with a unit timelike
field `T` and an Einstein fibre `Ric^F = λ g_F` of dimension `d ≥ 1`, with a perfect fluid
comoving with `T`. Base, fibre and total space carry their Levi-Civita connections; their `C¹`
binders are those of any Levi-Civita connection
(`IsPseudoLeviCivitaConnection.contMDiffCovariantDerivative_of`). -/
lemma satisfiesEinstein_perfectFluid_iff [Nontrivial EF] (hB : finrank ℝ EB = 1) {lam : ℝ}
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection (IB.prod IF) (B × F)) 1]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IB B) 1]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection IF F) 1]
    (hF : IsEinstein IF F lam)
    {T : Π b : B, TangentSpace IB b} (hT : ∀ b, pseudoInner ℝ (T b) (T b) = -1)
    (hf : ContMDiff IB 𝓘(ℝ) 2 f) (Λ κ : ℝ) (ρ p : B × F → ℝ) :
    SatisfiesEinstein (IB.prod IF) (B × F) Λ κ (perfectFluid ρ p (liftB IB IF T)) ↔
      ∀ x : B × F,
      finrank ℝ EF * (lam + (finrank ℝ EF - 1) * mvfderiv IB f x.1 (T x.1) ^ 2) /
          (2 * f x.1 ^ 2) - Λ = κ * ρ x ∧
        -(finrank ℝ EF - 1) *
            ((pseudoLeviCivitaConnection IB B).hessian (trivial IB B ℝ) f x.1 (T x.1) (T x.1) :
              ℝ) / f x.1 + (2 - finrank ℝ EF) *
              (lam + (finrank ℝ EF - 1) * mvfderiv IB f x.1 (T x.1) ^ 2) / (2 * f x.1 ^ 2) + Λ =
          κ * p x :=
  forall_congr' fun x ↦ hW.einsteinTensor_add_smul_eq_smul_perfectFluid_iff
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection IB)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection IF) hB (hF x.2)
    (hT x.1) (hf x.1) Λ κ ρ p

/-!
## E. Two-dimensional bases
-/

section FinrankTwo

variable [IsContMDiffPseudoRiemannianBundle IB 2 EB (TangentSpace IB : B → Type _)]
  [Nontrivial EF] (hB : finrank ℝ EB = 2) {lam : ℝ}
  (hRicF : covF.ricci x.2 = lam • PseudoInnerProductSpace.pseudoInnerSL)
include hB

/-- On a two-dimensional base the horizontal vacuum equation splits into the scalar
Hessian condition and a trace equation. The fibre enters only through its scalar
curvature at the chosen point. No equation is assumed for the vertical block. -/
lemma einsteinTensor_inlT_add_smul_eq_zero_iff_of_finrank_eq_two
    (hs : covF.scalarCurvature x.2 = lam * (finrank ℝ EF : ℝ))
    (hf : CMDiffAt 2 f x.1) (Λ : ℝ) :
    (∀ a b : TangentSpace IB x.1,
      cov.einsteinTensor x (inlT IB IF x a) (inlT IB IF x b) +
        Λ * pseudoInner ℝ (inlT IB IF x a) (inlT IB IF x b) = 0) ↔
      (covB.hessian (trivial IB B ℝ) f x.1 :
        TangentSpace IB x.1 →L[ℝ] TangentSpace IB x.1 →L[ℝ] ℝ) =
          (laplacian IB f x.1 / 2) • PseudoInnerProductSpace.pseudoInnerSL ∧
      laplacian IB f x.1 = (lam - (finrank ℝ EF - 1) *
        pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1)) / f x.1 -
          2 * Λ * f x.1 / finrank ℝ EF := by
  have hf0 := hW.ne_zero x.1
  have hd : (finrank ℝ EF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hRicB := hcovB.isPseudoMetricCompatible.ricci_eq_smul_of_finrank_eq_two hB x.1
  have hscal := hW.scalarCurvature_eq hcov hcovB hcovF hf
  rw [hs] at hscal
  have hiB : ∀ a b : TangentSpace IB x.1, (PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace IB x.1 →L[ℝ] TangentSpace IB x.1 →L[ℝ] ℝ) a b = pseudoInner ℝ a b :=
    fun a b ↦ PseudoInnerProductSpace.pseudoInnerSL_apply a b
  have hGhh : ∀ a b : TangentSpace IB x.1,
      cov.einsteinTensor x (inlT IB IF x a) (inlT IB IF x b) +
          Λ * pseudoInner ℝ (inlT IB IF x a) (inlT IB IF x b) =
        (covB.scalarCurvature x.1 / 2 - cov.scalarCurvature x / 2 + Λ) * pseudoInner ℝ a b -
          finrank ℝ EF / f x.1 * (covB.hessian (trivial IB B ℝ) f x.1 a b : ℝ) := by
    intro a b
    rw [hW.einsteinTensor_inlT_inlT hcov hcovB hcovF hf, hRicB, hW.inner_inlT_inlT]
    simp only [smul_apply, smul_eq_mul, hiB]
    ring
  constructor
  · intro hh
    set k := f x.1 / finrank ℝ EF *
      (covB.scalarCurvature x.1 / 2 - cov.scalarCurvature x / 2 + Λ) with hk
    have hHk : (covB.hessian (trivial IB B ℝ) f x.1 :
        TangentSpace IB x.1 →L[ℝ] TangentSpace IB x.1 →L[ℝ] ℝ) =
          k • PseudoInnerProductSpace.pseudoInnerSL := by
      ext a b
      have hab := hh a b
      rw [hGhh] at hab
      simp only [smul_apply, smul_eq_mul, hiB, hk]
      field_simp at hab ⊢
      linear_combination -hab
    have hbox := hcovB.laplacian_eq_of_hessian_eq_smul hf hHk
    rw [hB, Nat.cast_ofNat] at hbox
    refine ⟨by rw [hHk, hbox]; congr 1; ring, ?_⟩
    · have e : 2 * k = 2 * laplacian IB f x.1 - ((lam - (finrank ℝ EF - 1) *
          pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1)) / f x.1 -
            2 * Λ * f x.1 / finrank ℝ EF) := by
        rw [hk, hscal]
        field_simp
        ring
      linarith
  · rintro ⟨h1, h2⟩ a b
    rw [hGhh, h1]
    simp only [smul_apply, smul_eq_mul, hiB]
    rw [hscal, h2]
    field_simp
    ring

include hRicF

/-- Vacuum warped products over a surface: for a two-dimensional base and an Einstein fibre
`Ric^F = λ g_F` of dimension `d ≥ 1`, the vacuum equation `G + Λ g = 0` holds at `x` iff the
warping function is concircular there, `H^f = (Δf / 2) g_B`, with
`Δf = (λ - (d - 1) ⟪grad f, grad f⟫) / f - 2Λ f / d`, and the fibre equation
`(2 - d) λ / (2 f²) + (d - 1) Δf / f + (d - 1)(d - 2) ⟪grad f, grad f⟫ / (2 f²)`
`- scal^B / 2 + Λ = 0` holds. The static black holes (Schwarzschild, Kottler, Tangherlini, BTZ)
are instances, `IsWarpedProduct.satisfiesEinstein_of_tangherlini`. -/
lemma einsteinTensor_add_smul_eq_zero_iff_of_finrank_eq_two (hf : CMDiffAt 2 f x.1) (Λ : ℝ) :
    cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace (IB.prod IF) x →L[ℝ] TangentSpace (IB.prod IF) x →L[ℝ] ℝ) = 0 ↔
      IsReducedEinsteinAt covB (finrank ℝ EF) lam Λ f x.1 := by
  unfold IsReducedEinsteinAt
  have hf0 := hW.ne_zero x.1
  have hscal := hW.scalarCurvature_eq hcov hcovB hcovF hf
  rw [covF.scalarCurvature_eq_mul_finrank hRicF] at hscal
  have hhiff := hW.einsteinTensor_inlT_add_smul_eq_zero_iff_of_finrank_eq_two
    hcov hcovB hcovF hB (x := x) (covF.scalarCurvature_eq_mul_finrank hRicF) hf Λ
  have hi : ∀ u w : TangentSpace (IB.prod IF) x, (PseudoInnerProductSpace.pseudoInnerSL :
      TangentSpace (IB.prod IF) x →L[ℝ] TangentSpace (IB.prod IF) x →L[ℝ] ℝ) u w =
        pseudoInner ℝ u w := fun u w ↦ PseudoInnerProductSpace.pseudoInnerSL_apply u w
  have hGvv : ∀ v w : TangentSpace IF x.2,
      cov.einsteinTensor x (inrT IB IF x v) (inrT IB IF x w) +
          Λ * pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x w) =
        ((2 - finrank ℝ EF) * lam / (2 * f x.1 ^ 2) +
          (finrank ℝ EF - 1) * laplacian IB f x.1 / f x.1 +
          (finrank ℝ EF - 1) * (finrank ℝ EF - 2) *
            pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1) / (2 * f x.1 ^ 2) -
          covB.scalarCurvature x.1 / 2 + Λ) * pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x w) := by
    intro v w
    rw [hW.einsteinTensor_inrT_inrT_of_ricci_eq hcov hcovB hcovF hf hRicF, hscal]
    field_simp
    ring
  constructor
  · intro h
    have hh : ∀ a b : TangentSpace IB x.1,
        cov.einsteinTensor x (inlT IB IF x a) (inlT IB IF x b) +
          Λ * pseudoInner ℝ (inlT IB IF x a) (inlT IB IF x b) = 0 := by
      intro a b
      have := congrArg (fun φ : TangentSpace (IB.prod IF) x →L[ℝ]
        TangentSpace (IB.prod IF) x →L[ℝ] ℝ ↦ φ (inlT IB IF x a) (inlT IB IF x b)) h
      simpa only [add_apply, smul_apply, smul_eq_mul, hi, zero_apply] using this
    obtain ⟨h₁, h₂⟩ := hhiff.mp hh
    refine ⟨h₁, h₂, ?_⟩
    · have : Nontrivial (TangentSpace IF x.2) := inferInstanceAs (Nontrivial EF)
      obtain ⟨v, hv⟩ :=
        PseudoInnerProductSpace.exists_inner_self_ne_zero (E := TangentSpace IF x.2)
      have hN : pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x v) ≠ 0 := by
        rw [hW.inner_inrT_inrT]
        exact mul_ne_zero (pow_ne_zero 2 hf0) hv
      have e := congrArg (fun φ : TangentSpace (IB.prod IF) x →L[ℝ]
        TangentSpace (IB.prod IF) x →L[ℝ] ℝ ↦ φ (inrT IB IF x v) (inrT IB IF x v)) h
      simp only [add_apply, smul_apply, smul_eq_mul, hi, zero_apply] at e
      rw [hGvv] at e
      exact (mul_eq_zero.mp e).resolve_right hN
  · rintro ⟨h1, h2, h3⟩
    refine ext_inlT_inrT (fun a b ↦ ?_) (fun a v ↦ ?_) (fun v a ↦ ?_) (fun v w ↦ ?_)
    · simp only [add_apply, smul_apply, smul_eq_mul, hi, zero_apply]
      exact hhiff.mpr ⟨h1, h2⟩ a b
    · simp only [add_apply, smul_apply, smul_eq_mul, hi, zero_apply,
        hW.einsteinTensor_inlT_inrT hcov hcovB hcovF hf, hW.inner_inlT_inrT]
      ring
    · simp only [add_apply, smul_apply, smul_eq_mul, hi, zero_apply,
        hW.einsteinTensor_inrT_inlT hcov hcovB hcovF hf, hW.inner_inrT_inlT]
      ring
    · have := hGvv v w
      simp only [add_apply, smul_apply, smul_eq_mul, hi, zero_apply] at this ⊢
      rw [this, h3, zero_mul]

end FinrankTwo

end

end PseudoRiemannian.IsWarpedProduct
