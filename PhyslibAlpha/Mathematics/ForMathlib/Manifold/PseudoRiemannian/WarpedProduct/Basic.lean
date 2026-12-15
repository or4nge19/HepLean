/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Induced
public import PhyslibAlpha.Mathematics.Geometry.Lorentzian
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.Related
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.InnerProductSpace.PseudoSum
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Trace
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Gradient

/-!
# Warped products

The warped product `B ×_f F` of two pseudo-Riemannian manifolds along a positive function
`f : B → ℝ` is `B × F` with the metric `g = π_B^* g_B + (f ∘ π_B)² π_F^* g_F` (O'Neill,
Definition 7.33).

## i. Overview

Nothing restricts the dimensions or signatures of `B` and `F`. Products
(`f = 1`), Robertson–Walker spacetimes (`B` an interval with `-dt²`, `F` a space form) and the
static spherically symmetric spacetimes (`B` two-dimensional, `F` a round sphere) are instances.

A tangent vector of `B × F` is horizontal plus vertical, `inlT a + inrT v`, and vector fields on
`B` and on `F` lift to `B × F` (`liftB`, `liftF`). The lifts are as regular as the fields, and
their brackets are the lifts of the brackets, since a lift is related to its field by one
projection and to zero by the other. Raising an index splits along the same decomposition, which
gives O'Neill's Lemma 7.34 on gradients of lifted functions, and the index of a warped product is
the sum of the indices of the factors.

* `PseudoRiemannian.inlT IB IF x`, `PseudoRiemannian.inrT IB IF x`: the horizontal and vertical
  inclusions `T_b B → T_(b,p) (B × F) ← T_p F`, the derivatives of `b ↦ (b, p)` and `p ↦ (b, p)`.
* `PseudoRiemannian.liftB IB IF X`, `PseudoRiemannian.liftF IB IF V`: the lifts of vector fields
  on `B` and `F`.
* `PseudoRiemannian.IsWarpedProduct IB IF F f`: the metric of `B × F` is the warped metric.
* `PseudoRiemannian.warpedMetric IB IF F f hf hf0`: the warped metric, of class `C^n` for a `C^n`
  warping function and `C^n` metrics on the factors.

**Conventions**

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`.

**Implementation notes**

There is no type synonym for `B ×_f F`. A theorem about a warped product takes the fibrewise
instances on `B`, `F` and `B × F` with the defining hypothesis `IsWarpedProduct IB IF F f`, which
reads the metric of `B × F` through the derivatives of the projections; a metric built by
`warpedMetric` enters statements through `letI`. O'Neill takes `f` and the metrics smooth;
`IsWarpedProduct` asks no regularity of `f`.

## ii. Key results

* `PseudoRiemannian.inlT_add_inrT`, `PseudoRiemannian.tangentSpace_prod_ext`,
  `PseudoRiemannian.eq_of_inner_inlT_of_inner_inrT`: every tangent vector of `B × F` is horizontal
  plus vertical, and is determined by its projections, or by its pairings with horizontal and
  vertical vectors.
* `PseudoRiemannian.trace_tangentSpace_prod`: the trace on `T_(b,p) (B × F)` is the sum of the
  traces of the diagonal blocks.
* `PseudoRiemannian.contMDiffAt_liftB`, `PseudoRiemannian.contMDiffAt_liftF`: lifts are as regular
  as the fields.
* `PseudoRiemannian.mlieBracket_liftB_add_liftF`: the bracket of lifted fields is the lift of the
  brackets, `[X̃₁ + Ṽ₁, X̃₂ + Ṽ₂] = [X₁, X₂]~ + [V₁, V₂]~`.
* `PseudoRiemannian.mvfderiv_comp_fst`, `PseudoRiemannian.mvfderiv_comp_snd`: derivatives of
  functions pulled back from a factor, with no differentiability hypothesis.
* `PseudoRiemannian.isWarpedProduct_iff`: the defining hypothesis on horizontal-plus-vertical
  vectors, `⟪a + v, b + w⟫ = ⟪a, b⟫ + f² ⟪v, w⟫`.
* `PseudoRiemannian.IsWarpedProduct.mvfderiv_inner_liftB_add_liftF`: the derivative of the warped
  pairing of lifted fields.
* `PseudoRiemannian.IsWarpedProduct.mfderiv_fst_sharpL`,
  `PseudoRiemannian.IsWarpedProduct.mfderiv_snd_sharpL`: raising an index.
* `PseudoRiemannian.IsWarpedProduct.gradient_comp_fst`,
  `PseudoRiemannian.IsWarpedProduct.gradient_comp_snd`: gradients of lifted functions (O'Neill,
  Lemma 7.34).
* `PseudoRiemannian.IsWarpedProduct.index_eq`, `PseudoRiemannian.IsWarpedProduct.coindex_eq`: the
  index and coindex of a warped product are the sums of those of the factors;
  `PseudoRiemannian.IsWarpedProduct.isLorentzian` for a Lorentzian base and a negative definite
  fibre.
* `PseudoRiemannian.isWarpedProduct_warpedMetric`: the installed metric is a warped product.

## iii. Table of contents

- A. Horizontal and vertical tangent vectors
- B. Lifts of vector fields
- C. Functions pulled back from a factor
- D. Warped products
- E. The warped metric

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 7.33 and Lemma 7.34.
-/

open Bundle NormedSpace PseudoInnerProductSpace VectorField
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] (IF : ModelWithCorners ℝ EF HF)
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]

/-!
## A. Horizontal and vertical tangent vectors
-/

section Inclusions

@[expose] public section

/-- The _horizontal inclusion_ `T_b B → T_(b,p) (B × F)`, the derivative of `b ↦ (b, p)`
(`mfderiv_prodMk_left_eq_inlT`). -/
noncomputable def inlT (x : B × F) : TangentSpace IB x.1 →L[ℝ] TangentSpace (IB.prod IF) x :=
  ContinuousLinearMap.inl ℝ (TangentSpace IB x.1) (TangentSpace IF x.2)

/-- The _vertical inclusion_ `T_p F → T_(b,p) (B × F)`, the derivative of `p ↦ (b, p)`
(`mfderiv_prodMk_right_eq_inrT`). -/
noncomputable def inrT (x : B × F) : TangentSpace IF x.2 →L[ℝ] TangentSpace (IB.prod IF) x :=
  ContinuousLinearMap.inr ℝ (TangentSpace IB x.1) (TangentSpace IF x.2)

end

public section

variable {IB IF} (x : B × F)

lemma mfderiv_prodMk_left_eq_inlT :
    mfderiv IB (IB.prod IF) (fun b ↦ (b, x.2)) x.1 = inlT IB IF x :=
  mfderiv_prod_left

lemma mfderiv_prodMk_right_eq_inrT :
    mfderiv IF (IB.prod IF) (fun p ↦ (x.1, p)) x.2 = inrT IB IF x :=
  mfderiv_prod_right

/-!
`mfderiv_fst` and `mfderiv_snd` are `simp` lemmas, so the `simp` normal forms of the
projections of `inlT a`, `inrT v` and of lifted fields are stated with `ContinuousLinearMap.fst`
and `ContinuousLinearMap.snd`.
-/

@[simp] lemma fst_inlT (a : TangentSpace IB x.1) :
    ContinuousLinearMap.fst ℝ (TangentSpace IB x.1) (TangentSpace IF x.2) (inlT IB IF x a) = a :=
  rfl

@[simp] lemma snd_inlT (a : TangentSpace IB x.1) :
    ContinuousLinearMap.snd ℝ (TangentSpace IB x.1) (TangentSpace IF x.2) (inlT IB IF x a) = 0 :=
  rfl

@[simp] lemma fst_inrT (v : TangentSpace IF x.2) :
    ContinuousLinearMap.fst ℝ (TangentSpace IB x.1) (TangentSpace IF x.2) (inrT IB IF x v) = 0 :=
  rfl

@[simp] lemma snd_inrT (v : TangentSpace IF x.2) :
    ContinuousLinearMap.snd ℝ (TangentSpace IB x.1) (TangentSpace IF x.2) (inrT IB IF x v) = v :=
  rfl

lemma mfderiv_fst_inlT (a : TangentSpace IB x.1) :
    mfderiv (IB.prod IF) IB Prod.fst x (inlT IB IF x a) = a := by
  rw [mfderiv_fst]
  rfl

lemma mfderiv_snd_inlT (a : TangentSpace IB x.1) :
    mfderiv (IB.prod IF) IF Prod.snd x (inlT IB IF x a) = 0 := by
  rw [mfderiv_snd]
  rfl

lemma mfderiv_fst_inrT (v : TangentSpace IF x.2) :
    mfderiv (IB.prod IF) IB Prod.fst x (inrT IB IF x v) = 0 := by
  rw [mfderiv_fst]
  rfl

lemma mfderiv_snd_inrT (v : TangentSpace IF x.2) :
    mfderiv (IB.prod IF) IF Prod.snd x (inrT IB IF x v) = v := by
  rw [mfderiv_snd]
  rfl

/-- Every tangent vector of a product is horizontal plus vertical. -/
lemma inlT_add_inrT (u : TangentSpace (IB.prod IF) x) :
    inlT IB IF x (mfderiv (IB.prod IF) IB Prod.fst x u) +
      inrT IB IF x (mfderiv (IB.prod IF) IF Prod.snd x u) = u := by
  rw [mfderiv_fst, mfderiv_snd]
  exact Prod.ext (add_zero (Prod.fst (u : EB × EF))) (zero_add (Prod.snd (u : EB × EF)))

/-- Tangent vectors of a product are determined by their two projections. -/
lemma tangentSpace_prod_ext {u u' : TangentSpace (IB.prod IF) x}
    (h₁ : mfderiv (IB.prod IF) IB Prod.fst x u = mfderiv (IB.prod IF) IB Prod.fst x u')
    (h₂ : mfderiv (IB.prod IF) IF Prod.snd x u = mfderiv (IB.prod IF) IF Prod.snd x u') :
    u = u' := by
  rw [← inlT_add_inrT x u, ← inlT_add_inrT x u', h₁, h₂]

/-- A tangent vector of a product is determined by its pairings with horizontal and vertical
vectors, by nondegeneracy. -/
lemma eq_of_inner_inlT_of_inner_inrT
    [∀ x : B × F, PseudoInnerProductSpace ℝ (TangentSpace (IB.prod IF) x)]
    {u u' : TangentSpace (IB.prod IF) x}
    (h₁ : ∀ a, pseudoInner ℝ u (inlT IB IF x a) = pseudoInner ℝ u' (inlT IB IF x a))
    (h₂ : ∀ v, pseudoInner ℝ u (inrT IB IF x v) = pseudoInner ℝ u' (inrT IB IF x v)) : u = u' := by
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  rw [← inlT_add_inrT x w, pseudoInner_sub_left,
    pseudoInner_add_right, pseudoInner_add_right, h₁, h₂]
  ring

/-- Block trace on a product tangent space: the trace of an endomorphism of `T_(b,p) (B × F)`
is the sum of the traces of its horizontal and vertical diagonal blocks. -/
lemma trace_tangentSpace_prod [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF]
    (T : TangentSpace (IB.prod IF) x →ₗ[ℝ] TangentSpace (IB.prod IF) x) :
    LinearMap.trace ℝ (TangentSpace (IB.prod IF) x) T =
      LinearMap.trace ℝ (TangentSpace IB x.1)
          ((mfderiv (IB.prod IF) IB Prod.fst x).toLinearMap ∘ₗ T ∘ₗ (inlT IB IF x).toLinearMap) +
        LinearMap.trace ℝ (TangentSpace IF x.2)
          ((mfderiv (IB.prod IF) IF Prod.snd x).toLinearMap ∘ₗ T ∘ₗ
            (inrT IB IF x).toLinearMap) := by
  have : FiniteDimensional ℝ (TangentSpace IB x.1) := inferInstanceAs (FiniteDimensional ℝ EB)
  have : FiniteDimensional ℝ (TangentSpace IF x.2) := inferInstanceAs (FiniteDimensional ℝ EF)
  rw [mfderiv_fst, mfderiv_snd]
  exact LinearMap.trace_eq_trace_inl_add_trace_inr (R := ℝ) (M := TangentSpace IB x.1)
    (N := TangentSpace IF x.2) T

end

end Inclusions

/-!
## B. Lifts of vector fields
-/

section Lifts

@[expose] public section

/-- The _horizontal lift_ of a vector field on `B`: `X̃ (b, p) = inlT (X b)`. -/
noncomputable def liftB (X : Π b : B, TangentSpace IB b) :
    Π x : B × F, TangentSpace (IB.prod IF) x :=
  fun x ↦ inlT IB IF x (X x.1)

/-- The _vertical lift_ of a vector field on `F`: `Ṽ (b, p) = inrT (V p)`. -/
noncomputable def liftF (V : Π p : F, TangentSpace IF p) :
    Π x : B × F, TangentSpace (IB.prod IF) x :=
  fun x ↦ inrT IB IF x (V x.2)

end

public section

variable {IB IF}

lemma liftB_apply (X : Π b : B, TangentSpace IB b) (x : B × F) :
    liftB IB IF X x = inlT IB IF x (X x.1) :=
  rfl

lemma liftF_apply (V : Π p : F, TangentSpace IF p) (x : B × F) :
    liftF IB IF V x = inrT IB IF x (V x.2) :=
  rfl

@[simp] lemma liftB_zero : liftB IB IF (F := F) (0 : Π b : B, TangentSpace IB b) = 0 := by
  funext x
  exact map_zero (inlT IB IF x)

@[simp] lemma liftF_zero : liftF IB IF (B := B) (0 : Π p : F, TangentSpace IF p) = 0 := by
  funext x
  exact map_zero (inrT IB IF x)

lemma mfderiv_fst_liftB (X : Π b : B, TangentSpace IB b) (x : B × F) :
    mfderiv (IB.prod IF) IB Prod.fst x (liftB IB IF X x) = X x.1 :=
  mfderiv_fst_inlT x _

lemma mfderiv_snd_liftB (X : Π b : B, TangentSpace IB b) (x : B × F) :
    mfderiv (IB.prod IF) IF Prod.snd x (liftB IB IF X x) = 0 :=
  mfderiv_snd_inlT x _

lemma mfderiv_fst_liftF (V : Π p : F, TangentSpace IF p) (x : B × F) :
    mfderiv (IB.prod IF) IB Prod.fst x (liftF IB IF V x) = 0 :=
  mfderiv_fst_inrT x _

lemma mfderiv_snd_liftF (V : Π p : F, TangentSpace IF p) (x : B × F) :
    mfderiv (IB.prod IF) IF Prod.snd x (liftF IB IF V x) = V x.2 :=
  mfderiv_snd_inrT x _

@[simp] lemma fst_liftB (X : Π b : B, TangentSpace IB b) (x : B × F) :
    ContinuousLinearMap.fst ℝ (TangentSpace IB x.1) (TangentSpace IF x.2) (liftB IB IF X x) =
      X x.1 :=
  rfl

@[simp] lemma snd_liftB (X : Π b : B, TangentSpace IB b) (x : B × F) :
    ContinuousLinearMap.snd ℝ (TangentSpace IB x.1) (TangentSpace IF x.2) (liftB IB IF X x) = 0 :=
  rfl

@[simp] lemma fst_liftF (V : Π p : F, TangentSpace IF p) (x : B × F) :
    ContinuousLinearMap.fst ℝ (TangentSpace IB x.1) (TangentSpace IF x.2) (liftF IB IF V x) = 0 :=
  rfl

@[simp] lemma snd_liftF (V : Π p : F, TangentSpace IF p) (x : B × F) :
    ContinuousLinearMap.snd ℝ (TangentSpace IB x.1) (TangentSpace IF x.2) (liftF IB IF V x) =
      V x.2 :=
  rfl

lemma liftB_add (X Y : Π b : B, TangentSpace IB b) :
    liftB IB IF (F := F) (X + Y) = liftB IB IF X + liftB IB IF Y := by
  funext x
  exact map_add (inlT IB IF x) _ _

lemma liftF_add (V W : Π p : F, TangentSpace IF p) :
    liftF IB IF (B := B) (V + W) = liftF IB IF V + liftF IB IF W := by
  funext x
  exact map_add (inrT IB IF x) _ _

lemma liftB_smul (φ : B → ℝ) (X : Π b : B, TangentSpace IB b) :
    liftB IB IF (F := F) (φ • X) = (fun x : B × F ↦ φ x.1) • liftB IB IF X := by
  funext x
  exact map_smul (inlT IB IF x) _ _

lemma liftF_smul (ψ : F → ℝ) (V : Π p : F, TangentSpace IF p) :
    liftF IB IF (B := B) (ψ • V) = (fun x : B × F ↦ ψ x.2) • liftF IB IF V := by
  funext x
  exact map_smul (inrT IB IF x) _ _

lemma mfderiv_fst_liftB_add_liftF (X : Π b : B, TangentSpace IB b)
    (V : Π p : F, TangentSpace IF p) (x : B × F) :
    mfderiv (IB.prod IF) IB Prod.fst x (liftB IB IF X x + liftF IB IF V x) = X x.1 := by
  rw [map_add, liftB_apply, liftF_apply, mfderiv_fst_inlT, mfderiv_fst_inrT, add_zero]

lemma mfderiv_snd_liftB_add_liftF (X : Π b : B, TangentSpace IB b)
    (V : Π p : F, TangentSpace IF p) (x : B × F) :
    mfderiv (IB.prod IF) IF Prod.snd x (liftB IB IF X x + liftF IB IF V x) = V x.2 := by
  rw [map_add, liftB_apply, liftF_apply, mfderiv_snd_inlT, mfderiv_snd_inrT, zero_add]

variable [IsManifold IB 1 B] [IsManifold IF 1 F] {x : B × F} {n : ℕ∞ω}
  {X Y : Π b : B, TangentSpace IB b} {V W : Π p : F, TangentSpace IF p}

/-- Horizontal lifts are as regular as the field: the lift is the field paired with the zero
section, read through `equivTangentBundleProd`. -/
lemma contMDiffAt_liftB (hX : CMDiffAt n (T% X) x.1) :
    CMDiffAt n (T% (liftB IB IF (F := F) X)) x := by
  have h : ContMDiffAt (IB.prod IF) (IB.tangent.prod IF.tangent) n
      (fun y : B × F ↦ ((⟨y.1, X y.1⟩ : TangentBundle IB B), (⟨y.2, 0⟩ : TangentBundle IF F)))
      x :=
    (hX.comp x contMDiffAt_fst).prodMk
      ((contMDiff_zeroSection ℝ (TangentSpace IF : F → Type _)).contMDiffAt.comp x
        contMDiffAt_snd)
  exact contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp x h

/-- Vertical lifts are as regular as the field. -/
lemma contMDiffAt_liftF (hV : CMDiffAt n (T% V) x.2) :
    CMDiffAt n (T% (liftF IB IF (B := B) V)) x := by
  have h : ContMDiffAt (IB.prod IF) (IB.tangent.prod IF.tangent) n
      (fun y : B × F ↦ ((⟨y.1, 0⟩ : TangentBundle IB B), (⟨y.2, V y.2⟩ : TangentBundle IF F)))
      x :=
    ((contMDiff_zeroSection ℝ (TangentSpace IB : B → Type _)).contMDiffAt.comp x
      contMDiffAt_fst).prodMk (hV.comp x contMDiffAt_snd)
  exact contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp x h

lemma mdifferentiableAt_liftB (hX : MDiffAt (T% X) x.1) :
    MDiffAt (T% (liftB IB IF (F := F) X)) x := by
  have h : MDifferentiableAt (IB.prod IF) (IB.tangent.prod IF.tangent)
      (fun y : B × F ↦ ((⟨y.1, X y.1⟩ : TangentBundle IB B), (⟨y.2, 0⟩ : TangentBundle IF F)))
      x :=
    (hX.comp x mdifferentiableAt_fst).prodMk
      (((contMDiff_zeroSection ℝ (TangentSpace IF : F → Type _) (n := 1)).mdifferentiable
        one_ne_zero x.2).comp x mdifferentiableAt_snd)
  exact ((contMDiff_equivTangentBundleProd_symm (n := 1)).mdifferentiable one_ne_zero _).comp x h

lemma mdifferentiableAt_liftF (hV : MDiffAt (T% V) x.2) :
    MDiffAt (T% (liftF IB IF (B := B) V)) x := by
  have h : MDifferentiableAt (IB.prod IF) (IB.tangent.prod IF.tangent)
      (fun y : B × F ↦ ((⟨y.1, 0⟩ : TangentBundle IB B), (⟨y.2, V y.2⟩ : TangentBundle IF F)))
      x :=
    (((contMDiff_zeroSection ℝ (TangentSpace IB : B → Type _) (n := 1)).mdifferentiable
        one_ne_zero x.1).comp x mdifferentiableAt_fst).prodMk (hV.comp x mdifferentiableAt_snd)
  exact ((contMDiff_equivTangentBundleProd_symm (n := 1)).mdifferentiable one_ne_zero _).comp x h

lemma mdifferentiableAt_liftB_add_liftF (hX : MDiffAt (T% X) x.1) (hV : MDiffAt (T% V) x.2) :
    MDiffAt (T% (liftB IB IF X + liftF IB IF V : Π y : B × F, TangentSpace (IB.prod IF) y)) x :=
  mdifferentiableAt_add_section (mdifferentiableAt_liftB hX) (mdifferentiableAt_liftF hV)

lemma contMDiff_liftB (hX : CMDiff n (T% X)) : CMDiff n (T% (liftB IB IF (F := F) X)) :=
  fun x ↦ contMDiffAt_liftB (hX x.1)

lemma contMDiff_liftF (hV : CMDiff n (T% V)) : CMDiff n (T% (liftF IB IF (B := B) V)) :=
  fun x ↦ contMDiffAt_liftF (hV x.2)

/-- The bracket of lifted fields is the lift of the brackets:
`[X̃ + Ṽ, Ỹ + W̃] = [X, Y]~ + [V, W]~`. A field `X̃ + Ṽ` is `π_B`-related to `X` and
`π_F`-related to `V`, and related fields have related brackets. -/
lemma mlieBracket_liftB_add_liftF (hX : MDiffAt (T% X) x.1) (hY : MDiffAt (T% Y) x.1)
    (hV : MDiffAt (T% V) x.2) (hW : MDiffAt (T% W) x.2) :
    mlieBracket (IB.prod IF) (liftB IB IF X + liftF IB IF V) (liftB IB IF Y + liftF IB IF W) x =
      liftB IB IF (mlieBracket IB X Y) x + liftF IB IF (mlieBracket IF V W) x := by
  have hXV := mdifferentiableAt_liftB_add_liftF hX hV
  have hYW := mdifferentiableAt_liftB_add_liftF hY hW
  apply tangentSpace_prod_ext x
  · rw [mfderiv_fst_liftB_add_liftF]
    exact mfderiv_apply_mlieBracket_of_related_of_mdifferentiableAt
      (f := (Prod.fst : B × F → B)) (n := 2) (contMDiffAt_fst (I := IB) (J := IF)) (by simp)
      hXV hYW hX hY
      (Filter.Eventually.of_forall fun y ↦ mfderiv_fst_liftB_add_liftF X V y)
      (Filter.Eventually.of_forall fun y ↦ mfderiv_fst_liftB_add_liftF Y W y)
  · rw [mfderiv_snd_liftB_add_liftF]
    exact mfderiv_apply_mlieBracket_of_related_of_mdifferentiableAt
      (f := (Prod.snd : B × F → F)) (n := 2) (contMDiffAt_snd (I := IB) (J := IF)) (by simp)
      hXV hYW hV hW
      (Filter.Eventually.of_forall fun y ↦ mfderiv_snd_liftB_add_liftF X V y)
      (Filter.Eventually.of_forall fun y ↦ mfderiv_snd_liftB_add_liftF Y W y)

lemma mlieBracket_liftB_liftB (hX : MDiffAt (T% X) x.1) (hY : MDiffAt (T% Y) x.1) :
    mlieBracket (IB.prod IF) (liftB IB IF X) (liftB IB IF Y) x =
      liftB IB IF (mlieBracket IB X Y) x := by
  have h := mlieBracket_liftB_add_liftF (V := (0 : Π p : F, TangentSpace IF p))
    (W := 0) (x := x) hX hY
    (mdifferentiableAt_zeroSection ..) (mdifferentiableAt_zeroSection ..)
  simpa using h

lemma mlieBracket_liftF_liftF (hV : MDiffAt (T% V) x.2) (hW : MDiffAt (T% W) x.2) :
    mlieBracket (IB.prod IF) (liftF IB IF V) (liftF IB IF W) x =
      liftF IB IF (mlieBracket IF V W) x := by
  have h := mlieBracket_liftB_add_liftF (X := (0 : Π b : B, TangentSpace IB b))
    (Y := 0) (x := x)
    (mdifferentiableAt_zeroSection ..) (mdifferentiableAt_zeroSection ..) hV hW
  simpa using h

lemma mlieBracket_liftB_liftF (hX : MDiffAt (T% X) x.1) (hW : MDiffAt (T% W) x.2) :
    mlieBracket (IB.prod IF) (liftB IB IF X) (liftF IB IF W) x = 0 := by
  have h := mlieBracket_liftB_add_liftF (Y := 0) (V := (0 : Π p : F, TangentSpace IF p))
    (x := x) hX
    (mdifferentiableAt_zeroSection ..) (mdifferentiableAt_zeroSection ..) hW
  simpa using h

lemma mlieBracket_liftF_liftB (hV : MDiffAt (T% V) x.2) (hY : MDiffAt (T% Y) x.1) :
    mlieBracket (IB.prod IF) (liftF IB IF V) (liftB IB IF Y) x = 0 := by
  rw [mlieBracket_swap_apply, mlieBracket_liftB_liftF hY hV, neg_zero]

end

end Lifts

/-!
## C. Functions pulled back from a factor
-/

section Pullback

variable {IB IF} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

public section

/-- The derivative of a function pulled back from the base is its derivative applied to the
horizontal component. No differentiability is needed: both sides vanish where `φ` is not
differentiable. -/
lemma mvfderiv_comp_fst (φ : B → W) (x : B × F) (u : TangentSpace (IB.prod IF) x) :
    mvfderiv (IB.prod IF) (fun y ↦ φ y.1) x u =
      mvfderiv IB φ x.1 (mfderiv (IB.prod IF) IB Prod.fst x u) := by
  by_cases hφ : MDiffAt φ x.1
  · exact mvfderiv_comp_apply (g := φ) (f := Prod.fst) x hφ mdifferentiableAt_fst u
  · have hm : MDifferentiableAt IB (IB.prod IF) (fun b : B ↦ (b, x.2)) x.1 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hφ' : ¬ MDifferentiableAt (IB.prod IF) 𝓘(ℝ, W) (fun y ↦ φ y.1) x := fun h ↦
      hφ (by have h' := h.comp x.1 hm; exact h')
    simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hφ,
      mfderiv_zero_of_not_mdifferentiableAt hφ']

/-- The derivative of a function pulled back from the fibre is its derivative applied to the
vertical component. -/
lemma mvfderiv_comp_snd (ψ : F → W) (x : B × F) (u : TangentSpace (IB.prod IF) x) :
    mvfderiv (IB.prod IF) (fun y ↦ ψ y.2) x u =
      mvfderiv IF ψ x.2 (mfderiv (IB.prod IF) IF Prod.snd x u) := by
  by_cases hψ : MDiffAt ψ x.2
  · exact mvfderiv_comp_apply (g := ψ) (f := Prod.snd) x hψ mdifferentiableAt_snd u
  · have hm : MDifferentiableAt IF (IB.prod IF) (fun p : F ↦ (x.1, p)) x.2 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hψ' : ¬ MDifferentiableAt (IB.prod IF) 𝓘(ℝ, W) (fun y ↦ ψ y.2) x := fun h ↦
      hψ (by have h' := h.comp x.2 hm; exact h')
    simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hψ,
      mfderiv_zero_of_not_mdifferentiableAt hψ']

/-- The **product rule** for a product of functions pulled back from the two factors. -/
lemma mvfderiv_comp_fst_mul_comp_snd {φ : B → ℝ} {ψ : F → ℝ} {x : B × F} (hφ : MDiffAt φ x.1)
    (hψ : MDiffAt ψ x.2) (u : TangentSpace (IB.prod IF) x) :
    mvfderiv (IB.prod IF) (fun y ↦ φ y.1 * ψ y.2) x u =
      mvfderiv IB φ x.1 (mfderiv (IB.prod IF) IB Prod.fst x u) * ψ x.2 +
        φ x.1 * mvfderiv IF ψ x.2 (mfderiv (IB.prod IF) IF Prod.snd x u) := by
  have h₁ : MDiffAt (fun y : B × F ↦ φ y.1) x := hφ.comp x mdifferentiableAt_fst
  have h₂ : MDiffAt (fun y : B × F ↦ ψ y.2) x := hψ.comp x mdifferentiableAt_snd
  rw [mvfderiv_fun_mul h₁ h₂]
  simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_comp_fst, mvfderiv_comp_snd]
  ring

end

end Pullback

/-!
## D. Warped products
-/

section Warped

variable (F) [∀ b : B, PseudoInnerProductSpace ℝ (TangentSpace IB b)]
  [∀ p : F, PseudoInnerProductSpace ℝ (TangentSpace IF p)]
  [∀ x : B × F, PseudoInnerProductSpace ℝ (TangentSpace (IB.prod IF) x)]

@[expose] public section

/-- `B × F` is the _warped product_ `B ×_f F`: the metric of `B × F` is
`g = π_B^* g_B + (f ∘ π_B)² π_F^* g_F`, read through the derivatives of the projections, for a
positive warping function `f` (O'Neill, Def. 7.33). `warpedMetric` installs such a metric. -/
structure IsWarpedProduct (f : B → ℝ) : Prop where
  /-- The warping function is positive. -/
  pos : ∀ b, 0 < f b
  /-- The metric is `π_B^* g_B + (f ∘ π_B)² π_F^* g_F`. -/
  inner_eq : ∀ (x : B × F) (u v : TangentSpace (IB.prod IF) x),
    pseudoInner ℝ u v =
      pseudoInner ℝ (mfderiv (IB.prod IF) IB Prod.fst x u) (mfderiv (IB.prod IF) IB Prod.fst x v) +
        f x.1 ^ 2 *
          pseudoInner ℝ (mfderiv (IB.prod IF) IF Prod.snd x u)
            (mfderiv (IB.prod IF) IF Prod.snd x v)

end

namespace IsWarpedProduct

variable {IB IF F} {f : B → ℝ} (hW : IsWarpedProduct IB IF F f) (x : B × F)

include hW

public section

lemma ne_zero (b : B) : f b ≠ 0 :=
  (hW.pos b).ne'

/-- The warped metric on horizontal-plus-vertical vectors:
`⟪a + v, b + w⟫ = ⟪a, b⟫ + f² ⟪v, w⟫`, the defining formula read on the splitting
`inlT_add_inrT`. -/
lemma inner_inlT_add_inrT (a b : TangentSpace IB x.1) (v w : TangentSpace IF x.2) :
    pseudoInner ℝ (inlT IB IF x a + inrT IB IF x v) (inlT IB IF x b + inrT IB IF x w) =
      pseudoInner ℝ a b + f x.1 ^ 2 * pseudoInner ℝ v w := by
  rw [hW.inner_eq]
  simp only [map_add, mfderiv_fst_inlT, mfderiv_fst_inrT, mfderiv_snd_inlT, mfderiv_snd_inrT,
    add_zero, zero_add]

lemma inner_inlT_inlT (a b : TangentSpace IB x.1) :
    pseudoInner ℝ (inlT IB IF x a) (inlT IB IF x b) = pseudoInner ℝ a b := by
  simpa using hW.inner_inlT_add_inrT x a b 0 0

lemma inner_inlT_inrT (a : TangentSpace IB x.1) (w : TangentSpace IF x.2) :
    pseudoInner ℝ (inlT IB IF x a) (inrT IB IF x w) = 0 := by
  simpa using hW.inner_inlT_add_inrT x a 0 0 w

lemma inner_inrT_inlT (v : TangentSpace IF x.2) (b : TangentSpace IB x.1) :
    pseudoInner ℝ (inrT IB IF x v) (inlT IB IF x b) = 0 := by
  simpa using hW.inner_inlT_add_inrT x 0 b v 0

lemma inner_inrT_inrT (v w : TangentSpace IF x.2) :
    pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x w) = f x.1 ^ 2 * pseudoInner ℝ v w := by
  simpa using hW.inner_inlT_add_inrT x 0 0 v w

omit hW in
/-- The defining hypothesis on horizontal-plus-vertical vectors: a metric on `B × F` is the
warped metric exactly when it reads `⟪a + v, b + w⟫ = ⟪a, b⟫ + f² ⟪v, w⟫` in the splitting
`inlT_add_inrT`. -/
lemma _root_.PseudoRiemannian.isWarpedProduct_iff :
    IsWarpedProduct IB IF F f ↔ (∀ b, 0 < f b) ∧ ∀ (x : B × F) (a b : TangentSpace IB x.1)
      (v w : TangentSpace IF x.2), pseudoInner ℝ (inlT IB IF x a + inrT IB IF x v)
        (inlT IB IF x b + inrT IB IF x w) = pseudoInner ℝ a b + f x.1 ^ 2 * pseudoInner ℝ v w := by
  refine ⟨fun h ↦ ⟨h.pos, h.inner_inlT_add_inrT⟩, fun ⟨hpos, h⟩ ↦ ⟨hpos, fun x u v ↦ ?_⟩⟩
  conv_lhs => rw [← inlT_add_inrT x u, ← inlT_add_inrT x v]
  exact h x _ _ _ _

/-- The warped metric on lifted fields: `⟪X̃ + Ṽ, X̃' + Ṽ'⟫ = ⟪X, X'⟫ ∘ π_B + f² ⟪V, V'⟫ ∘ π_F`. -/
lemma inner_liftB_add_liftF (X X' : Π b : B, TangentSpace IB b)
    (V V' : Π p : F, TangentSpace IF p) :
    pseudoInner ℝ (liftB IB IF X x + liftF IB IF V x) (liftB IB IF X' x + liftF IB IF V' x) =
      pseudoInner ℝ (X x.1) (X' x.1) + f x.1 ^ 2 * pseudoInner ℝ (V x.2) (V' x.2) :=
  hW.inner_inlT_add_inrT x _ _ _ _

/-- The derivative of the warped pairing of lifted fields: differentiating
`⟪X, X'⟫ ∘ π_B + (f ∘ π_B)² ⟪V, V'⟫ ∘ π_F` along `u` gives
`d⟪X, X'⟫ (dπ_B u) + 2 f df (dπ_B u) ⟪V, V'⟫ + f² d⟪V, V'⟫ (dπ_F u)`. -/
lemma mvfderiv_inner_liftB_add_liftF [IsManifold IB 1 B] [IsManifold IF 1 F]
    [IsContMDiffPseudoRiemannianBundle IB 1 EB (TangentSpace IB : B → Type _)]
    [IsContMDiffPseudoRiemannianBundle IF 1 EF (TangentSpace IF : F → Type _)]
    {X X' : Π b : B, TangentSpace IB b} {V V' : Π p : F, TangentSpace IF p}
    (hX : MDiffAt (T% X) x.1) (hX' : MDiffAt (T% X') x.1) (hV : MDiffAt (T% V) x.2)
    (hV' : MDiffAt (T% V') x.2) (hf : MDiffAt f x.1) (u : TangentSpace (IB.prod IF) x) :
    mvfderiv (IB.prod IF)
        (fun y ↦ pseudoInner ℝ (liftB IB IF X y + liftF IB IF V y) (liftB IB IF X' y +
          liftF IB IF V' y))
        x u =
      mvfderiv IB (fun b ↦ pseudoInner ℝ (X b) (X' b)) x.1 (mfderiv (IB.prod IF) IB Prod.fst x u) +
        2 * f x.1 * mvfderiv IB f x.1 (mfderiv (IB.prod IF) IB Prod.fst x u) *
          pseudoInner ℝ (V x.2) (V' x.2) +
        f x.1 ^ 2 * mvfderiv IF (fun p ↦ pseudoInner ℝ (V p) (V' p)) x.2
          (mfderiv (IB.prod IF) IF Prod.snd x u) := by
  set φ : B → ℝ := fun b ↦ pseudoInner ℝ (X b) (X' b)
  set ψ : F → ℝ := fun p ↦ pseudoInner ℝ (V p) (V' p)
  have h₁ : MDiffAt (fun y : B × F ↦ φ y.1) x := (hX.pseudoInner_bundle hX').comp x
    mdifferentiableAt_fst
  have h₂ : MDiffAt (fun y : B × F ↦ f y.1) x := hf.comp x mdifferentiableAt_fst
  have h₃ : MDiffAt (fun y : B × F ↦ ψ y.2) x := (hV.pseudoInner_bundle hV').comp x
    mdifferentiableAt_snd
  have hfun : (fun y ↦ pseudoInner ℝ (liftB IB IF X y + liftF IB IF V y)
      (liftB IB IF X' y + liftF IB IF V' y)) = fun y ↦ φ y.1 + f y.1 * f y.1 * ψ y.2 := by
    funext y
    exact (hW.inner_inlT_add_inrT y _ _ _ _).trans (by ring)
  have h₄ : MDiffAt (fun y : B × F ↦ f y.1 * f y.1) x := h₂.mul h₂
  have h₅ : MDiffAt (fun y : B × F ↦ f y.1 * f y.1 * ψ y.2) x := h₄.mul h₃
  rw [hfun, mvfderiv_fun_add h₁ h₅, mvfderiv_fun_mul h₄ h₃, mvfderiv_fun_mul h₂ h₂]
  simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_comp_fst, mvfderiv_comp_snd]
  ring

/-- The derivative of a quotient by the warping function, which vanishes nowhere. -/
lemma mvfderiv_div_apply {g : B → ℝ} {b : B} (hg : MDiffAt g b) (hf : MDiffAt f b)
    (u : TangentSpace IB b) :
    mvfderiv IB (fun b' ↦ g b' / f b') b u =
      (mvfderiv IB g b u - g b / f b * mvfderiv IB f b u) / f b := by
  have hf0 := hW.ne_zero b
  have hfun : (fun b' ↦ f b' * (g b' / f b')) = g := by
    funext b'
    field_simp [hW.ne_zero b']
  have hq : MDiffAt (fun b' ↦ g b' / f b') b := hg.div hf hf0
  have h := congrArg (fun L ↦ L u) (mvfderiv_fun_mul hf hq)
  simp only [hfun, add_apply, smul_apply, smul_eq_mul] at h
  rw [eq_div_iff hf0]
  linarith

/-- Raising an index on a warped product, horizontal part: `dπ_B (♯α) = ♯_B (α ∘ inlT)`. -/
lemma mfderiv_fst_sharpL [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF]
    (α : TangentSpace (IB.prod IF) x →L[ℝ] ℝ) :
    mfderiv (IB.prod IF) IB Prod.fst x (sharpL (TangentSpace (IB.prod IF) x) α) =
      sharpL (TangentSpace IB x.1) (α ∘L inlT IB IF x) := by
  apply (flatEquiv ℝ (TangentSpace IB x.1)).injective
  ext b
  rw [flatEquiv_apply, flatEquiv_apply, pseudoInner_sharpL_left, ContinuousLinearMap.comp_apply,
    ← hW.inner_inlT_inlT x, ← pseudoInner_sharpL_left (inlT IB IF x b) α]
  conv_rhs => rw [← inlT_add_inrT x (sharpL (TangentSpace (IB.prod IF) x) α)]
  rw [pseudoInner_add_left, hW.inner_inrT_inlT, add_zero]

/-- Raising an index on a warped product, vertical part:
`dπ_F (♯α) = f⁻² ♯_F (α ∘ inrT)`. -/
lemma mfderiv_snd_sharpL [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF]
    (α : TangentSpace (IB.prod IF) x →L[ℝ] ℝ) :
    mfderiv (IB.prod IF) IF Prod.snd x (sharpL (TangentSpace (IB.prod IF) x) α) =
      (f x.1 ^ 2)⁻¹ • sharpL (TangentSpace IF x.2) (α ∘L inrT IB IF x) := by
  have hf0 := pow_ne_zero 2 (hW.ne_zero x.1)
  apply (flatEquiv ℝ (TangentSpace IF x.2)).injective
  ext z
  rw [flatEquiv_apply, flatEquiv_apply, real_pseudoInner_smul_left,
    pseudoInner_sharpL_left, ContinuousLinearMap.comp_apply, ← pseudoInner_sharpL_left
      (inrT IB IF x z) α]
  conv_rhs => rw [← inlT_add_inrT x (sharpL (TangentSpace (IB.prod IF) x) α)]
  rw [pseudoInner_add_left, hW.inner_inlT_inrT, zero_add, hW.inner_inrT_inrT,
    inv_mul_cancel_left₀ hf0]

/-- The gradient of a function lifted from the base is the lift of its gradient (O'Neill,
Lemma 7.34). -/
lemma gradient_comp_fst [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF] (h : B → ℝ) :
    gradient (IB.prod IF) (fun y : B × F ↦ h y.1) x = inlT IB IF x (gradient IB h x.1) := by
  apply tangentSpace_prod_ext x
  · rw [gradient, hW.mfderiv_fst_sharpL, mfderiv_fst_inlT, gradient]
    congr 1
    ext a
    rw [ContinuousLinearMap.comp_apply, mvfderiv_comp_fst, mfderiv_fst_inlT]
  · rw [gradient, hW.mfderiv_snd_sharpL, mfderiv_snd_inlT]
    have h0 : mvfderiv (IB.prod IF) (fun y : B × F ↦ h y.1) x ∘L inrT IB IF x = 0 := by
      ext v
      rw [ContinuousLinearMap.comp_apply, mvfderiv_comp_fst, mfderiv_fst_inrT, map_zero]
      rfl
    rw [h0, map_zero, smul_zero]

/-- The gradient of a function lifted from the fibre is `f⁻²` times the lift of its gradient. -/
lemma gradient_comp_snd [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF] (k : F → ℝ) :
    gradient (IB.prod IF) (fun y : B × F ↦ k y.2) x =
      (f x.1 ^ 2)⁻¹ • inrT IB IF x (gradient IF k x.2) := by
  apply tangentSpace_prod_ext x
  · rw [gradient, hW.mfderiv_fst_sharpL, map_smul, mfderiv_fst_inrT, smul_zero]
    have h0 : mvfderiv (IB.prod IF) (fun y : B × F ↦ k y.2) x ∘L inlT IB IF x = 0 := by
      ext a
      rw [ContinuousLinearMap.comp_apply, mvfderiv_comp_snd, mfderiv_snd_inlT, map_zero]
      rfl
    rw [h0, map_zero]
  · rw [gradient, hW.mfderiv_snd_sharpL, map_smul, mfderiv_snd_inrT, gradient]
    congr 2
    ext v
    rw [ContinuousLinearMap.comp_apply, mvfderiv_comp_snd, mfderiv_snd_inrT]

/-- The index of a warped product is the sum of the indices of base and fibre: the factor
`f² > 0` does not change the signature of the fibre. -/
lemma index_eq [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF] :
    index (IB.prod IF) x = index IB x.1 + index IF x.2 := by
  have : FiniteDimensional ℝ (TangentSpace IB x.1) := inferInstanceAs (FiniteDimensional ℝ EB)
  have : FiniteDimensional ℝ (TangentSpace IF x.2) := inferInstanceAs (FiniteDimensional ℝ EF)
  let φ : TangentSpace (IB.prod IF) x ≃ₗ[ℝ] TangentSpace IB x.1 × TangentSpace IF x.2 :=
    LinearEquiv.refl ℝ (TangentSpace IB x.1 × TangentSpace IF x.2)
  have hf : 0 < f x.1 ^ 2 := pow_pos (hW.pos x.1) 2
  have : NeZero (f x.1 ^ 2) := ⟨hf.ne'⟩
  have h (u v : TangentSpace (IB.prod IF) x) : pseudoInner ℝ u v = pseudoInner ℝ (φ u).1 (φ v).1 +
      (letI := rescale (V := TangentSpace IF x.2) (f x.1 ^ 2); pseudoInner ℝ (φ u).2 (φ v).2) := by
    rw [pseudoInner_rescale, hW.inner_eq, mfderiv_fst, mfderiv_snd]
    rfl
  have key : index (IB.prod IF) x = index IB x.1 +
      (letI := rescale (V := TangentSpace IF x.2) (f x.1 ^ 2);
        PseudoInnerProductSpace.index (TangentSpace IF x.2)) :=
    letI := rescale (V := TangentSpace IF x.2) (f x.1 ^ 2)
    index_eq_add_of_inner_eq_add φ h
  rw [index_rescale_of_pos hf] at key
  exact key

/-- The coindex of a warped product is the sum of the coindices of base and fibre. -/
lemma coindex_eq [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF] :
    coindex (IB.prod IF) x = coindex IB x.1 + coindex IF x.2 := by
  have : FiniteDimensional ℝ (TangentSpace IB x.1) := inferInstanceAs (FiniteDimensional ℝ EB)
  have : FiniteDimensional ℝ (TangentSpace IF x.2) := inferInstanceAs (FiniteDimensional ℝ EF)
  let φ : TangentSpace (IB.prod IF) x ≃ₗ[ℝ] TangentSpace IB x.1 × TangentSpace IF x.2 :=
    LinearEquiv.refl ℝ (TangentSpace IB x.1 × TangentSpace IF x.2)
  have hf : 0 < f x.1 ^ 2 := pow_pos (hW.pos x.1) 2
  have : NeZero (f x.1 ^ 2) := ⟨hf.ne'⟩
  have h (u v : TangentSpace (IB.prod IF) x) : pseudoInner ℝ u v = pseudoInner ℝ (φ u).1 (φ v).1 +
      (letI := rescale (V := TangentSpace IF x.2) (f x.1 ^ 2); pseudoInner ℝ (φ u).2 (φ v).2) := by
    rw [pseudoInner_rescale, hW.inner_eq, mfderiv_fst, mfderiv_snd]
    rfl
  have key : coindex (IB.prod IF) x = coindex IB x.1 +
      (letI := rescale (V := TangentSpace IF x.2) (f x.1 ^ 2);
        PseudoInnerProductSpace.coindex (TangentSpace IF x.2)) :=
    letI := rescale (V := TangentSpace IF x.2) (f x.1 ^ 2)
    coindex_eq_add_of_inner_eq_add φ h
  rw [coindex_rescale_of_pos hf] at key
  exact key

/-- A warped product of a Lorentzian base and a negative definite fibre is Lorentzian, as are
Robertson–Walker spacetimes and the static spherically symmetric spacetimes written with the
negative definite fibre metric. -/
lemma isLorentzian [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF] [IsLorentzian IB B]
    (hF : ∀ p : F, coindex IF p = 0) : IsLorentzian (IB.prod IF) (B × F) :=
  ⟨fun x ↦ by rw [hW.coindex_eq, coindex_eq_one, hF, add_zero]⟩

end

end IsWarpedProduct

end Warped

/-!
## E. The warped metric
-/

section Metric

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF]
  [∀ b : B, PseudoInnerProductSpace ℝ (TangentSpace IB b)]
  [∀ p : F, PseudoInnerProductSpace ℝ (TangentSpace IF p)]
  [IsManifold IB 1 B] [IsManifold IF 1 F] {n : ℕ∞ω} [IsManifold IB (n + 1) B]
  [IsManifold IF (n + 1) F]
  [IsContMDiffPseudoRiemannianBundle IB n EB (TangentSpace IB : B → Type _)]
  [IsContMDiffPseudoRiemannianBundle IF n EF (TangentSpace IF : F → Type _)]

@[expose] public section

variable (F)

/-- The _warped metric_ `π_B^* g_B + (f ∘ π_B)² π_F^* g_F` on `B × F`, of class `C^n` for a `C^n`
warping function and `C^n` metrics on the factors. -/
noncomputable def warpedMetric (f : B → ℝ) (hf : ContMDiff IB 𝓘(ℝ) n f) (hf0 : ∀ b, 0 < f b) :
    PseudoRiemannianMetric (IB.prod IF) n (B × F) where
  pseudoInner x := pullbackForm (IB.prod IF) IB Prod.fst x +
    (f x.1 ^ 2) • pullbackForm (IB.prod IF) IF Prod.snd x
  symm x u v := by
    simp only [add_apply, smul_apply, pullbackForm_apply, real_pseudoInner_comm]
  nondegenerate x u hu := by
    have h₁ : mfderiv (IB.prod IF) IB Prod.fst x u = 0 :=
      eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun a ↦ by
        have h := hu (inlT IB IF x a)
        simp only [add_apply, smul_apply, pullbackForm_apply, mfderiv_fst_inlT, mfderiv_snd_inlT,
          pseudoInner_zero_right, smul_zero, add_zero] at h
        exact h
    have h₂ : mfderiv (IB.prod IF) IF Prod.snd x u = 0 :=
      eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun v ↦ by
        have h := hu (inrT IB IF x v)
        simp only [add_apply, smul_apply, pullbackForm_apply, mfderiv_fst_inrT, mfderiv_snd_inrT,
          pseudoInner_zero_right, zero_add, smul_eq_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (hf0 x.1).ne')
    rw [← inlT_add_inrT x u, h₁, h₂, map_zero, map_zero, add_zero]
  contMDiff := by
    have h₁ := contMDiff_pullbackForm (I := IB.prod IF) (J := IB) (n := n)
      (contMDiff_fst (I := IB) (J := IF) (M := B) (N := F))
    have h₂ := contMDiff_pullbackForm (I := IB.prod IF) (J := IF) (n := n)
      (contMDiff_snd (I := IB) (J := IF) (M := B) (N := F))
    have hf2 : ContMDiff (IB.prod IF) 𝓘(ℝ) n (fun x : B × F ↦ f x.1 ^ 2) :=
      (contDiff_id.pow 2).comp_contMDiff (hf.comp contMDiff_fst)
    exact h₁.add_section (hf2.smul_section h₂)

end

public section

variable (F)

/-- The metric built by `warpedMetric` is a warped product. -/
lemma isWarpedProduct_warpedMetric (f : B → ℝ) (hf : ContMDiff IB 𝓘(ℝ) n f)
    (hf0 : ∀ b, 0 < f b) :
    letI := (warpedMetric IB IF F f hf hf0).toPseudoInnerProductSpace
    IsWarpedProduct IB IF F f :=
  letI := (warpedMetric IB IF F f hf hf0).toPseudoInnerProductSpace
  ⟨hf0, fun x u v ↦ by
    change pullbackForm (IB.prod IF) IB Prod.fst x u v +
      (f x.1 ^ 2) • pullbackForm (IB.prod IF) IF Prod.snd x u v = _
    rw [pullbackForm_apply, pullbackForm_apply, smul_eq_mul]⟩

end

end Metric

end PseudoRiemannian
