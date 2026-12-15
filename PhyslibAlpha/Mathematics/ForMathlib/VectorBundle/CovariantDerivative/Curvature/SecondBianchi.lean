/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Regularity
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# The second Bianchi identity

The covariant derivative `∇R` of the curvature of a connection on a vector bundle `V` is the
induced connection on `Hom(TM, Hom(TM, End V))` applied to the curvature tensor; a connection on
the tangent bundle differentiates the two direction slots.

## i. Overview

When that connection is torsion-free,
the cyclic sum of `(∇_X R)(Y, Z)` vanishes.

The proof expands curvature as the commutator `[∇_Y, ∇_Z] - ∇_[Y,Z]`: the operator Jacobi
identity cancels the triple derivatives, the Jacobi identity for Lie brackets removes the
iterated bracket, and vanishing torsion turns the derivatives of the direction fields into
brackets. No metric is used.

**Implementation notes**

The base is a `C³` manifold, `V` a `C³` bundle and `∇` a `C²` connection on `V` (hence `C¹`, by
`CovariantDerivative.ContMDiffCovariantDerivative.instOfTwo`), so that its curvature is a `C¹`
section. The connection on the tangent bundle needs no regularity, only zero torsion. For
`V = TM` the bundle hypothesis follows from a `C⁴` manifold. O'Neill states the identity for the
Levi-Civita connection of a smooth metric; here `∇` is any `C²` connection on any finite-rank
`C³` vector bundle over a manifold with corners, and no metric is involved.

## ii. Key results

* `CovariantDerivative.mdifferentiableAt_curvatureTensor_apply`: `R(Y, Z)σ` is differentiable.
* `CovariantDerivative.homBundle_curvatureTensor_apply`: the Leibniz expansion of `∇R` on
  differentiable fields and sections.
* `CovariantDerivative.homBundle_curvatureTensor_swap`: `∇R` is alternating in its two
  direction slots.
* `CovariantDerivative.cov_curvatureTensor_eq_cov_curvature`: differentiating the tensor
  section `R(Y, Z)σ` is differentiating the commutator section.
* `CovariantDerivative.curvature_secondBianchi`: the cyclic identity for the commutator on
  `C²` direction fields and a `C³` section.
* `CovariantDerivative.curvatureTensor_secondBianchi`: the **second Bianchi identity**
  `(∇_u R)(v, w) + (∇_v R)(w, u) + (∇_w R)(u, v) = 0`.

## iii. Table of contents

- A. The second Bianchi identity

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (Proposition 3.37).
-/

/-!
## A. The second Bianchi identity
-/

public section

open Bundle (TotalSpace)
open FiberBundle Filter Set VectorField
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 3 F V I]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 2]

/-- The section `R(Y, Z)σ` of a `C²` connection is differentiable for differentiable inputs. -/
lemma mdifferentiableAt_curvatureTensor_apply {Y Z : Π x : M, TangentSpace I x}
    {σ : Π x : M, V x} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (hσ : MDiffAt (T% σ) x) :
    MDiffAt (T% (fun y ↦ cov.curvatureTensor y (Y y) (Z y) (σ y))) x := by
  have hR := (contMDiffAt_hom_section_of_apply (m := 2) (n := 1) (ϕ := cov.curvatureTensor) x
    fun _ hs _ hY ↦ cov.contMDiffOn_curvatureTensor_apply hs hY).mdifferentiableAt one_ne_zero
  exact ((hR.clm_bundle_apply hY).clm_bundle_apply hZ).clm_bundle_apply hσ

/-- The Leibniz expansion of `∇R`: the Hom connections peel off the three slots in turn. The
curvature of a `C²` connection is a differentiable section, so no junk value occurs. -/
lemma homBundle_curvatureTensor_apply {Y Z : Π x : M, TangentSpace I x} {σ : Π x : M, V x}
    {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (hσ : MDiffAt (T% σ) x)
    (u : TangentSpace I x) :
    covT.homBundle (covT.homBundle (cov.homBundle cov)) cov.curvatureTensor x u (Y x) (Z x)
        (σ x) =
      cov (fun y ↦ cov.curvatureTensor y (Y y) (Z y) (σ y)) x u -
        cov.curvatureTensor x (covT Y x u) (Z x) (σ x) -
        cov.curvatureTensor x (Y x) (covT Z x u) (σ x) -
        cov.curvatureTensor x (Y x) (Z x) (cov σ x u) := by
  have hR := (contMDiffAt_hom_section_of_apply (m := 2) (n := 1) (ϕ := cov.curvatureTensor) x
    fun _ hs _ hY ↦ cov.contMDiffOn_curvatureTensor_apply hs hY).mdifferentiableAt one_ne_zero
  have hRY := hR.clm_bundle_apply hY
  have hRYZ := hRY.clm_bundle_apply hZ
  rw [covT.homBundle_apply (covT.homBundle (cov.homBundle cov)) hR hY u]
  simp only [sub_apply]
  rw [covT.homBundle_apply (cov.homBundle cov) hRY hZ u]
  simp only [sub_apply]
  rw [cov.homBundle_apply cov hRYZ hσ u]
  abel

/-- `∇R` is alternating in its direction slots, as `R` is. -/
lemma homBundle_curvatureTensor_swap (x : M) (u v w : TangentSpace I x) :
    covT.homBundle (covT.homBundle (cov.homBundle cov)) cov.curvatureTensor x u v w =
      -covT.homBundle (covT.homBundle (cov.homBundle cov)) cov.curvatureTensor x u w v := by
  ext z
  have hY := mdifferentiableAt_extend I E v
  have hZ := mdifferentiableAt_extend I E w
  have hσ := mdifferentiableAt_extend I F z
  have hT := cov.mdifferentiableAt_curvatureTensor_apply hY hZ hσ
  have hsw : (fun y ↦ cov.curvatureTensor y (extend E w y) (extend E v y) (extend F z y)) =
      (-1 : ℝ) • fun y ↦ cov.curvatureTensor y (extend E v y) (extend E w y) (extend F z y) := by
    funext y
    rw [cov.curvatureTensor_swap y (extend E w y) (extend E v y)]
    simp
  have e1 := homBundle_curvatureTensor_apply covT cov hY hZ hσ u
  have e2 := homBundle_curvatureTensor_apply covT cov hZ hY hσ u
  rw [hsw, cov.isCovariantDerivativeOnUniv.smul_const (-1) hT] at e2
  simp only [extend_apply_self] at e1 e2
  rw [neg_apply, e1, e2, cov.curvatureTensor_swap x (covT (extend E w) x u) v,
    cov.curvatureTensor_swap x w (covT (extend E v) x u), cov.curvatureTensor_swap x w v]
  simp only [neg_apply, neg_smul, one_smul]
  abel

/-- **The second Bianchi identity for the commutator**, on `C²` direction germs and a `C³`
section germ. Here `∇_X (R(Y, Z) σ)` differentiates the commutator section. -/
lemma curvature_secondBianchi (ht : covT.torsion = 0) {X Y Z : Π x : M, TangentSpace I x}
    {σ : Π x : M, V x} {x : M} (hX : CMDiffAt 2 (T% X) x) (hY : CMDiffAt 2 (T% Y) x)
    (hZ : CMDiffAt 2 (T% Z) x) (hσ : CMDiffAt 3 (T% σ) x) :
    (cov (cov.curvature Y Z σ) x (X x) - cov.curvatureTensor x (covT Y x (X x)) (Z x) (σ x) -
        cov.curvatureTensor x (Y x) (covT Z x (X x)) (σ x) -
        cov.curvatureTensor x (Y x) (Z x) (cov σ x (X x))) +
      (cov (cov.curvature Z X σ) x (Y x) - cov.curvatureTensor x (covT Z x (Y x)) (X x) (σ x) -
        cov.curvatureTensor x (Z x) (covT X x (Y x)) (σ x) -
        cov.curvatureTensor x (Z x) (X x) (cov σ x (Y x))) +
      (cov (cov.curvature X Y σ) x (Z x) - cov.curvatureTensor x (covT X x (Z x)) (Y x) (σ x) -
        cov.curvatureTensor x (X x) (covT Y x (Z x)) (σ x) -
        cov.curvatureTensor x (X x) (Y x) (cov σ x (Z x))) = 0 := by
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : IsManifold I (minSmoothness ℝ 2) M := by simpa using (inferInstance : IsManifold I 2 M)
  have : IsManifold I (minSmoothness ℝ 3) M := by simpa using (inferInstance : IsManifold I 3 M)
  have : ContMDiffVectorBundle (2 + 1) F V I := by norm_num; infer_instance
  have hD := cov.isCovariantDerivativeOnUniv
  have htf : ∀ {A B : Π y : M, TangentSpace I y} {y : M},
      MDiffAt (T% A) y → MDiffAt (T% B) y →
      covT B y (A y) - covT A y (B y) = mlieBracket I A B y :=
    covT.torsion_eq_zero_iff.mp ht
  -- Regularity of the derivatives of `σ` and of the brackets.
  have hDσ : CMDiffAt 2 (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun y ↦ TangentSpace I y →L[ℝ] V y) y (cov σ y)) x :=
    cov.contMDiffAt (n := 2) hσ (by decide)
  have hDA {A : Π y : M, TangentSpace I y} (hA : CMDiffAt 2 (T% A) x) :
      CMDiffAt 2 (T% (fun y ↦ cov σ y (A y))) x :=
    hDσ.clm_bundle_apply hA
  have hbr {A B : Π y : M, TangentSpace I y} (hA : CMDiffAt 2 (T% A) x)
      (hB : CMDiffAt 2 (T% B) x) : MDiffAt (T% (mlieBracket I A B)) x :=
    (hA.mlieBracket_vectorField (m := 1) (n := 2) hB (by norm_num)).mdifferentiableAt
      one_ne_zero
  have hσ2 : CMDiffAt 2 (T% σ) x := hσ.of_le (by norm_num)
  have hsub {τ τ' : Π y : M, V y} (hτ : MDiffAt (T% τ) x) (hτ' : MDiffAt (T% τ') x) :
      cov (τ - τ') x = cov τ x - cov τ' x := by
    have hn : MDiffAt (T% ((-1 : ℝ) • τ')) x := mdifferentiableAt_const.smul_section hτ'
    rw [sub_eq_add_neg, ← neg_one_smul ℝ τ', hD.add hτ hn, hD.smul_const (-1) hτ']
    simp [sub_eq_add_neg]
  -- Differentiating the commutator section along a third field.
  have e1 {A B C : Π y : M, TangentSpace I y} (hA : CMDiffAt 2 (T% A) x)
      (hB : CMDiffAt 2 (T% B) x) (hC : CMDiffAt 2 (T% C) x) :
      cov (cov.curvature B C σ) x (A x) =
        cov (fun y ↦ cov (fun z ↦ cov σ z (C z)) y (B y)) x (A x) -
        cov (fun y ↦ cov (fun z ↦ cov σ z (B z)) y (C y)) x (A x) -
        cov (fun y ↦ cov σ y (mlieBracket I B C y)) x (A x) := by
    have h1 := cov.mdifferentiableAt_apply (hDA hC) (hB.mdifferentiableAt two_ne_zero)
    have h2 := cov.mdifferentiableAt_apply (hDA hB) (hC.mdifferentiableAt two_ne_zero)
    have h3 : MDiffAt (T% (fun y ↦ cov σ y (mlieBracket I B C y))) x :=
      (hDσ.mdifferentiableAt two_ne_zero).clm_bundle_apply (hbr hB hC)
    have hfun : cov.curvature B C σ =
        ((fun y ↦ cov (fun z ↦ cov σ z (C z)) y (B y)) -
          fun y ↦ cov (fun z ↦ cov σ z (B z)) y (C y)) -
        fun y ↦ cov σ y (mlieBracket I B C y) := by
      funext y
      rfl
    rw [hfun, hsub (mdifferentiableAt_sub_section h1 h2) h3, hsub h1 h2]
    rfl
  -- The curvature of the derivative section, as a commutator.
  have e4 {A B C : Π y : M, TangentSpace I y} (hA : CMDiffAt 2 (T% A) x)
      (hB : CMDiffAt 2 (T% B) x) (hC : CMDiffAt 2 (T% C) x) :
      cov.curvatureTensor x (B x) (C x) (cov σ x (A x)) =
        cov (fun y ↦ cov (fun z ↦ cov σ z (A z)) y (C y)) x (B x) -
        cov (fun y ↦ cov (fun z ↦ cov σ z (A z)) y (B y)) x (C x) -
        cov (fun y ↦ cov σ y (A y)) x (mlieBracket I B C x) :=
    cov.curvatureTensor_apply (σ := fun y ↦ cov σ y (A y)) (hB.mdifferentiableAt two_ne_zero)
      (hC.mdifferentiableAt two_ne_zero) (hDA hA)
  -- Curvature along a bracket, as a commutator.
  have e5 {A B C : Π y : M, TangentSpace I y} (hA : CMDiffAt 2 (T% A) x)
      (hB : CMDiffAt 2 (T% B) x) (hC : CMDiffAt 2 (T% C) x) :
      cov.curvatureTensor x (A x) (mlieBracket I B C x) (σ x) =
        cov (fun y ↦ cov σ y (mlieBracket I B C y)) x (A x) -
        cov (fun y ↦ cov σ y (A y)) x (mlieBracket I B C x) -
        cov σ x (mlieBracket I A (mlieBracket I B C) x) :=
    cov.curvatureTensor_apply (hA.mdifferentiableAt two_ne_zero) (hbr hB hC) hσ2
  -- Torsion turns the derivatives of the direction fields into brackets.
  have t {A B C : Π y : M, TangentSpace I y} (hA : CMDiffAt 2 (T% A) x)
      (hB : CMDiffAt 2 (T% B) x) :
      cov.curvatureTensor x (covT B x (A x)) (C x) (σ x) -
          cov.curvatureTensor x (covT A x (B x)) (C x) (σ x) =
        cov.curvatureTensor x (mlieBracket I A B x) (C x) (σ x) := by
    rw [← htf (hA.mdifferentiableAt two_ne_zero) (hB.mdifferentiableAt two_ne_zero), map_sub]
    rfl
  have sw (a b : TangentSpace I x) :
      cov.curvatureTensor x a b (σ x) = -cov.curvatureTensor x b a (σ x) := by
    rw [cov.curvatureTensor_swap x a b]
    rfl
  -- The Jacobi identity for brackets.
  have hj : mlieBracket I X (mlieBracket I Y Z) x + mlieBracket I Y (mlieBracket I Z X) x +
      mlieBracket I Z (mlieBracket I X Y) x = 0 := by
    have hn : mlieBracket I Y (mlieBracket I X Z) x =
        -mlieBracket I Y (mlieBracket I Z X) x := by
      rw [mlieBracket_swap (V := X) (W := Z), ← neg_one_smul ℝ (mlieBracket I Z X),
        mlieBracket_const_smul_right (hbr hZ hX), neg_one_smul]
    have h := leibniz_identity_mlieBracket_apply (I := I)
      (by simpa using hX) (by simpa using hY) (by simpa using hZ)
    rw [mlieBracket_swap_apply (V := mlieBracket I X Y) (W := Z), hn] at h
    rw [h]
    abel
  have hjσ : cov σ x (mlieBracket I X (mlieBracket I Y Z) x) +
      cov σ x (mlieBracket I Y (mlieBracket I Z X) x) +
      cov σ x (mlieBracket I Z (mlieBracket I X Y) x) = 0 := by
    rw [← map_add, ← map_add, hj, map_zero]
  rw [e1 hX hY hZ, e1 hY hZ hX, e1 hZ hX hY, e4 hX hY hZ, e4 hY hZ hX, e4 hZ hX hY]
  have p1 := t (C := Z) hX hY
  have p2 := t (C := X) hY hZ
  have p3 := t (C := Y) hZ hX
  have q1 := e5 hX hY hZ
  have q2 := e5 hY hZ hX
  have q3 := e5 hZ hX hY
  rw [sw (Y x) (covT Z x (X x)), sw (Z x) (covT X x (Y x)), sw (X x) (covT Y x (Z x))]
  rw [sw (X x) (mlieBracket I Y Z x)] at q1
  rw [sw (Y x) (mlieBracket I Z X x)] at q2
  rw [sw (Z x) (mlieBracket I X Y x)] at q3
  linear_combination (norm := module) -p1 - p2 - p3 + q1 + q2 + q3 - hjσ

/-- Differentiating the tensor section `R(Y, Z)σ` agrees with differentiating the commutator,
since the two sections agree near the point. -/
lemma cov_curvatureTensor_eq_cov_curvature {Y Z : Π x : M, TangentSpace I x}
    {σ : Π x : M, V x} {x : M} (hY : CMDiffAt 2 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x)
    (hσ : CMDiffAt 3 (T% σ) x) :
    cov (fun y ↦ cov.curvatureTensor y (Y y) (Z y) (σ y)) x = cov (cov.curvature Y Z σ) x := by
  have hT := cov.mdifferentiableAt_curvatureTensor_apply (hY.mdifferentiableAt two_ne_zero)
    (hZ.mdifferentiableAt two_ne_zero) (hσ.mdifferentiableAt (by simp))
  have hev : ∀ᶠ y in 𝓝 x,
      cov.curvatureTensor y (Y y) (Z y) (σ y) = cov.curvature Y Z σ y := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hY,
      (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hZ,
      (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hσ] with y hYy hZy hσy
    exact cov.curvatureTensor_apply (hYy.mdifferentiableAt two_ne_zero)
      (hZy.mdifferentiableAt two_ne_zero) (hσy.of_le (by norm_num))
  refine cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hT
    (hT.congr_of_eventuallyEq ?_) univ_mem hev
  filter_upwards [hev] with y hy
  rw [hy]

/-- **The second Bianchi identity.** For a torsion-free connection on the tangent bundle, the
induced derivative of the curvature of any `C²` connection has zero cyclic sum in its three
direction slots. No metric and no positivity are involved. -/
lemma curvatureTensor_secondBianchi (ht : covT.torsion = 0) (x : M)
    (u v w : TangentSpace I x) :
    covT.homBundle (covT.homBundle (cov.homBundle cov)) cov.curvatureTensor x u v w +
      covT.homBundle (covT.homBundle (cov.homBundle cov)) cov.curvatureTensor x v w u +
      covT.homBundle (covT.homBundle (cov.homBundle cov)) cov.curvatureTensor x w u v = 0 := by
  ext z
  have hX : CMDiffAt 3 (T% (extend E u)) x := contMDiffAt_extend I E u
  have hY : CMDiffAt 3 (T% (extend E v)) x := contMDiffAt_extend I E v
  have hZ : CMDiffAt 3 (T% (extend E w)) x := contMDiffAt_extend I E w
  have hσ : CMDiffAt 3 (T% (extend F z)) x := contMDiffAt_extend I F z
  have h2 {A : Π y : M, TangentSpace I y} (hA : CMDiffAt 3 (T% A) x) : CMDiffAt 2 (T% A) x :=
    hA.of_le (by norm_num)
  have h1 {A : Π y : M, TangentSpace I y} (hA : CMDiffAt 3 (T% A) x) : MDiffAt (T% A) x :=
    hA.mdifferentiableAt (by simp)
  have key := curvature_secondBianchi covT cov ht (h2 hX) (h2 hY) (h2 hZ) hσ
  rw [← cov.cov_curvatureTensor_eq_cov_curvature (h2 hY) (h2 hZ) hσ,
    ← cov.cov_curvatureTensor_eq_cov_curvature (h2 hZ) (h2 hX) hσ,
    ← cov.cov_curvatureTensor_eq_cov_curvature (h2 hX) (h2 hY) hσ,
    ← homBundle_curvatureTensor_apply covT cov (h1 hY) (h1 hZ) (hσ.mdifferentiableAt (by simp)),
    ← homBundle_curvatureTensor_apply covT cov (h1 hZ) (h1 hX) (hσ.mdifferentiableAt (by simp)),
    ← homBundle_curvatureTensor_apply covT cov (h1 hX) (h1 hY)
      (hσ.mdifferentiableAt (by simp))] at key
  simpa only [extend_apply_self, add_apply, zero_apply] using key

end CovariantDerivative
