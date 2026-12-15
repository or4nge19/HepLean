/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.Hypersurface
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.MetricDivergence
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Local
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Pullback
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian.Sharp

/-!
# Second fundamental forms at a normal vector and expansions

Let `ι : N → M` be an isometric immersion of class `C²` and `∇` a connection on `TM`.

## i. Overview

Contracting
the shape tensor `II` (`PseudoRiemannian.IsIsometricImmersion.shapeTensor`) with one vector `k` of
`T_{ι p} M` gives the **second fundamental form at `k`**, the bilinear form
`B_k(u, v) = ⟪II(u, v), k⟫` on `T_p N` (O'Neill, Definition 4.18 and Lemma 4.19 in codimension
one; the null second fundamental forms of O'Neill, Chapter 14, are the `B_k` at null normals). No
extension of `k` to a normal field is involved; for a metric connection and every normal section
`ξ` differentiable at `p` with `ξ p = k`, it is the form `-⟪D̄_u ξ, dι v⟫` of
`CovariantDerivative.secondFundamentalForm`.

The **expansion** along `k` is `θ_p(k) = -tr_g B_k`, the metric trace of `B_k` over the metric of
`N`, negated: for a spacelike `N` (negative definite metric) it is `Σ ⟪II(eᵢ, eᵢ), k⟫` over an
orthonormal basis. It is linear in `k`, and continuous on the pullback bundle `ι^* TM` for a `C⁰`
connection and a `C⁰` metric (`continuousOn_nullExpansion`,
`continuousOn_nullExpansion_symm`).

* `PseudoRiemannian.IsIsometricImmersion.secondFundamentalFormAt`: `B_k(u, v) = ⟪II(u, v), k⟫`.
* `PseudoRiemannian.IsIsometricImmersion.nullExpansion`: `θ_p(k) = -tr_g B_k`.

**Conventions**

The signature is arbitrary. In the Lorentzian convention `(+, -, …, -)` of this library a
spacelike `N` has a negative definite metric, which is why the trace carries a sign. O'Neill uses
`(-, +, …, +)`; his statements transfer by `g ↦ -g`.

## ii. Key results

* `IsIsometricImmersion.isContMDiffPseudoRiemannianBundle`: the metric of the source of a
  `C^{n+1}` isometric immersion into a `C^n` metric is `C^n`.
* `IsIsometricImmersion.secondFundamentalFormAt_comm`: `B_k` is symmetric for a torsion-free
  connection.
* `IsIsometricImmersion.secondFundamentalForm_eq_secondFundamentalFormAt`: agreement with the
  second fundamental form of every differentiable normal section, for a metric connection.
* `IsIsometricImmersion.nullExpansion_eq_of_inner_shapeTensor` computes the expansion in
  arbitrary signature whenever `B_k` is a scalar multiple of the induced metric.
  `nullExpansion_of_cov_normal_eq_smul` applies this to the derivative of a normal field.
* `IsIsometricImmersion.nullExpansion_eq_sum`: `θ_p(k) = Σ ⟪II(eᵢ, eᵢ), k⟫` in a basis with
  `⟪eᵢ, eⱼ⟫ = -δᵢⱼ`.
* `IsIsometricImmersion.continuousOn_nullExpansion`,
  `IsIsometricImmersion.continuousOn_nullExpansion_symm`: continuity along continuous sections of
  `ι^* TM`, and jointly in a trivialization of `TM`.

Beats PaperLib's null second form, which differentiates an ambient extension of the normal, by
needing no extension, and is defined for every vector of `T_{ι p} M` and every signature of `N`.

## iii. Table of contents

- A. The metric of the source
- B. The second fundamental form at a vector
- C. Continuity of the expansion

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 4.18, Lemma 4.19 and Chapter 14 (Definition 14.58 ff.).
-/

public section

open Bundle Set Filter Module PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ p : N, PseudoInnerProductSpace ℝ (TangentSpace J p)]
  {ι : N → M}

namespace IsIsometricImmersion

/-!
## A. The metric of the source
-/

/-- The metric of the source of a `C^{n+1}` isometric immersion into a `C^n` metric is `C^n`: it
is the pullback form. -/
lemma isContMDiffPseudoRiemannianBundle {n : ℕ∞ω} [FiniteDimensional ℝ F] [IsManifold J 1 N]
    [IsManifold J (n + 1) N]
    [IsManifold I 1 M] [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)]
    (h : IsIsometricImmersion J I (n + 1) ι) :
    IsContMDiffPseudoRiemannianBundle J n F (TangentSpace J : N → Type _) :=
  ⟨fun p ↦ pullbackForm J I ι p, contMDiff_pullbackForm (I := J) (J := I) h.contMDiff,
    fun p u v ↦ (h.inner_mfderiv p u v).symm.trans (pullbackForm_apply J I ι p u v).symm⟩

/-!
## B. The second fundamental form at a vector
-/

section SecondFundamentalFormAt

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J 2 N] [IsManifold I 2 M]
  (h : IsIsometricImmersion J I 2 ι) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  {p : N}

@[expose] public section

/-- The **second fundamental form at `k`** of an isometric immersion, for `k ∈ T_{ι p} M`:
`B_k(u, v) = ⟪II(u, v), k⟫`, the shape tensor contracted with `k`. No extension of `k` is
involved. -/
noncomputable def secondFundamentalFormAt (p : N) (k : (ι *ᵖ (TangentSpace I : M → Type _)) p) :
    TangentSpace J p →L[ℝ] TangentSpace J p →L[ℝ] ℝ :=
  ContinuousLinearMap.postcomp (E := TangentSpace J p) (pseudoInnerSL (𝕜 := ℝ) k) ∘L
    h.shapeTensor cov p

/-- The **expansion** of an isometric immersion along `k ∈ T_{ι p} M`: `θ_p(k) = -tr_g B_k`, the
metric trace of the second fundamental form at `k` over the metric of `N`, negated. For a
spacelike `N` it is `Σ ⟪II(eᵢ, eᵢ), k⟫` over an orthonormal basis (`nullExpansion_eq_sum`). -/
noncomputable def nullExpansion (p : N) (k : (ι *ᵖ (TangentSpace I : M → Type _)) p) : ℝ :=
  -metricTrace (h.secondFundamentalFormAt cov p k)

end

@[simp]
lemma secondFundamentalFormAt_apply (k : (ι *ᵖ (TangentSpace I : M → Type _)) p)
    (u v : TangentSpace J p) :
    h.secondFundamentalFormAt cov p k u v = pseudoInner ℝ (h.shapeTensor cov p u v) k := by
  rw [secondFundamentalFormAt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply,
    ContinuousLinearMap.comp_apply, real_pseudoInnerSL_apply, real_pseudoInner_comm]

/-- The second fundamental form at `k` is symmetric for a torsion-free connection. -/
lemma secondFundamentalFormAt_comm (hcov : cov.torsion = 0)
    (k : (ι *ᵖ (TangentSpace I : M → Type _)) p)
    (u v : TangentSpace J p) :
    h.secondFundamentalFormAt cov p k u v = h.secondFundamentalFormAt cov p k v u := by
  rw [secondFundamentalFormAt_apply, secondFundamentalFormAt_apply, h.shapeTensor_comm hcov]

lemma secondFundamentalFormAt_add (k k' : (ι *ᵖ (TangentSpace I : M → Type _)) p) :
    h.secondFundamentalFormAt cov p (k + k') =
      h.secondFundamentalFormAt cov p k + h.secondFundamentalFormAt cov p k' := by
  ext u v
  simp [pseudoInner_add_right]

lemma secondFundamentalFormAt_smul (c : ℝ) (k : (ι *ᵖ (TangentSpace I : M → Type _)) p) :
    h.secondFundamentalFormAt cov p (c • k) = c • h.secondFundamentalFormAt cov p k := by
  ext u v
  simp [pseudoInner_smul_right]

@[simp]
lemma secondFundamentalFormAt_zero :
    h.secondFundamentalFormAt cov p (0 : (ι *ᵖ (TangentSpace I : M → Type _)) p) = 0 := by
  ext u v
  simp

lemma secondFundamentalFormAt_neg (k : (ι *ᵖ (TangentSpace I : M → Type _)) p) :
    h.secondFundamentalFormAt cov p (-k) = -h.secondFundamentalFormAt cov p k := by
  ext u v
  simp [pseudoInner_neg_right]

lemma secondFundamentalFormAt_sub (k k' : (ι *ᵖ (TangentSpace I : M → Type _)) p) :
    h.secondFundamentalFormAt cov p (k - k') =
      h.secondFundamentalFormAt cov p k - h.secondFundamentalFormAt cov p k' := by
  ext u v
  simp [pseudoInner_sub_right]

/-- For a metric connection, the second fundamental form `-⟪D̄_u ξ, dι v⟫` of a normal section
`ξ` differentiable at `p` is the second fundamental form at `ξ p` (Weingarten). -/
lemma secondFundamentalForm_eq_secondFundamentalFormAt
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hcov : cov.IsPseudoMetricCompatible) {ξ : Π y, ((ι : N → M) *ᵖ (TangentSpace I)) y}
    (hξ : ∀ y (w : TangentSpace J y), pseudoInner ℝ (ξ y) (mfderivAlong J I ι y w) = 0)
    (hξp : MDifferentiableAt J (J.prod 𝓘(ℝ, E))
      (fun y ↦ (⟨y, ξ y⟩ : TotalSpace E (h.toContMDiffMap *ᵖ (TangentSpace I)))) p) :
    cov.secondFundamentalForm h.toContMDiffMap ξ p = h.secondFundamentalFormAt cov p (ξ p) := by
  ext u v
  have hw : pseudoInner ℝ (cov.pullback h.toContMDiffMap ξ p u)
      (mfderivAlong J I h.toContMDiffMap p v) = -pseudoInner ℝ (ξ p) (h.shapeTensor cov p u v) :=
    h.inner_pullback_normal hcov hξ hξp u v
  rw [CovariantDerivative.secondFundamentalForm_apply, hw, neg_neg, secondFundamentalFormAt_apply]
  exact real_pseudoInner_comm _ _

@[simp]
lemma nullExpansion_zero :
    h.nullExpansion cov p (0 : (ι *ᵖ (TangentSpace I : M → Type _)) p) = 0 := by
  simp [nullExpansion, metricTrace_zero]

lemma nullExpansion_add (k k' : (ι *ᵖ (TangentSpace I : M → Type _)) p) :
    h.nullExpansion cov p (k + k') = h.nullExpansion cov p k + h.nullExpansion cov p k' := by
  simp only [nullExpansion, secondFundamentalFormAt_add, metricTrace_add, neg_add]

lemma nullExpansion_smul (c : ℝ) (k : (ι *ᵖ (TangentSpace I : M → Type _)) p) :
    h.nullExpansion cov p (c • k) = c * h.nullExpansion cov p k := by
  simp only [nullExpansion, secondFundamentalFormAt_smul, metricTrace_smul, mul_neg]

/-- If the second fundamental form in the direction `k` is a scalar multiple of the
induced metric, its negative trace is minus that scalar times the dimension.
No sign condition on either metric or causal condition on `k` is needed. -/
lemma nullExpansion_eq_of_inner_shapeTensor (k : (ι *ᵖ (TangentSpace I : M → Type _)) p)
    {a : ℝ} (ha : ∀ u v : TangentSpace J p,
      pseudoInner ℝ (h.shapeTensor cov p u v) k = a * pseudoInner ℝ u v) :
    h.nullExpansion cov p k = -(a * (finrank ℝ F : ℝ)) := by
  have he : h.secondFundamentalFormAt cov p k =
      a • (pseudoInnerSL : TangentSpace J p →L[ℝ] TangentSpace J p →L[ℝ] ℝ) := by
    ext u v
    rw [secondFundamentalFormAt_apply, ha]
    rfl
  rw [nullExpansion, he, metricTrace_smul_pseudoInnerSL]
  rfl

variable {cov} in
/-- If the covariant derivative of a normal field acts by a scalar on tangents, the
expansion is that scalar times the dimension, in any signature. -/
lemma nullExpansion_of_cov_normal_eq_smul
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hD : cov.IsPseudoMetricCompatible) {Z : Π x : M, TangentSpace I x}
    (hn : ∀ y u, pseudoInner ℝ (Z (ι y)) (mfderiv J I ι y u) = 0)
    (hd : MDiffAt (T% Z) (ι p)) {c : ℝ}
    (hc : ∀ u, cov Z (ι p) (mfderiv J I ι p u) = c • mfderiv J I ι p u) :
    h.nullExpansion cov p (Z (ι p)) = c * finrank ℝ F := by
  refine (h.nullExpansion_eq_of_inner_shapeTensor cov (Z (ι p)) (a := -c) ?_).trans
    (by rw [neg_mul, neg_neg])
  intro u v
  have hw := h.inner_pullback_normal hD (ξ := fun y ↦ Z (ι y)) hn
    (hd.pullback_section (f := h.toContMDiffMap) (σ := Z) (x := p)
      ((h.contMDiff p).mdifferentiableAt two_ne_zero)) u v
  have hp := cov.pullback_apply_section h.toContMDiffMap (x := p) (σ := Z) hd
  have he := (DFunLike.congr_fun hp u).trans (hc u)
  have he' := (congrArg (fun z : TangentSpace I (ι p) ↦
    pseudoInner ℝ z (mfderiv J I ι p v)) he.symm).trans hw
  rw [real_pseudoInner_smul_left, h.inner_mfderiv] at he'
  rw [neg_mul]
  exact (real_pseudoInner_comm _ _).trans (neg_eq_iff_eq_neg.mpr he').symm

lemma nullExpansion_neg (k : (ι *ᵖ (TangentSpace I : M → Type _)) p) :
    h.nullExpansion cov p (-k) = -h.nullExpansion cov p k := by
  simp only [nullExpansion, secondFundamentalFormAt_neg, metricTrace_neg]

/-- The expansion is linear in the vector: `θ_p(Σ cᵢ kᵢ) = Σ cᵢ θ_p(kᵢ)`. -/
lemma nullExpansion_sum {κ : Type*} (s : Finset κ) (c : κ → ℝ)
    (k : κ → (ι *ᵖ (TangentSpace I : M → Type _)) p) :
    h.nullExpansion cov p (∑ i ∈ s, c i • k i) = ∑ i ∈ s, c i * h.nullExpansion cov p (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, nullExpansion_add, nullExpansion_smul, ih]

/-- The expansion in a basis of `T_p N` with `⟪eᵢ, eⱼ⟫ = -δᵢⱼ`, orthonormal for the positive
definite metric `-g` of a spacelike `N`: `θ_p(k) = Σ ⟪II(eᵢ, eᵢ), k⟫`. -/
lemma nullExpansion_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Basis κ ℝ (TangentSpace J p))
    (he : ∀ i j, pseudoInner ℝ (e i) (e j) = if i = j then -1 else 0)
    (k : (ι *ᵖ (TangentSpace I : M → Type _)) p) :
    h.nullExpansion cov p k = ∑ i, pseudoInner ℝ (h.shapeTensor cov p (e i) (e i)) k := by
  have hc (i : κ) : LinearMap.toContinuousLinearMap (e.coord i) =
      (pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace J p)) (-e i) := by
    refine ContinuousLinearMap.coe_injective (e.ext fun j ↦ ?_)
    rw [ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply,
      Basis.repr_self, ContinuousLinearMap.coe_coe, real_pseudoInnerSL_apply, pseudoInner_neg_left,
      he, Finsupp.single_apply]
    split_ifs with h₁ h₂ h₂
    · simp
    · exact absurd h₁.symm h₂
    · exact absurd h₂.symm h₁
    · simp
  rw [nullExpansion, metricTrace_eq_sum e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hc, sharpL_pseudoInnerSL, map_neg, neg_neg, secondFundamentalFormAt_apply]

/-- A nonzero expansion forces a positive dimension. -/
lemma finrank_pos_of_nullExpansion_ne_zero {k : (ι *ᵖ (TangentSpace I : M → Type _)) p}
    (hθ : h.nullExpansion cov p k ≠ 0) : 0 < finrank ℝ F := by
  refine Nat.pos_of_ne_zero fun hd ↦ hθ ?_
  have hF : Subsingleton F := Module.finrank_zero_iff.mp hd
  have : Subsingleton (TangentSpace J p) := hF
  have hB : h.secondFundamentalFormAt cov p k = 0 := by
    ext u v
    rw [Subsingleton.elim u 0, map_zero, zero_apply,
      zero_apply, zero_apply]
  have hθ' : h.nullExpansion cov p k = -metricTrace (h.secondFundamentalFormAt cov p k) := rfl
  rw [hθ', hB, metricTrace_zero, neg_zero]

end SecondFundamentalFormAt

/-!
## C. Continuity of the expansion
-/

section Continuity

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J 2 N] [IsManifold I 2 M]
  [T2Space M]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  (h : IsIsometricImmersion J I 2 ι) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov 0]

/-- **The expansion is continuous along continuous sections.** For a `C⁰` connection, a `C⁰`
metric and a section `k` of `ι^* TM` continuous on an open set `V`, `p ↦ θ_p(k p)` is continuous
on `V`. -/
lemma continuousOn_nullExpansion {k : Π p : N, (ι *ᵖ (TangentSpace I : M → Type _)) p} {V : Set N}
    (hV : IsOpen V)
    (hk : ContinuousOn (fun p ↦ (⟨ι p, k p⟩ : TangentBundle I M)) V) :
    ContinuousOn (fun p ↦ h.nullExpansion cov p (k p)) V := by
  have : IsManifold J (0 + 1) N := by norm_num; infer_instance
  have : IsManifold I (0 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num; infer_instance
  have h1 : IsIsometricImmersion J I (0 + 1) ι := h.of_le (by norm_num)
  have : IsContMDiffPseudoRiemannianBundle J 0 F (TangentSpace J : N → Type _) :=
    h1.isContMDiffPseudoRiemannianBundle
  have hι1 : ContMDiff J I 1 h.toContMDiffMap := h.contMDiff.of_le one_le_two
  have : ContMDiffVectorBundle (0 + 1) E (h.toContMDiffMap *ᵖ (TangentSpace I)) J := by
    norm_num; exact ContMDiffVectorBundle.pullback_of_contMDiff hι1
  have : IsContMDiffPseudoRiemannianBundle J 0 E (h.toContMDiffMap *ᵖ (TangentSpace I)) :=
    IsContMDiffPseudoRiemannianBundle.pullback_of_contMDiff h.toContMDiffMap
      (hι1.of_le zero_le_one)
  -- `k` as a continuous section of `ι^* TM`
  have hk' (y : N) (hy : y ∈ V) : ContMDiffAt J (J.prod 𝓘(ℝ, E)) 0
      (fun z ↦ TotalSpace.mk' E (E := h.toContMDiffMap *ᵖ (TangentSpace I)) z (k z)) y :=
    (contMDiffAt_section_pullback_iff (f := h.toContMDiffMap) ((h.contMDiff y).of_le zero_le_two)).2
      ((contMDiffOn_zero_iff.2 hk).contMDiffAt (hV.mem_nhds hy))
  -- its tangential component `a = (dι)^† k`, a continuous vector field on `V`
  set a : Π y : N, TangentSpace J y := fun y ↦ adjoint (mfderivAlong J I ι y) (k y)
  have hη : ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 0
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ TangentSpace J y →L[ℝ] ℝ) y
        ((pseudoInnerSL (𝕜 := ℝ) (k y)).comp (mfderivAlong J I ι y))) V := by
    refine contMDiffOn_hom_section_of_apply (m := 0) hV fun s' hs' ho W hW ↦ ?_
    intro y hy
    have hWy := (hW y hy).contMDiffAt (ho.mem_nhds hy)
    have h2 := ContMDiffAt.contMDiffAt_mfderiv_section (f := h.toContMDiffMap) (m := 0)
      (h.contMDiff y) hWy (by norm_num)
    have h3 := (hk' y (hs' hy)).pseudoInner_bundle h2
    rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_id, ?_⟩
    refine h3.contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hy
    filter_upwards [] with z
    simp only [ContinuousLinearMap.comp_apply, real_pseudoInnerSL_apply]
    rfl
  have ha (y : N) (hy : y ∈ V) : ContMDiffAt J (J.prod 𝓘(ℝ, F)) 0
      (fun z ↦ TotalSpace.mk' F (E := TangentSpace J) z (a z)) y :=
    ((hη y hy).contMDiffAt (hV.mem_nhds hy)).sharpL_bundle
  have hLa (y : N) (hy : y ∈ V) := ContMDiffAt.contMDiffAt_mfderiv_section
    (f := h.toContMDiffMap) (m := 0) (h.contMDiff y) (ha y hy) (by norm_num)
  -- the second fundamental form at `k` is a continuous field of bilinear forms on `V`
  have hB : ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) 0
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) y
        (h.secondFundamentalFormAt cov y (k y))) V := by
    refine contMDiffOn_hom_section_of_apply (m := 1) hV fun s hsV hs σ hσ ↦ ?_
    refine contMDiffOn_hom_section_of_apply (m := 1) hs fun s' hs's hs' τ hτ ↦ ?_
    intro y hy
    have hσy := ((hσ.mono hs's) y hy).contMDiffAt (hs'.mem_nhds hy)
    have hreg := cov.contMDiffCovariantDerivativeOn_pullback_of_isOpen (n := 0)
      h.toContMDiffMap (by norm_num; exact hι1) (by norm_num) hs'
    have hD := (hreg.contMDiff (σ := fun z ↦ mfderivAlong J I ι z (τ z)) (fun z hz ↦
      ((ContMDiffAt.contMDiffAt_mfderiv_section (f := h.toContMDiffMap) (m := 1)
        (h.contMDiff z) ((hτ z hz).contMDiffAt (hs'.mem_nhds hz))
        (by norm_num)).of_le (by norm_num)).contMDiffWithinAt)).contMDiffAt (hs'.mem_nhds hy)
    have hZ := hD.clm_bundle_apply (hσy.of_le zero_le_one)
    have h3 := (hZ.pseudoInner_bundle (hk' y (hsV (hs's hy)))).sub
      (hZ.pseudoInner_bundle (hLa y (hsV (hs's hy))))
    rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_id, ?_⟩
    refine h3.contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hy
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hτz : MDiffAt (T% τ) z :=
      ((hτ z hz).contMDiffAt (hs'.mem_nhds hz)).mdifferentiableAt one_ne_zero
    simp only [secondFundamentalFormAt_apply]
    rw [h.shapeTensor_apply cov hτz, pseudoInner_normalPart_left]
    rfl
  exact (CovariantDerivative.contMDiffOn_metricTrace hV hB).continuousOn.neg

/-- **The expansion is continuous in a trivialization.** For a trivialization `e` of `TM`,
`(p, w) ↦ θ_p(e⁻¹(ι p, w))` is continuous on `ι⁻¹ e.baseSet × E`. -/
lemma continuousOn_nullExpansion_symm (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] :
    ContinuousOn (fun q : N × E ↦ h.nullExpansion cov q.1 (e.symm (ι q.1) q.2))
      ((ι ⁻¹' e.baseSet) ×ˢ univ) := by
  have hV : IsOpen (ι ⁻¹' e.baseSet) := e.open_baseSet.preimage h.contMDiff.continuous
  set b := Module.finBasis ℝ E
  have hθ (i : Fin (finrank ℝ E)) : ContinuousOn
      (fun p ↦ h.nullExpansion cov p (e.symm (ι p) (b i))) (ι ⁻¹' e.baseSet) :=
    h.continuousOn_nullExpansion cov hV (e.continuousOn_symm.comp
      (h.contMDiff.continuous.prodMk continuous_const).continuousOn fun p hp ↦ ⟨hp, mem_univ _⟩)
  have hc (i : Fin (finrank ℝ E)) : Continuous fun q : N × E ↦ b.repr q.2 i :=
    (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp continuous_snd
  have hsum : ContinuousOn (fun q : N × E ↦
      ∑ i, b.repr q.2 i * h.nullExpansion cov q.1 (e.symm (ι q.1) (b i)))
      ((ι ⁻¹' e.baseSet) ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ ↦
      (hc i).continuousOn.mul ((hθ i).comp continuous_fst.continuousOn fun q hq ↦ hq.1)
  refine hsum.congr fun q hq ↦ ?_
  have hb : ι q.1 ∈ e.baseSet := hq.1
  have hk : ∑ i, b.repr q.2 i • e.symm (ι q.1) (b i) = e.symm (ι q.1) q.2 :=
    calc ∑ i, b.repr q.2 i • e.symm (ι q.1) (b i)
        = ∑ i, b.repr q.2 i • e.symmL ℝ (ι q.1) (b i) := by
          simp only [e.symmL_apply (R := ℝ) hb]
      _ = e.symmL ℝ (ι q.1) (∑ i, b.repr q.2 i • b i) := by simp only [map_sum, map_smul]
      _ = e.symm (ι q.1) q.2 := by rw [b.sum_repr, e.symmL_apply (R := ℝ) hb]
  exact (congrArg (h.nullExpansion cov q.1) hk).symm.trans
    (h.nullExpansion_sum cov Finset.univ (fun i ↦ b.repr q.2 i) fun i ↦ e.symm (ι q.1) (b i))

end Continuity

end IsIsometricImmersion

end PseudoRiemannian
