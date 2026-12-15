/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Curvature.Ricci
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LocalConnectionFormSmooth

/-!
# Regularity of the curvature tensor

A `C²` connection on a finite-rank `C³` bundle over a `C³` manifold has a `C¹` curvature tensor
(the connection is then also `C¹`, by
`CovariantDerivative.ContMDiffCovariantDerivative.instOfTwo`).

## i. Overview

Local frames read the tensor as
the commutator of frame fields, whose regularity follows from that of the connection on open
sets. A `C¹` curvature section is what the induced Hom connections need to differentiate
curvature. The same frame argument one derivative lower makes the curvature tensor of a `C¹`
connection, on a `C²` bundle over a `C²` manifold, a continuous section, which is what the
curvature term of an index form needs along a curve; the coordinate formula
`CovariantDerivative.continuousLinearMapAt_curvatureTensor` asks a boundaryless model, the frame
argument does not.

## ii. Key results

* `CovariantDerivative.contMDiffOn_curvature`: the commutator of `C²` fields on a `C³` section is
  `C¹` on any open set.
* `CovariantDerivative.contMDiffOn_curvatureTensor_apply`: inserting a `C²` field into the
  curvature tensor gives a `C¹` section of `Hom(TM, End V)`.
* `CovariantDerivative.continuousOn_curvature`,
  `CovariantDerivative.continuousOn_curvatureTensor_apply`: one derivative lower, a `C¹`
  connection on a `C²` bundle over a `C²` manifold has a continuous curvature tensor, corners
  included.
* `CovariantDerivative.continuousWithinAt_curvatureTensor_apply_apply_apply`,
  `CovariantDerivative.continuousOn_curvatureTensor_apply_apply_apply`: curvature evaluated on
  continuous sections along any map, a curve for instance, is continuous.
* `CovariantDerivative.continuousWithinAt_pseudoInner_curvatureTensor`,
  `CovariantDerivative.continuousWithinAt_ricci_apply_apply`: continuity of the metric pairing of
  curvature and of the Ricci contraction along a map.

## iii. Table of contents

- A. Regularity of the curvature tensor

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3 (curvature tensor).
-/

/-!
## A. Regularity of the curvature tensor
-/

public section

open Bundle Set Filter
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
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 2]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle 3 F V I] in
/-- The curvature commutator is `C¹` for `C²` direction fields and a `C³` section, on any
open set. The two inner derivatives use the `C²` connection and the outer one its `C¹` class;
the bracket of `C²` fields on a `C³` manifold is `C¹`. Fibres of any rank are allowed, so the
`C¹` class is a hypothesis here (on a finite-rank `C³` bundle it follows from the `C²` one,
`CovariantDerivative.ContMDiffCovariantDerivative.instOfTwo`). -/
lemma contMDiffOn_curvature [ContMDiffCovariantDerivative cov 1] {t : Set M} (ht : IsOpen t)
    {X Y : Π x : M, TangentSpace I x}
    {σ : Π x : M, V x} (hX : CMDiff[t] 2 (T% X)) (hY : CMDiff[t] 2 (T% Y))
    (hσ : CMDiff[t] 3 (T% σ)) : CMDiff[t] 1 (T% (cov.curvature X Y σ)) := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : IsManifold I (2 + 1) M := by norm_num; infer_instance
  have : IsManifold I (minSmoothness ℝ 2) M := by simpa using (inferInstance : IsManifold I 2 M)
  have h1 : ContMDiffCovariantDerivativeOn F 1 cov t :=
    cov.isCovariantDerivativeOnUniv.contMDiff_mono ContMDiffCovariantDerivative.contMDiff
      (subset_univ t) ht (by norm_num)
  have h2 : ContMDiffCovariantDerivativeOn F 2 cov t :=
    cov.isCovariantDerivativeOnUniv.contMDiff_mono ContMDiffCovariantDerivative.contMDiff
      (subset_univ t) ht (by norm_num)
  have hDσ := h2.contMDiff (σ := σ) hσ
  have hDY : CMDiff[t] 2 (T% (fun y ↦ cov σ y (Y y))) := hDσ.clm_bundle_apply hY
  have hDX : CMDiff[t] 2 (T% (fun y ↦ cov σ y (X y))) := hDσ.clm_bundle_apply hX
  have hbr : CMDiff[t] 1 (T% (VectorField.mlieBracket I X Y)) := by
    intro y hy
    have hXy := (hX.contMDiffAt (ht.mem_nhds hy))
    have hYy := (hY.contMDiffAt (ht.mem_nhds hy))
    exact (hXy.mlieBracket_vectorField (m := 1) (n := 2) hYy (by norm_num)).contMDiffWithinAt
  have hA : CMDiff[t] 1 (T% (fun y ↦ cov (fun z ↦ cov σ z (Y z)) y (X y))) :=
    (h1.contMDiff (σ := fun z ↦ cov σ z (Y z))
      (by rw [one_add_one_eq_two]; exact hDY)).clm_bundle_apply
      (hX.of_le (by norm_num))
  have hB : CMDiff[t] 1 (T% (fun y ↦ cov (fun z ↦ cov σ z (X z)) y (Y y))) :=
    (h1.contMDiff (σ := fun z ↦ cov σ z (X z))
      (by rw [one_add_one_eq_two]; exact hDX)).clm_bundle_apply
      (hY.of_le (by norm_num))
  have hC : CMDiff[t] 1 (T% (fun y ↦ cov σ y (VectorField.mlieBracket I X Y y))) :=
    (hDσ.of_le (by norm_num)).clm_bundle_apply hbr
  exact (hA.sub_section hB).sub_section hC

/-- Inserting a `C²` field into curvature gives a `C¹` section of `Hom(TM, End V)`, on any open
set. Frames read the section as the commutator of the field with frame fields. -/
lemma contMDiffOn_curvatureTensor_apply {t : Set M} (ht : IsOpen t)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff[t] 2 (T% Y)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)) 1
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
        (E := fun x ↦ TangentSpace I x →L[ℝ] V x →L[ℝ] V x) x
        (cov.curvatureTensor x (Y x))) t := by
  intro x hx
  let eT := trivializationAt E (TangentSpace I : M → Type _) x
  let eV := trivializationAt F V x
  let s := t ∩ (eT.baseSet ∩ eV.baseSet)
  have hs : IsOpen s := ht.inter (eT.open_baseSet.inter eV.open_baseSet)
  have hxs : x ∈ s := ⟨hx, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x,
    FiberBundle.mem_baseSet_trivializationAt F V x⟩
  have hsT : s ⊆ eT.baseSet := inter_subset_right.trans inter_subset_left
  have hsV : s ⊆ eV.baseSet := inter_subset_right.trans inter_subset_right
  have h : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)) 1
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
        (E := fun x ↦ TangentSpace I x →L[ℝ] V x →L[ℝ] V x) x
        (cov.curvatureTensor x (Y x))) s := by
    refine eT.contMDiffOn_hom_section_of_symmL_of_subset hs hsT _ fun a ↦ ?_
    refine eV.contMDiffOn_hom_section_of_symmL_of_subset hs hsV _ fun c ↦ ?_
    have ha : CMDiff[s] 2 (T% (fun y ↦ eT.symmL ℝ y a)) :=
      (eT.contMDiffOn_symmL_const a).mono hsT
    have hc : CMDiff[s] 3 (T% (fun y ↦ eV.symmL ℝ y c)) :=
      (eV.contMDiffOn_symmL_const c).mono hsV
    refine (cov.contMDiffOn_curvature hs (hY.mono inter_subset_left) ha hc).congr fun y hy ↦ ?_
    have hy' := hs.mem_nhds hy
    rw [cov.curvatureTensor_apply
      (((hY.mono inter_subset_left).contMDiffAt hy').mdifferentiableAt (by simp))
      ((ha.contMDiffAt hy').mdifferentiableAt (by simp))
      ((hc.contMDiffAt hy').of_le (by norm_num))]
  exact (h.contMDiffAt (hs.mem_nhds hxs)).contMDiffWithinAt

end CovariantDerivative

namespace CovariantDerivative

section Continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]

/-- The curvature commutator is continuous for `C¹` direction fields and a `C²` section, for a
`C¹` connection, on any open set: the two inner derivatives use the `C¹` connection, the outer
one its `C⁰` class, and the bracket of `C¹` fields on a `C²` manifold is continuous. -/
lemma continuousOn_curvature {t : Set M} (ht : IsOpen t) {X Y : Π x : M, TangentSpace I x}
    {σ : Π x : M, V x} (hX : CMDiff[t] 1 (T% X)) (hY : CMDiff[t] 1 (T% Y))
    (hσ : CMDiff[t] 2 (T% σ)) : CMDiff[t] 0 (T% (cov.curvature X Y σ)) := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : IsManifold I (0 + 1) M := by norm_num; infer_instance
  have : IsManifold I (minSmoothness ℝ 2) M := by simpa using (inferInstance : IsManifold I 2 M)
  have : ContMDiffVectorBundle (1 + 1) F V I := by norm_num; infer_instance
  have : ContMDiffCovariantDerivative cov 0 :=
    ContMDiffCovariantDerivative.of_le cov (n := 1) (by norm_num) (by norm_num)
  have h0 : ContMDiffCovariantDerivativeOn F 0 cov t :=
    cov.isCovariantDerivativeOnUniv.contMDiff_mono ContMDiffCovariantDerivative.contMDiff
      (subset_univ t) ht (by norm_num)
  have h1 : ContMDiffCovariantDerivativeOn F 1 cov t :=
    cov.isCovariantDerivativeOnUniv.contMDiff_mono ContMDiffCovariantDerivative.contMDiff
      (subset_univ t) ht (by norm_num)
  have hDσ := h1.contMDiff (σ := σ) (by rw [one_add_one_eq_two]; exact hσ)
  have hDY : CMDiff[t] 1 (T% (fun y ↦ cov σ y (Y y))) := hDσ.clm_bundle_apply hY
  have hDX : CMDiff[t] 1 (T% (fun y ↦ cov σ y (X y))) := hDσ.clm_bundle_apply hX
  have hbr : CMDiff[t] 0 (T% (VectorField.mlieBracket I X Y)) := by
    intro y hy
    have hXy := (hX.contMDiffAt (ht.mem_nhds hy))
    have hYy := (hY.contMDiffAt (ht.mem_nhds hy))
    exact (hXy.mlieBracket_vectorField (m := 0) (n := 1) hYy (by norm_num)).contMDiffWithinAt
  have hA : CMDiff[t] 0 (T% (fun y ↦ cov (fun z ↦ cov σ z (Y z)) y (X y))) :=
    (h0.contMDiff (σ := fun z ↦ cov σ z (Y z)) (by rw [zero_add]; exact hDY)).clm_bundle_apply
      (hX.of_le (by norm_num))
  have hB : CMDiff[t] 0 (T% (fun y ↦ cov (fun z ↦ cov σ z (X z)) y (Y y))) :=
    (h0.contMDiff (σ := fun z ↦ cov σ z (X z)) (by rw [zero_add]; exact hDX)).clm_bundle_apply
      (hY.of_le (by norm_num))
  have hC : CMDiff[t] 0 (T% (fun y ↦ cov σ y (VectorField.mlieBracket I X Y y))) :=
    (hDσ.of_le (by norm_num)).clm_bundle_apply hbr
  exact (hA.sub_section hB).sub_section hC

/-- Inserting a `C¹` field into the curvature of a `C¹` connection gives a continuous section of
`Hom(TM, End V)`, on any open set. -/
lemma continuousOn_curvatureTensor_apply {t : Set M} (ht : IsOpen t)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff[t] 1 (T% Y)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)) 0
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
        (E := fun x ↦ TangentSpace I x →L[ℝ] V x →L[ℝ] V x) x
        (cov.curvatureTensor x (Y x))) t := by
  intro x hx
  let eT := trivializationAt E (TangentSpace I : M → Type _) x
  let eV := trivializationAt F V x
  let s := t ∩ (eT.baseSet ∩ eV.baseSet)
  have hs : IsOpen s := ht.inter (eT.open_baseSet.inter eV.open_baseSet)
  have hxs : x ∈ s := ⟨hx, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x,
    FiberBundle.mem_baseSet_trivializationAt F V x⟩
  have hsT : s ⊆ eT.baseSet := inter_subset_right.trans inter_subset_left
  have hsV : s ⊆ eV.baseSet := inter_subset_right.trans inter_subset_right
  have h : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)) 0
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
        (E := fun x ↦ TangentSpace I x →L[ℝ] V x →L[ℝ] V x) x
        (cov.curvatureTensor x (Y x))) s := by
    refine eT.contMDiffOn_hom_section_of_symmL_of_subset hs hsT _ fun a ↦ ?_
    refine eV.contMDiffOn_hom_section_of_symmL_of_subset hs hsV _ fun c ↦ ?_
    have ha : CMDiff[s] 1 (T% (fun y ↦ eT.symmL ℝ y a)) :=
      (eT.contMDiffOn_symmL_const a).mono hsT
    have hc : CMDiff[s] 2 (T% (fun y ↦ eV.symmL ℝ y c)) :=
      (eV.contMDiffOn_symmL_const c).mono hsV
    refine (cov.continuousOn_curvature hs (hY.mono inter_subset_left) ha hc).congr fun y hy ↦ ?_
    have hy' := hs.mem_nhds hy
    rw [cov.curvatureTensor_apply
      (((hY.mono inter_subset_left).contMDiffAt hy').mdifferentiableAt (by simp))
      ((ha.contMDiffAt hy').mdifferentiableAt (by simp))
      ((hc.contMDiffAt hy').of_le (by norm_num))]
  exact (h.contMDiffAt (hs.mem_nhds hxs)).contMDiffWithinAt

/-- **Curvature in a frame of `TM`**: on the domain of the frame `eᵢ` at `p`,
`R(u, w) z = -Σᵢ wⁱ R(eᵢ, u) z`, with `wⁱ` the coordinates of `w`. -/
lemma curvatureTensor_apply_eq_sum_frame {p x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I : M → Type _) p).baseSet)
    (u w : TangentSpace I x) (z : V x) :
    cov.curvatureTensor x u w z = ∑ i, (Module.finBasis ℝ E).repr
      ((trivializationAt E (TangentSpace I : M → Type _) p) ⟨x, w⟩).2 i •
        -cov.curvatureTensor x ((trivializationAt E (TangentSpace I : M → Type _) p).symmL ℝ x
          (Module.finBasis ℝ E i)) u z := by
  set eT := trivializationAt E (TangentSpace I : M → Type _) p
  set b := Module.finBasis ℝ E
  have hw : w = ∑ i, b.repr (eT ⟨x, w⟩).2 i • eT.symmL ℝ x (b i) := by
    simp_rw [← map_smul, ← map_sum, b.sum_repr, eT.symmL_apply hx, eT.symm_apply_apply_mk hx]
  conv_lhs => rw [hw, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, cov.curvatureTensor_swap x u, neg_apply]

/-- **Curvature along a map is continuous**: for a map `f : N → M` and sections `X`, `Y` of `TM`
and `σ` of `V` along `f`, continuous within `u` at `y₀`, the section `y ↦ R(X y, Y y) σ y` along
`f` is continuous within `u` at `y₀`, for a `C¹` connection on a `C²` bundle over a `C²` manifold
with corners. In the frame `eᵢ` of `TM` at `f y₀`, `R(X, Y)σ = -Σᵢ Yⁱ R(eᵢ, X)σ` with continuous
coefficients, and `R(eᵢ)` is continuous (`CovariantDerivative.continuousOn_curvatureTensor_apply`).
Along a curve, `f = γ`, this is the continuity of the curvature term of an index form. -/
lemma continuousWithinAt_curvatureTensor_apply_apply_apply {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : N → M} {u : Set N} {y₀ : N} {X Y : Π y, TangentSpace I (f y)} {σ : Π y, V (f y)}
    (hX : ContMDiffWithinAt J I.tangent 0 (fun y ↦ (⟨f y, X y⟩ : TangentBundle I M)) u y₀)
    (hY : ContMDiffWithinAt J I.tangent 0 (fun y ↦ (⟨f y, Y y⟩ : TangentBundle I M)) u y₀)
    (hσ : ContMDiffWithinAt J (I.prod 𝓘(ℝ, F)) 0 (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) u y₀) :
    ContMDiffWithinAt J (I.prod 𝓘(ℝ, F)) 0
      (fun y ↦ (⟨f y, cov.curvatureTensor (f y) (X y) (Y y) (σ y)⟩ : TotalSpace F V)) u y₀ := by
  let eT := trivializationAt E (TangentSpace I : M → Type _) (f y₀)
  let eV := trivializationAt F V (f y₀)
  let b := Module.finBasis ℝ E
  have hT₀ : f y₀ ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
  have hV₀ : f y₀ ∈ eV.baseSet := FiberBundle.mem_baseSet_trivializationAt F V _
  have hf : ContMDiffWithinAt J I 0 f u y₀ := (contMDiffWithinAt_totalSpace_iff.mp hσ).1
  -- the coordinates of `Y` in the frame at `f y₀`
  have hc (i : Fin (Module.finrank ℝ E)) :
      ContMDiffWithinAt J 𝓘(ℝ) 0 (fun y ↦ b.repr (eT ⟨f y, Y y⟩).2 i) u y₀ :=
    ContMDiffAt.comp_contMDiffWithinAt y₀
      ((LinearMap.toContinuousLinearMap (b.coord i)).contMDiff _)
      ((eT.contMDiffWithinAt_iff (eT.mem_source.mpr hT₀)).mp hY).2
  -- the coordinates of `R(eᵢ, X)σ` in the frame of `V` at `f y₀`
  have hR (i : Fin (Module.finrank ℝ E)) : ContMDiffWithinAt J 𝓘(ℝ, F) 0
      (fun y ↦ (eV ⟨f y, cov.curvatureTensor (f y) (eT.symmL ℝ (f y) (b i)) (X y) (σ y)⟩).2)
        u y₀ := by
    have h := ((ContMDiffAt.comp_contMDiffWithinAt (g := fun x ↦ TotalSpace.mk'
      (E →L[ℝ] F →L[ℝ] F) (E := fun x ↦ TangentSpace I x →L[ℝ] V x →L[ℝ] V x) x
        (cov.curvatureTensor x (eT.symmL ℝ x (b i)))) y₀
      (((cov.continuousOn_curvatureTensor_apply eT.open_baseSet
        (eT.contMDiffOn_symmL_const (b i))).contMDiffAt
          (eT.open_baseSet.mem_nhds hT₀))) hf).clm_bundle_apply hX).clm_bundle_apply hσ
    exact ((eV.contMDiffWithinAt_iff (eV.mem_source.mpr hV₀)).mp h).2
  have hsum := ContMDiffWithinAt.sum (t := Finset.univ) fun i _ ↦ (hc i).smul (hR i).neg
  refine (eV.contMDiffWithinAt_iff (eV.mem_source.mpr hV₀)).mpr ⟨hf, ?_⟩
  have key (y : N) (hy : f y ∈ eT.baseSet ∩ eV.baseSet) :
      (eV ⟨f y, cov.curvatureTensor (f y) (X y) (Y y) (σ y)⟩).2 = ∑ i, b.repr (eT ⟨f y, Y y⟩).2 i •
        -(eV ⟨f y, cov.curvatureTensor (f y) (eT.symmL ℝ (f y) (b i)) (X y) (σ y)⟩).2 := by
    rw [← eV.continuousLinearMapAt_apply_of_mem ℝ hy.2,
      cov.curvatureTensor_apply_eq_sum_frame hy.1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_neg, eV.continuousLinearMapAt_apply_of_mem ℝ hy.2]
  refine hsum.congr_of_eventuallyEq ?_ (key y₀ ⟨hT₀, hV₀⟩)
  filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin
    ((eT.open_baseSet.inter eV.open_baseSet).mem_nhds ⟨hT₀, hV₀⟩)] with y hy
  exact key y hy

/-- **Curvature evaluated on continuous sections is continuous**: for continuous fields `X`, `Y`
and a continuous section `σ` on `t`, the section `x ↦ R(X x, Y x) σ x` is continuous on `t`, for a
`C¹` connection on a `C²` bundle over a `C²` manifold with corners. -/
lemma continuousOn_curvatureTensor_apply_apply_apply {t : Set M}
    {X Y : Π x : M, TangentSpace I x} {σ : Π x : M, V x} (hX : CMDiff[t] 0 (T% X))
    (hY : CMDiff[t] 0 (T% Y)) (hσ : CMDiff[t] 0 (T% σ)) :
    CMDiff[t] 0 (T% (fun x ↦ cov.curvatureTensor x (X x) (Y x) (σ x))) := fun x hx ↦
  cov.continuousWithinAt_curvatureTensor_apply_apply_apply (f := id) (hX x hx) (hY x hx)
    (hσ x hx)

end Continuous

section AlongMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : N → M} {u : Set N} {y₀ : N} {X Y Z W : Π y, TangentSpace I (f y)}

/-- Pairing curvature against a fourth continuous field along a map is continuous for a
continuous metric. Taking `Y = Z` and `W = X` gives the curvature integrand of the index form. -/
lemma continuousWithinAt_pseudoInner_curvatureTensor
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    (hX : ContMDiffWithinAt J I.tangent 0 (fun y ↦ (⟨f y, X y⟩ : TangentBundle I M)) u y₀)
    (hY : ContMDiffWithinAt J I.tangent 0 (fun y ↦ (⟨f y, Y y⟩ : TangentBundle I M)) u y₀)
    (hZ : ContMDiffWithinAt J I.tangent 0 (fun y ↦ (⟨f y, Z y⟩ : TangentBundle I M)) u y₀)
    (hW : ContMDiffWithinAt J I.tangent 0 (fun y ↦ (⟨f y, W y⟩ : TangentBundle I M)) u y₀) :
    ContinuousWithinAt
      (fun y ↦ pseudoInner ℝ (cov.curvatureTensor (f y) (X y) (Y y) (Z y)) (W y)) u y₀ :=
  ((cov.continuousWithinAt_curvatureTensor_apply_apply_apply hX hY hZ).pseudoInner_bundle
    hW).continuousWithinAt

/-- Ricci curvature evaluated on two continuous fields along a map is continuous. In a local
frame it is the sum of the diagonal coordinates of `v ↦ R(v, X)Y`. -/
lemma continuousWithinAt_ricci_apply_apply
    (hX : ContMDiffWithinAt J I.tangent 0 (fun y ↦ (⟨f y, X y⟩ : TangentBundle I M)) u y₀)
    (hY : ContMDiffWithinAt J I.tangent 0 (fun y ↦ (⟨f y, Y y⟩ : TangentBundle I M)) u y₀) :
    ContinuousWithinAt (fun y ↦ cov.ricci (f y) (X y) (Y y)) u y₀ := by
  let e := trivializationAt E (TangentSpace I : M → Type _) (f y₀)
  let b := Module.finBasis ℝ E
  have h₀ : f y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
  have hf : ContMDiffWithinAt J I 0 f u y₀ := (contMDiffWithinAt_totalSpace_iff.mp hX).1
  let d := fun (i : Fin (Module.finrank ℝ E)) (y : N) ↦ b.repr (e ⟨f y,
    cov.curvatureTensor (f y) (e.symmL ℝ (f y) (b i)) (X y) (Y y)⟩).2 i
  have hd (i : Fin (Module.finrank ℝ E)) : ContMDiffWithinAt J 𝓘(ℝ) 0 (d i) u y₀ := by
    have he := ((e.contMDiffOn_symmL_const (I := I) (n := 0) (b i)).contMDiffAt
      (e.open_baseSet.mem_nhds h₀)).comp_contMDiffWithinAt y₀ hf
    have hR := cov.continuousWithinAt_curvatureTensor_apply_apply_apply
      (X := fun y ↦ e.symmL ℝ (f y) (b i)) he hX hY
    exact ContMDiffAt.comp_contMDiffWithinAt y₀
      ((LinearMap.toContinuousLinearMap (b.coord i)).contMDiff _)
      ((e.contMDiffWithinAt_iff (e.mem_source.mpr h₀)).mp hR).2
  have key (y : N) (hy : f y ∈ e.baseSet) :
      cov.ricci (f y) (X y) (Y y) = ∑ i, d i y := by
    let φ := (e.continuousLinearEquivAt ℝ (f y) hy).toLinearEquiv
    have hφ (v : TangentSpace I (f y)) : φ v = (e ⟨f y, v⟩).2 := by
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy,
        ← e.coe_continuousLinearEquivAt_eq (R := ℝ) hy]
      rfl
    have hφ' (v : E) : φ.symm v = e.symmL ℝ (f y) v := by
      rw [← e.symm_continuousLinearEquivAt_eq (R := ℝ) hy]
      rfl
    rw [ricci_apply, ← LinearMap.trace_conj' _ φ, LinearMap.trace_eq_matrix_trace ℝ b,
      Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearEquiv.conj_apply_apply, hφ, hφ']
    rfl
  refine (ContMDiffWithinAt.sum (t := Finset.univ) fun i _ ↦ hd i).continuousWithinAt
    |>.congr_of_eventuallyEq ?_ (key y₀ h₀)
  filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin
    (e.open_baseSet.mem_nhds h₀)] with y hy
  exact key y hy

end AlongMap

end CovariantDerivative
