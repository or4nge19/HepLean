/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Local
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Hom

/-!
# Regularity of induced Hom connections

If the connections on `V` and `W` are `C^n`, so is the induced connection on `Hom(V, W)`.

## i. Overview

Over
a complete field this is proved on every open set contained in the base sets of a trivialization
of `TM` and one of `V`, by testing the Leibniz rule on their frames. Over `ℝ`, on a Hausdorff
finite-dimensional manifold and for `n + 1 ≤ ∞`, locality of connections removes the restriction
to frame domains.

## ii. Key results

* `CovariantDerivative.contMDiffOn_homBundle_of_subset`: regularity on a common frame domain.
* `CovariantDerivative.contMDiffCovariantDerivativeOn_homBundle`: regularity on an open set.
* `CovariantDerivative.contMDiffCovariantDerivative_homBundle`: global regularity.

## iii. Table of contents

- A. Regularity of induced Hom connections

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hom`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Local`
* `PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Hom`
-/

/-!
## A. Regularity of induced Hom connections
-/

public section

open Bundle Function Set NormedSpace ContinuousLinearMap FiberBundle
open scoped Manifold ContDiff Topology

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x : M, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [FiberBundle G W] [VectorBundle 𝕜 G W]
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
  [ContMDiffVectorBundle 1 F V I]
  {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (n + 1) M]

/-- Local notation for a section of `Hom(V, W)` seen as a map into the total space. -/
local notation "TH% " A => fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun x ↦ V x →L[𝕜] W x) y (A y)

/-- Local notation for a section of `Hom(TM, Hom(V, W))` seen as a map into the total space. -/
local notation "TTH% " B => fun y ↦ TotalSpace.mk' (E →L[𝕜] F →L[𝕜] G)
  (E := fun x ↦ TangentSpace I x →L[𝕜] V x →L[𝕜] W x) y (B y)

namespace CovariantDerivative

/-- On an open set `t` inside the base sets of trivializations of `TM` and `V`, the induced
connection on `Hom(V, W)` sends `C^{n+1}` sections to `C^n` sections when the connections on `V`
and `W` are `C^n` on `t`. -/
lemma contMDiffOn_homBundle_of_subset
    [ContMDiffVectorBundle (n + 1) F V I]
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (f : Trivialization F (π F V)) [MemTrivializationAtlas f]
    {t : Set M} (htopen : IsOpen t) (hte : t ⊆ e.baseSet) (htf : t ⊆ f.baseSet)
    [ContMDiffCovariantDerivativeOn F n covV t]
    [ContMDiffCovariantDerivativeOn G n covW t]
    {A : Π x : M, V x →L[𝕜] W x}
    (hA : ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + 1) (TH% A) t) :
    ContMDiffOn I (I.prod 𝓘(𝕜, E →L[𝕜] F →L[𝕜] G)) n
      (TTH% fun x ↦ (covV.homBundle covW) A x) t := by
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle n F V I :=
    ContMDiffVectorBundle.of_le (n := n + 1) le_self_add
  have hAn : ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] G)) n (TH% A) t := hA.of_le le_self_add
  -- Outer readout: against a frame of the tangent bundle.
  refine e.contMDiffOn_hom_section_of_symmL_of_subset htopen hte _ fun w ↦ ?_
  -- Inner readout: against a frame of `V`.
  refine f.contMDiffOn_hom_section_of_symmL_of_subset htopen htf _ fun w' ↦ ?_
  -- The `e`-parallel vector field and the `f`-parallel section of `V`.
  have hX : ContMDiffOn I (I.prod 𝓘(𝕜, E)) n (T% fun y ↦ e.symmL 𝕜 y w) t :=
    (e.contMDiffOn_symmL_const w).mono hte
  have hσ : ContMDiffOn I (I.prod 𝓘(𝕜, F)) (n + 1) (T% fun y ↦ f.symmL 𝕜 y w') t :=
    (f.contMDiffOn_symmL_const w').mono htf
  have hAσ : ContMDiffOn I (I.prod 𝓘(𝕜, G)) (n + 1)
      (T% fun y ↦ A y (f.symmL 𝕜 y w')) t := hA.clm_bundle_apply hσ
  -- The two summands of the readout.
  have h1 : ContMDiffOn I (I.prod 𝓘(𝕜, G)) n
      (T% fun x ↦ covW (fun y ↦ A y (f.symmL 𝕜 y w')) x (e.symmL 𝕜 x w)) t :=
    (ContMDiffCovariantDerivativeOn.contMDiff (F := G) (k := n) (u := t) (cov := covW)
      hAσ).clm_bundle_apply hX
  have h2 : ContMDiffOn I (I.prod 𝓘(𝕜, G)) n
      (T% fun x ↦ A x (covV (fun y ↦ f.symmL 𝕜 y w') x (e.symmL 𝕜 x w))) t :=
    hAn.clm_bundle_apply
      ((ContMDiffCovariantDerivativeOn.contMDiff (F := F) (k := n) (u := t) (cov := covV)
        hσ).clm_bundle_apply hX)
  refine (h1.sub_section h2).congr fun x hx ↦ ?_
  have hAx : MDiffAt (TH% A) x :=
    (hA.contMDiffAt (htopen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hσx : MDiffAt (T% fun y ↦ f.symmL 𝕜 y w') x :=
    (hσ.contMDiffAt (htopen.mem_nhds hx)).mdifferentiableAt (by simp)
  have := covV.homBundle_apply covW hAx hσx (e.symmL 𝕜 x w)
  simp only [Pi.sub_apply, TotalSpace.mk'] at *
  rw [this]


end CovariantDerivative

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle 1 F V I]
  {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (n + 1) M]
  [ContMDiffVectorBundle (n + 1) F V I]

namespace CovariantDerivative

/-- If the connections on `V` and `W` are `C^n` on an open set, `n + 1 ≤ ∞`, so is the induced
connection on `Hom(V, W)`. -/
lemma contMDiffCovariantDerivativeOn_homBundle
    (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
    {s : Set M} (hs : IsOpen s) (hn : n + 1 ≤ ∞)
    (hV : ContMDiffCovariantDerivativeOn F n covV s)
    (hW : ContMDiffCovariantDerivativeOn G n covW s) :
    ContMDiffCovariantDerivativeOn (F →L[ℝ] G) n (covV.homBundle covW) s where
  contMDiff {A} hA := by
    intro x hx
    let e := trivializationAt E (TangentSpace I : M → Type _) x
    let f := trivializationAt F V x
    let t := s ∩ (e.baseSet ∩ f.baseSet)
    have ht : IsOpen t := hs.inter (e.open_baseSet.inter f.open_baseSet)
    have hts : t ⊆ s := inter_subset_left
    have hte : t ⊆ e.baseSet := inter_subset_right.trans inter_subset_left
    have htf : t ⊆ f.baseSet := inter_subset_right.trans inter_subset_right
    have hxt : x ∈ t := ⟨hx, mem_baseSet_trivializationAt E (TangentSpace I) x,
      mem_baseSet_trivializationAt F V x⟩
    have : ContMDiffCovariantDerivativeOn F n covV t :=
      covV.isCovariantDerivativeOn.contMDiff_mono hV hts ht hn
    have : ContMDiffCovariantDerivativeOn G n covW t :=
      covW.isCovariantDerivativeOn.contMDiff_mono hW hts ht hn
    have h := covV.contMDiffOn_homBundle_of_subset covW e f ht hte htf (hA.mono hts)
    exact ((h x hxt).contMDiffAt (ht.mem_nhds hxt)).contMDiffWithinAt

/-- If the connections on `V` and `W` are `C^n`, `n + 1 ≤ ∞`, so is the induced connection on
`Hom(V, W)`. -/
lemma contMDiffCovariantDerivative_homBundle
    (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
    [hV : ContMDiffCovariantDerivative covV n] [hW : ContMDiffCovariantDerivative covW n]
    (hn : n + 1 ≤ ∞) : ContMDiffCovariantDerivative (covV.homBundle covW) n :=
  ⟨covV.contMDiffCovariantDerivativeOn_homBundle covW isOpen_univ hn hV.contMDiff hW.contMDiff⟩

end CovariantDerivative

end Real
