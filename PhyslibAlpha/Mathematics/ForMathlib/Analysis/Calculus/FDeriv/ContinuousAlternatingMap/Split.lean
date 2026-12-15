/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Precomp
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating.Split

/-!
# The splitting projectors of alternating forms are bounded and smooth in the splitting

`ContinuousAlternatingMap.splitProj h v s` is the `s`-th homogeneous component of the splitting of
alternating forms induced by a splitting `h + v` of vectors.

## i. Overview

On normed spaces it is bounded, and
the family `(h, v) ↦ splitProj h v s` is `C^n` for every `n ≤ ∞`, with no characteristic, rank or
completeness hypothesis.

* `ContinuousAlternatingMap.ambientMixedComp`, `ContinuousAlternatingMap.ambientSplitProj`: the
  mixed composite and the `s`-th component, bundled as continuous linear maps into multilinear
  maps.
* `ContinuousAlternatingMap.splitProjL`: the `s`-th component as a continuous linear map.

**Implementation notes**

Both facts are read off the ambient multilinear picture, where `ambientSplitProj h v s` is a
continuous linear map depending continuous-multilinearly on the slot data. The inclusion of
alternating into multilinear maps is an isometry with closed range, so the bound transfers and
`LinearIsometry.postcomp_comp_contDiff_iff` reflects the smoothness back, as in
`ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM`; nothing divides.

## ii. Key results

* `ContinuousAlternatingMap.contDiff_splitProjL_of_le_infty`: the family of components is `C^n`
  in the pair `(h, v)`, for every `n ≤ ∞`.

## iii. Table of contents

- A. The splitting projectors of alternating forms are bounded and smooth in the splitting

## iv. References

* `Mathlib.Analysis.Calculus.ContDiff.Operations`
-/

/-!
## A. The splitting projectors of alternating forms are bounded and smooth in the splitting
-/

@[expose] public section

open scoped ContDiff

namespace ContinuousAlternatingMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The slot data of a mixed composite — `v` in the slots of `S` and `h` off `S` — as a continuous
linear map of the pair `(h, v)`. -/
def mixedSlots (S : Finset ι) :
    ((E →L[𝕜] F) × (E →L[𝕜] F)) →L[𝕜] (ι → (E →L[𝕜] F)) :=
  ContinuousLinearMap.pi fun j : ι ↦
    if j ∈ S then ContinuousLinearMap.snd 𝕜 (E →L[𝕜] F) (E →L[𝕜] F)
    else ContinuousLinearMap.fst 𝕜 (E →L[𝕜] F) (E →L[𝕜] F)

omit [Fintype ι] in
@[simp] lemma mixedSlots_apply (S : Finset ι) (p : (E →L[𝕜] F) × (E →L[𝕜] F)) (j : ι) :
    mixedSlots S p j = if j ∈ S then p.2 else p.1 := by
  rw [mixedSlots, ContinuousLinearMap.pi_apply]
  split <;> rfl

/-- `ContinuousMultilinearMap.mixedComp`, postcomposed with the inclusion of alternating into
multilinear maps and bundled as a continuous linear map in the form. -/
noncomputable def ambientMixedComp (h v : E →L[𝕜] F) (S : Finset ι) :
    (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G :=
  (ContinuousMultilinearMap.compContinuousLinearMapL (mixedSlots S (h, v))).comp
    (toContinuousMultilinearMapCLM (R := 𝕜) (E := F) (F := G))

omit [Fintype ι] in
lemma ambientMixedComp_apply (h v : E →L[𝕜] F) (S : Finset ι) (θ : F [⋀^ι]→L[𝕜] G) :
    ambientMixedComp h v S θ
      = ContinuousMultilinearMap.mixedComp h v S θ.toContinuousMultilinearMap := by
  ext X
  rw [ContinuousMultilinearMap.mixedComp_apply]
  exact congrArg θ (funext fun j ↦ by simp only [mixedSlots_apply]; split <;> rfl)

/-- The `s`-th component of the splitting, in the ambient multilinear picture. -/
noncomputable def ambientSplitProj (h v : E →L[𝕜] F) (s : ℕ) :
    (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G :=
  ∑ S ∈ Finset.univ.powersetCard s, ambientMixedComp h v S

/-- The ambient component is the alternating component, included into multilinear maps. -/
lemma ambientSplitProj_apply (h v : E →L[𝕜] F) (s : ℕ) (θ : F [⋀^ι]→L[𝕜] G) :
    ambientSplitProj (G := G) h v s θ = (splitProj h v s θ).toContinuousMultilinearMap := by
  rw [toContinuousMultilinearMap_splitProj, ambientSplitProj, _root_.sum_apply]
  exact Finset.sum_congr rfl fun S _ ↦ ambientMixedComp_apply h v S θ

/-- The `s`-th component of the splitting as a continuous linear map. Its bound is the operator
norm of the ambient component, because the inclusion of alternating into multilinear maps is an
isometry. -/
noncomputable def splitProjL (h v : E →L[𝕜] F) (s : ℕ) :
    (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G) :=
  LinearMap.mkContinuous (splitProj h v s) ‖ambientSplitProj (ι := ι) (G := G) h v s‖ fun θ ↦ by
    have hnorm : ‖splitProj h v s θ‖ = ‖ambientSplitProj (ι := ι) (G := G) h v s θ‖ := by
      rw [ambientSplitProj_apply]
      exact ((toContinuousMultilinearMapLI (𝕜 := 𝕜) (ι := ι) (E := E) (F := G)).norm_map _).symm
    rw [hnorm]
    exact (ambientSplitProj (ι := ι) (G := G) h v s).le_opNorm θ

@[simp] lemma splitProjL_apply (h v : E →L[𝕜] F) (s : ℕ) (θ : F [⋀^ι]→L[𝕜] G) :
    splitProjL h v s θ = splitProj h v s θ :=
  rfl

lemma postcompToContinuousMultilinearMap_splitProjL (h v : E →L[𝕜] F) (s : ℕ) :
    (toContinuousMultilinearMapLI (𝕜 := 𝕜) (ι := ι) (E := E) (F := G)).postcomp
      (splitProjL h v s) = ambientSplitProj h v s :=
  ContinuousLinearMap.ext fun θ ↦ (ambientSplitProj_apply h v s θ).symm

/-- The ambient components are `C^n` in the pair `(h, v)`: each mixed composite is the
continuous-multilinear slot operation evaluated on slot data depending linearly on the pair. -/
lemma contDiff_ambientSplitProj {n : ℕ∞ω} (s : ℕ) :
    ContDiff 𝕜 n fun p : (E →L[𝕜] F) × (E →L[𝕜] F) ↦
      ambientSplitProj (ι := ι) (G := G) p.1 p.2 s := by
  show ContDiff 𝕜 n fun p : (E →L[𝕜] F) × (E →L[𝕜] F) ↦
    ∑ S ∈ Finset.univ.powersetCard s, ambientMixedComp (ι := ι) (G := G) p.1 p.2 S
  refine ContDiff.sum fun S _ ↦ ?_
  set Φ := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    𝕜 (fun _ : ι ↦ E) (fun _ : ι ↦ F) G with hΦdef
  have hΦ : ContDiff 𝕜 n ⇑Φ := Φ.contDiff
  have hd : ContDiff 𝕜 n ⇑(mixedSlots (𝕜 := 𝕜) (E := E) (F := F) S) :=
    ContinuousLinearMap.contDiff _
  have hslot : ContDiff 𝕜 n fun p : (E →L[𝕜] F) × (E →L[𝕜] F) ↦
      ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := 𝕜)
        (E := fun _ : ι ↦ E) (E₁ := fun _ : ι ↦ F) (F := G) (mixedSlots S p) :=
    hΦ.comp hd
  have hpost : ContDiff 𝕜 n
      ((ContinuousLinearMap.compL 𝕜 (F [⋀^ι]→L[𝕜] G)
          (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G)
          (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G)).flip
        (toContinuousMultilinearMapCLM (R := 𝕜) (E := F) (F := G))) :=
    ContinuousLinearMap.contDiff _
  exact hpost.comp hslot

/-- The splitting projectors are `C^n` in the splitting, for every `n ≤ ∞` and over an
arbitrary nontrivially normed field. -/
lemma contDiff_splitProjL {n : ℕ∞} (s : ℕ) :
    ContDiff 𝕜 (n : ℕ∞ω) fun p : (E →L[𝕜] F) × (E →L[𝕜] F) ↦
      (splitProjL (ι := ι) (G := G) p.1 p.2 s : (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) := by
  have key : ContDiff 𝕜 (n : ℕ∞ω) fun p : (E →L[𝕜] F) × (E →L[𝕜] F) ↦
      (toContinuousMultilinearMapLI (𝕜 := 𝕜) (ι := ι) (E := E) (F := G)).postcomp
        (splitProjL p.1 p.2 s) := by
    simp only [postcompToContinuousMultilinearMap_splitProjL]
    exact contDiff_ambientSplitProj s
  exact (LinearIsometry.postcomp_comp_contDiff_iff toContinuousMultilinearMapLI
    isClosed_range_toContinuousMultilinearMap).1 key

/-- The splitting projectors are `C^n` in the splitting, for every `n ≤ ∞`. -/
lemma contDiff_splitProjL_of_le_infty {n : ℕ∞ω} (hn : n ≤ ∞) (s : ℕ) :
    ContDiff 𝕜 n fun p : (E →L[𝕜] F) × (E →L[𝕜] F) ↦
      (splitProjL (ι := ι) (G := G) p.1 p.2 s : (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) :=
  (contDiff_splitProjL (𝕜 := 𝕜) (ι := ι) (E := E) (F := F) (G := G) (n := ⊤) s).of_le hn

end ContinuousAlternatingMap
