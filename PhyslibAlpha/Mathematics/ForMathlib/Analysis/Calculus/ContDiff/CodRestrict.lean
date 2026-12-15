/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.Module.Complement
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.TangentCone.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Multilinear.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Corestriction of `C^n` maps to a closed submodule, and to a complemented one

A map into a normed space with values in a closed submodule `S` is as smooth into `S` as into the
ambient space, for every `n ≤ ∞` and in every characteristic; the converse holds since
`Submodule.subtypeL` is smooth.

## i. Overview

Without closedness the corestriction holds as soon as every
iterated derivative of order `≤ n` lies in `S`, and a complemented `S` is reached at every order,
`ω` included, through a continuous projection. Accordingly an isometric embedding of the codomain
with closed, or complemented, range reflects smoothness.

**Implementation notes**

Closedness enters only through `HasFDerivAt.apply_mem_of_isClosed`: difference quotients lie in
`S`. The Taylor series corestricts termwise, by recursion on the order at fixed types, so `E` and
`F` keep independent universes. The order `ω` asks for power-series coefficients, which closedness
does not reach.

## ii. Key results

* `HasFDerivAt.apply_mem_of_isClosed`, `HasFDerivWithinAt.apply_mem_of_isClosed`: a derivative of
  an `S`-valued map is `S`-valued.
* `LinearIsometry.comp_hasFDerivAt_iff`, `LinearIsometry.comp_hasFDerivWithinAt_iff`: an isometric
  embedding of the codomain reflects derivatives.
* `HasFTaylorSeriesUpTo.codRestrict`, `HasFTaylorSeriesUpToOn.codRestrict`: termwise corestriction.
* `ContDiff.codRestrict`, `ContDiffOn.codRestrict`, `Submodule.contDiff_subtype_iff`,
  `Submodule.contDiffOn_subtype_iff`: corestriction to a closed submodule, `n ≤ ∞`.
* `ContDiff.codRestrict_of_iteratedFDeriv_mem`,
  `LinearIsometry.contDiff_of_comp_of_iteratedFDeriv_mem`: corestriction to any submodule
  containing the iterated derivatives, and reflection along any isometric embedding, `n ≤ ∞`.
* `ContDiff.codRestrict_of_closedComplemented`, `AnalyticAt.codRestrict` and their `On` forms:
  corestriction to a complemented submodule, every `n`, `ω` included.
* `LinearIsometry.comp_contDiff_iff`, `LinearIsometry.comp_contDiffOn_iff` (closed range,
  `n ≤ ∞`) and the operator-valued form
  `LinearIsometry.postcomp_comp_contDiff_iff`,
  `LinearIsometry.comp_contDiff_iff_of_closedComplemented` (complemented range, every `n`),
  `LinearIsometry.exists_leftInverse_of_closedComplemented`: reflection along an isometric
  embedding of the codomain.

## iii. Table of contents

- A. Derivatives of a map into a closed submodule
- B. An isometric embedding of the codomain reflects derivatives
- C. Taylor series
- D. `C^n` corestriction
- E. Corestriction to a complemented submodule, at every order
- F. Reflection along an isometric embedding

## iv. References

* `Mathlib.Analysis.Calculus.ContDiff.Basic`
* `Mathlib.Analysis.Calculus.ContDiff.Comp`
* `Mathlib.Analysis.Calculus.LineDeriv.Basic`
-/

@[expose] public section

open Asymptotics Filter Topology
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-!
## A. Derivatives of a map into a closed submodule
-/

/-- The derivative of a map into a closed submodule lands in that submodule. -/
lemma HasFDerivAt.apply_mem_of_isClosed {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {f : E → F} {f' : E →L[𝕜] F} {x : E} (hf : HasFDerivAt f f' x)
    (hmem : ∀ᶠ y in 𝓝 x, f y ∈ S) (v : E) : f' v ∈ S := by
  refine hS.mem_of_tendsto (hasLineDerivAt_iff_tendsto_slope_zero.1 (hf.hasLineDerivAt v)) ?_
  have hline : ∀ᶠ t : 𝕜 in 𝓝 0, f (x + t • v) ∈ S :=
    (by fun_prop : ContinuousAt (fun t : 𝕜 ↦ x + t • v) 0).eventually (by simpa using hmem)
  filter_upwards [nhdsWithin_le_nhds hline] with t ht
  exact S.smul_mem _ (S.sub_mem ht hmem.self_of_nhds)

/-- The `fderiv` form of `HasFDerivAt.apply_mem_of_isClosed`. -/
lemma fderiv_apply_mem_of_isClosed {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {f : E → F} {x : E} (hf : DifferentiableAt 𝕜 f x) (hmem : ∀ᶠ y in 𝓝 x, f y ∈ S) (v : E) :
    fderiv 𝕜 f x v ∈ S :=
  hf.hasFDerivAt.apply_mem_of_isClosed hS hmem v

/-- The `Within` form of `HasFDerivAt.apply_mem_of_isClosed`. A difference quotient is only
controlled along `s`, so `f' v` is pinned down only for `v` in the tangent cone, and
`UniqueDiffWithinAt` is what says those directions are dense. -/
lemma HasFDerivWithinAt.apply_mem_of_isClosed {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {s : Set E} {f : E → F} {f' : E →L[𝕜] F} {x : E} (hf : HasFDerivWithinAt f f' s x)
    (hs : UniqueDiffWithinAt 𝕜 s x) (hmem : ∀ y ∈ s, f y ∈ S) (v : E) : f' v ∈ S := by
  have hfx : f x ∈ S := by
    simpa [hS.closure_eq] using hf.continuousWithinAt.mem_closure hs.mem_closure hmem
  -- `f' ⁻¹' S` is a closed submodule containing the tangent cone, whose span is dense.
  exact closure_minimal (t := (S.comap (f' : E →ₗ[𝕜] F) : Set E))
    (Submodule.span_le.2 fun y hy ↦ S.tangentConeAt_subset hS hfx
      (tangentConeAt_mono (Set.image_subset_iff.2 hmem) (hf.mapsTo_tangent_cone hy)))
    (hS.preimage f'.continuous) (hs.dense_tangentConeAt v)

/-!
## B. An isometric embedding of the codomain reflects derivatives
-/

/-- A linear isometry of the codomain does not alter a derivative statement: the little-o
expansion downstairs is the one upstairs. No closedness and no surjectivity are involved. -/
lemma LinearIsometry.comp_hasFDerivAt_iff (e : F →ₗᵢ[𝕜] G) {f : E → F} {f' : E →L[𝕜] F}
    {x : E} :
    HasFDerivAt (fun y ↦ e (f y)) (e.toContinuousLinearMap.comp f') x ↔ HasFDerivAt f f' x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, hasFDerivAt_iff_isLittleO_nhds_zero,
    ← isLittleO_norm_left, ← isLittleO_norm_left (f' := fun h ↦ f (x + h) - f x - f' h)]
  refine isLittleO_congr (.of_forall fun h ↦ ?_) .rfl
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [← map_sub e, ← map_sub e, e.norm_map]

/-- The `Within` form of `LinearIsometry.comp_hasFDerivAt_iff`. -/
lemma LinearIsometry.comp_hasFDerivWithinAt_iff (e : F →ₗᵢ[𝕜] G) {f : E → F} {f' : E →L[𝕜] F}
    {s : Set E} {x : E} :
    HasFDerivWithinAt (fun y ↦ e (f y)) (e.toContinuousLinearMap.comp f') s x ↔
      HasFDerivWithinAt f f' s x := by
  rw [hasFDerivWithinAt_iff_isLittleO, hasFDerivWithinAt_iff_isLittleO,
    ← isLittleO_norm_left, ← isLittleO_norm_left (f' := fun y ↦ f y - f x - f' (y - x))]
  refine isLittleO_congr (.of_forall fun y ↦ ?_) .rfl
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [← map_sub e, ← map_sub e, e.norm_map]

/-- Corestriction of a differentiable map to a submodule, as an equivalence; no closedness is
needed, since the derivative is given as a map into `S`. -/
lemma Submodule.hasFDerivAt_subtype_iff {S : Submodule 𝕜 F} {g : E → S} {g' : E →L[𝕜] S}
    {x : E} : HasFDerivAt (fun y ↦ (g y : F)) (S.subtypeL.comp g') x ↔ HasFDerivAt g g' x := by
  rw [← Submodule.subtypeₗᵢ_toContinuousLinearMap]
  exact S.subtypeₗᵢ.comp_hasFDerivAt_iff

/-- Corestriction of a differentiable map to a submodule. -/
lemma HasFDerivAt.codRestrict {S : Submodule 𝕜 F}
    {f : E → F} {f' : E →L[𝕜] F} {x : E} (hf : HasFDerivAt f f' x) (hmem : ∀ y, f y ∈ S)
    (hf' : ∀ v, f' v ∈ S) :
    HasFDerivAt (fun y ↦ (⟨f y, hmem y⟩ : S)) (f'.codRestrict S hf') x :=
  Submodule.hasFDerivAt_subtype_iff.1 (by simpa using hf)

/-- Corestriction to a closed submodule, with the derivative supplied automatically. -/
lemma HasFDerivAt.codRestrict_of_isClosed {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {f : E → F} {f' : E →L[𝕜] F} {x : E} (hf : HasFDerivAt f f' x) (hmem : ∀ y, f y ∈ S) :
    HasFDerivAt (fun y ↦ (⟨f y, hmem y⟩ : S))
      (f'.codRestrict S fun v ↦ hf.apply_mem_of_isClosed hS (.of_forall hmem) v) x :=
  hf.codRestrict hmem _

/-!
## C. Taylor series
-/

section Taylor

variable {S : Submodule 𝕜 F} {f : E → F} {p : E → FormalMultilinearSeries 𝕜 E F} {n : ℕ∞ω}

/-- Every derivative of an `S`-valued map is `S`-valued, for `S` closed. The recursion is on the
order and never leaves `F`: at order `m + 1` one freezes the last `m` arguments and applies
`HasFDerivAt.apply_mem_of_isClosed` to the resulting `F`-valued map. -/
lemma HasFTaylorSeriesUpTo.apply_mem_of_isClosed (hS : IsClosed (S : Set F))
    (hp : HasFTaylorSeriesUpTo n f p) (hmem : ∀ y, f y ∈ S) :
    ∀ m : ℕ, (m : ℕ∞ω) ≤ n → ∀ (x : E) (v : Fin m → E), p x m v ∈ S := by
  intro m
  induction m with
  | zero => intro _ x v; rw [hp.zero_eq' x]; simpa using hmem x
  | succ m ih =>
    intro hm x v
    have hmn : (m : ℕ∞ω) < n := lt_of_lt_of_le (by exact_mod_cast m.lt_succ_self) hm
    have hd : HasFDerivAt (fun y ↦ p y m (Fin.tail v))
        ((ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin m ↦ E) F (Fin.tail v)).comp
          (p x m.succ).curryLeft) x :=
      (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin m ↦ E) F (Fin.tail v)).hasFDerivAt.comp x
        (hp.fderiv m hmn x)
    simpa [Fin.cons_self_tail] using
      hd.apply_mem_of_isClosed hS (.of_forall fun y ↦ ih hmn.le y (Fin.tail v)) (v 0)

/-- Termwise corestriction of a Taylor series. The series is corestricted, not rebuilt, so `S`
need not be closed; `HasFTaylorSeriesUpTo.apply_mem_of_isClosed` supplies `hpS` when it is. -/
lemma HasFTaylorSeriesUpTo.codRestrict (hp : HasFTaylorSeriesUpTo n f p) (hmem : ∀ x, f x ∈ S)
    (hpS : ∀ x m v, p x m v ∈ S) :
    HasFTaylorSeriesUpTo n (fun x ↦ (⟨f x, hmem x⟩ : S))
      (fun x m ↦ (p x m).codRestrict S (hpS x m)) := by
  refine ⟨fun x ↦ ?_, fun m hm x ↦ ?_, fun m hm ↦ ?_⟩
  · ext; simpa using hp.zero_eq x
  · refine (S.subtypeₗᵢ.compContinuousMultilinearMapₗᵢ.comp_hasFDerivAt_iff).1 ?_
    simp only [LinearIsometry.compContinuousMultilinearMapₗᵢ_apply,
      Submodule.subtypeₗᵢ_toContinuousLinearMap,
      Submodule.subtypeL_compContinuousMultilinearMap_codRestrict]
    exact hp.fderiv m hm x
  · exact (S.subtypeₗᵢ.compContinuousMultilinearMapₗᵢ.isometry.comp_continuous_iff).1
      (by simpa only [Function.comp_def, LinearIsometry.compContinuousMultilinearMapₗᵢ_apply,
        Submodule.subtypeₗᵢ_toContinuousLinearMap,
        Submodule.subtypeL_compContinuousMultilinearMap_codRestrict] using hp.cont m hm)

/-- The `Within` form of `HasFTaylorSeriesUpTo.apply_mem_of_isClosed`, with `UniqueDiffOn`
supplying the directions at each step. -/
lemma HasFTaylorSeriesUpToOn.apply_mem_of_isClosed (hS : IsClosed (S : Set F)) {s : Set E}
    (hp : HasFTaylorSeriesUpToOn n f p s) (hs : UniqueDiffOn 𝕜 s) (hmem : ∀ y ∈ s, f y ∈ S) :
    ∀ m : ℕ, (m : ℕ∞ω) ≤ n → ∀ x ∈ s, ∀ v : Fin m → E, p x m v ∈ S := by
  intro m
  induction m with
  | zero => intro _ x hx v; rw [hp.zero_eq' hx]; simpa using hmem x hx
  | succ m ih =>
    intro hm x hx v
    have hmn : (m : ℕ∞ω) < n := lt_of_lt_of_le (by exact_mod_cast m.lt_succ_self) hm
    have hd : HasFDerivWithinAt (fun y ↦ p y m (Fin.tail v))
        ((ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin m ↦ E) F (Fin.tail v)).comp
          (p x m.succ).curryLeft) s x :=
      (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin m ↦ E) F
        (Fin.tail v)).hasFDerivAt.comp_hasFDerivWithinAt x (hp.fderivWithin m hmn x hx)
    simpa [Fin.cons_self_tail] using
      hd.apply_mem_of_isClosed hS (hs x hx) (fun y hy ↦ ih hmn.le y hy (Fin.tail v)) (v 0)

/-- The `On` form of `HasFTaylorSeriesUpTo.codRestrict`. -/
lemma HasFTaylorSeriesUpToOn.codRestrict {s : Set E} (hp : HasFTaylorSeriesUpToOn n f p s)
    (hmem : ∀ x, f x ∈ S) (hpS : ∀ x m v, p x m v ∈ S) :
    HasFTaylorSeriesUpToOn n (fun x ↦ (⟨f x, hmem x⟩ : S))
      (fun x m ↦ (p x m).codRestrict S (hpS x m)) s := by
  refine ⟨fun x hx ↦ ?_, fun m hm x hx ↦ ?_, fun m hm ↦ ?_⟩
  · ext; simpa using hp.zero_eq x hx
  · refine (S.subtypeₗᵢ.compContinuousMultilinearMapₗᵢ.comp_hasFDerivWithinAt_iff).1 ?_
    simp only [LinearIsometry.compContinuousMultilinearMapₗᵢ_apply,
      Submodule.subtypeₗᵢ_toContinuousLinearMap,
      Submodule.subtypeL_compContinuousMultilinearMap_codRestrict]
    exact hp.fderivWithin m hm x hx
  · exact (S.subtypeₗᵢ.compContinuousMultilinearMapₗᵢ.isometry.comp_continuousOn_iff).1
      (by simpa only [Function.comp_def, LinearIsometry.compContinuousMultilinearMapₗᵢ_apply,
        Submodule.subtypeₗᵢ_toContinuousLinearMap,
        Submodule.subtypeL_compContinuousMultilinearMap_codRestrict] using hp.cont m hm)

end Taylor

/-!
## D. `C^n` corestriction
-/

section ContDiff

variable {S : Submodule 𝕜 F} {f : E → F} {n : ℕ∞}

/-- `C^n` on a set reflects along corestriction to a closed submodule, for every `n ≤ ∞`. The
proof uses `UniqueDiffOn`, since a derivative within `s` is determined only on the tangent cone;
it is not necessary, as a singleton shows (`contDiffWithinAt_singleton`). The order `ω` is
excluded: `ContDiffOn 𝕜 ω` is a statement about power series rather than derivatives. -/
lemma ContDiffOn.codRestrict {s : Set E} (hS : IsClosed (S : Set F)) (hs : UniqueDiffOn 𝕜 s)
    (hf : ContDiffOn 𝕜 n f s) (hmem : ∀ x, f x ∈ S) :
    ContDiffOn 𝕜 n (fun x ↦ (⟨f x, hmem x⟩ : S)) s := by
  classical
  -- Truncate the Taylor series above `n` and off `s`, where it carries no information and need
  -- not be `S`-valued; the three defining conditions only ever look at `s` and at orders `≤ n`.
  refine (((hf.ftaylorSeriesWithin hs).congr_series (q := fun x m ↦
    if (m : ℕ∞ω) ≤ (n : ℕ∞ω) ∧ x ∈ s then ftaylorSeriesWithin 𝕜 f s x m else 0)
    fun m hm x hx ↦ by simp [hm, hx]).codRestrict hmem fun x m v ↦ ?_).contDiffOn
  split_ifs with h
  · exact (hf.ftaylorSeriesWithin hs).apply_mem_of_isClosed hS hs (fun y _ ↦ hmem y) m h.1 x
      h.2 v
  · simp

/-- `C^n` reflects along corestriction to a closed submodule, for every `n ≤ ∞`. -/
lemma ContDiff.codRestrict (hS : IsClosed (S : Set F)) (hf : ContDiff 𝕜 n f)
    (hmem : ∀ x, f x ∈ S) : ContDiff 𝕜 n fun x ↦ (⟨f x, hmem x⟩ : S) :=
  contDiffOn_univ.1 ((contDiffOn_univ.2 hf).codRestrict hS uniqueDiffOn_univ hmem)

/-- `C^n` corestricts to any submodule, closed or not, containing the iterated derivatives of
order `≤ n`: the Taylor series corestricts termwise (`HasFTaylorSeriesUpTo.codRestrict`). -/
lemma ContDiff.codRestrict_of_iteratedFDeriv_mem (hf : ContDiff 𝕜 n f) (hmem : ∀ x, f x ∈ S)
    (hS : ∀ x (m : ℕ), (m : ℕ∞) ≤ n → ∀ v, iteratedFDeriv 𝕜 m f x v ∈ S) :
    ContDiff 𝕜 n fun x ↦ (⟨f x, hmem x⟩ : S) := by
  classical
  refine contDiffOn_univ.1 ((((hasFTaylorSeriesUpToOn_univ_iff.2 hf.ftaylorSeries).congr_series
    (q := fun x m ↦ if (m : ℕ∞ω) ≤ (n : ℕ∞ω) then _root_.ftaylorSeries 𝕜 f x m else 0)
    fun m hm x _ ↦ by simp [hm]).codRestrict hmem fun x m v ↦ ?_).contDiffOn)
  split_ifs with h
  · exact hS x m (mod_cast h) v
  · simp

/-- Smoothness of order `n ≤ ∞` on a set does not see the corestriction to a closed submodule. -/
lemma Submodule.contDiffOn_subtype_iff (hS : IsClosed (S : Set F)) {s : Set E}
    (hs : UniqueDiffOn 𝕜 s) {g : E → S} :
    ContDiffOn 𝕜 n (fun x ↦ (g x : F)) s ↔ ContDiffOn 𝕜 n g s :=
  ⟨fun h ↦ h.codRestrict hS hs fun x ↦ (g x).2,
    fun h ↦ ContDiff.comp_contDiffOn S.subtypeL.contDiff h⟩

/-- Smoothness of order `n ≤ ∞` does not see the corestriction to a closed submodule. -/
lemma Submodule.contDiff_subtype_iff (hS : IsClosed (S : Set F)) {g : E → S} :
    ContDiff 𝕜 n (fun x ↦ (g x : F)) ↔ ContDiff 𝕜 n g :=
  ⟨fun h ↦ h.codRestrict hS fun x ↦ (g x).2,
    fun h ↦ ContDiff.continuousLinearMap_comp S.subtypeL h⟩

end ContDiff

/-!
## E. Corestriction to a complemented submodule, at every order
-/

section Complemented

variable {S : Submodule 𝕜 F} {f : E → F}

/-- Corestriction to a complemented submodule preserves every order `n`, `ω` included: a
continuous projection `P : F →L[𝕜] S` writes the corestriction as `P ∘ f`, so no characteristic
enters. Closedness alone reaches `n ≤ ∞` (`ContDiff.codRestrict`). -/
lemma ContDiff.codRestrict_of_closedComplemented (hS : S.ClosedComplemented) {n : ℕ∞ω}
    (hf : ContDiff 𝕜 n f) (hmem : ∀ x, f x ∈ S) : ContDiff 𝕜 n fun x ↦ (⟨f x, hmem x⟩ : S) := by
  obtain ⟨P, hP⟩ := hS
  convert P.contDiff.comp hf using 1
  exact funext fun x ↦ (hP ⟨f x, hmem x⟩).symm

/-- The `On` form of `ContDiff.codRestrict_of_closedComplemented`. Unlike `ContDiffOn.codRestrict`,
no `UniqueDiffOn` is needed: the projection is applied to `f`, not to its derivatives. -/
lemma ContDiffOn.codRestrict_of_closedComplemented (hS : S.ClosedComplemented) {n : ℕ∞ω}
    {s : Set E} (hf : ContDiffOn 𝕜 n f s) (hmem : ∀ x, f x ∈ S) :
    ContDiffOn 𝕜 n (fun x ↦ (⟨f x, hmem x⟩ : S)) s := by
  obtain ⟨P, hP⟩ := hS
  convert P.contDiff.comp_contDiffOn hf using 1
  exact funext fun x ↦ (hP ⟨f x, hmem x⟩).symm

/-- Analyticity corestricts to a complemented submodule. -/
lemma AnalyticAt.codRestrict (hS : S.ClosedComplemented) {x : E} (hf : AnalyticAt 𝕜 f x)
    (hmem : ∀ y, f y ∈ S) : AnalyticAt 𝕜 (fun y ↦ (⟨f y, hmem y⟩ : S)) x := by
  obtain ⟨P, hP⟩ := hS
  convert (P.analyticAt (f x)).comp hf using 1
  exact funext fun y ↦ (hP ⟨f y, hmem y⟩).symm

/-- The `OnNhd` form of `AnalyticAt.codRestrict`. -/
lemma AnalyticOnNhd.codRestrict (hS : S.ClosedComplemented) {s : Set E}
    (hf : AnalyticOnNhd 𝕜 f s) (hmem : ∀ y, f y ∈ S) :
    AnalyticOnNhd 𝕜 (fun y ↦ (⟨f y, hmem y⟩ : S)) s :=
  fun x hx ↦ (hf x hx).codRestrict hS hmem

end Complemented

/-!
## F. Reflection along an isometric embedding
-/

section Embedding

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- The `On` form of `LinearIsometry.comp_contDiff_iff`, on a uniquely differentiable set
(`ContDiffOn.codRestrict`). -/
lemma LinearIsometry.comp_contDiffOn_iff (e : Y →ₗᵢ[𝕜] Z) (he : IsClosed (Set.range e))
    {n : ℕ∞} {g : E → Y} {s : Set E} (hs : UniqueDiffOn 𝕜 s) :
    ContDiffOn 𝕜 n (fun x ↦ e (g x)) s ↔ ContDiffOn 𝕜 n g s := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.toContinuousLinearMap.contDiff.comp_contDiffOn h⟩
  have hg : (fun x ↦ e.equivRange.symm ⟨e (g x), LinearMap.mem_range_self _ (g x)⟩) = g :=
    funext fun x ↦ e.equivRange.symm_apply_apply (g x)
  rw [← hg]
  exact e.equivRange.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn
    (h.codRestrict (S := LinearMap.range e.toLinearMap) he hs fun x ↦
      LinearMap.mem_range_self _ (g x))

/-- `C^n` reflects along an isometric embedding of the codomain with closed range, for `n ≤ ∞`:
`ContinuousLinearEquiv.comp_contDiff_iff` with surjectivity weakened to a closed range. -/
lemma LinearIsometry.comp_contDiff_iff (e : Y →ₗᵢ[𝕜] Z) (he : IsClosed (Set.range e))
    {n : ℕ∞} {g : E → Y} : ContDiff 𝕜 n (fun x ↦ e (g x)) ↔ ContDiff 𝕜 n g := by
  simpa only [contDiffOn_univ] using e.comp_contDiffOn_iff he uniqueDiffOn_univ (n := n) (g := g)

/-- `C^n` reflects along any isometric embedding of the codomain whose range contains the
iterated derivatives of order `≤ n`; no closed or complemented range is asked. -/
lemma LinearIsometry.contDiff_of_comp_of_iteratedFDeriv_mem (e : Y →ₗᵢ[𝕜] Z) {n : ℕ∞}
    {g : E → Y} (hg : ContDiff 𝕜 n fun x ↦ e (g x))
    (hS : ∀ x (m : ℕ), (m : ℕ∞) ≤ n → ∀ v,
      iteratedFDeriv 𝕜 m (fun x ↦ e (g x)) x v ∈ LinearMap.range e.toLinearMap) :
    ContDiff 𝕜 n g := by
  have hgg : (fun x ↦ e.equivRange.symm ⟨e (g x), LinearMap.mem_range_self _ (g x)⟩) = g :=
    funext fun x ↦ e.equivRange.symm_apply_apply (g x)
  rw [← hgg]
  exact e.equivRange.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp
    (hg.codRestrict_of_iteratedFDeriv_mem (fun x ↦ LinearMap.mem_range_self _ (g x)) hS)

/-- `LinearIsometry.comp_contDiff_iff` for `e.postcomp`, at variable types: on concrete operator
spaces, unifying the seminormed instances of `e.postcomp` with the normed binders is slow. -/
lemma LinearIsometry.postcomp_comp_contDiff_iff (e : Y →ₗᵢ[𝕜] Z) (he : IsClosed (Set.range e))
    {n : ℕ∞} {g : E → X →L[𝕜] Y} :
    ContDiff 𝕜 n (fun x ↦ e.postcomp (g x)) ↔ ContDiff 𝕜 n g :=
  LinearIsometry.comp_contDiff_iff _ (e.isClosed_range_postcomp he)

/-- `C^n` reflects along an isometric embedding with complemented range, for every `n`, `ω`
included. The `ω` companion of `LinearIsometry.comp_contDiff_iff`. -/
lemma LinearIsometry.comp_contDiff_iff_of_closedComplemented (e : Y →ₗᵢ[𝕜] Z)
    (he : (LinearMap.range e.toLinearMap).ClosedComplemented) {n : ℕ∞ω} {g : E → Y} :
    ContDiff 𝕜 n (fun x ↦ e (g x)) ↔ ContDiff 𝕜 n g := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.toContinuousLinearMap.contDiff.comp h⟩
  have hg : (fun x ↦ e.equivRange.symm ⟨e (g x), LinearMap.mem_range_self _ (g x)⟩) = g :=
    funext fun x ↦ e.equivRange.symm_apply_apply (g x)
  rw [← hg]
  exact e.equivRange.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp
    (h.codRestrict_of_closedComplemented he fun x ↦ LinearMap.mem_range_self _ (g x))

/-- An isometric embedding with complemented range has a continuous linear left inverse: the
projection onto the range, read back through the isometry. -/
lemma LinearIsometry.exists_leftInverse_of_closedComplemented (e : Y →ₗᵢ[𝕜] Z)
    (he : (LinearMap.range e.toLinearMap).ClosedComplemented) :
    ∃ r : Z →L[𝕜] Y, ∀ y, r (e y) = y := by
  obtain ⟨P, hP⟩ := he
  refine ⟨e.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp P, fun y ↦ ?_⟩
  have hPy : P (e y) = e.equivRange y := hP (e.equivRange y)
  simp [hPy]

end Embedding
