/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Restricting a partial diffeomorphism to an open set

The restriction `Φ.restrOpen s hs` of a partial diffeomorphism `Φ` to an open set `s` has source
`Φ.source ∩ s` and the same maps, as `OpenPartialHomeomorph.restrOpen` does for partial
homeomorphisms.

## i. Overview

Composition with a `C^n` partial diffeomorphism preserves `C^m` regularity,
`m ≤ n`, at points of its source. An injective local diffeomorphism on an open set is a partial
diffeomorphism with that source, inverted by `Function.invFunOn`. On a Banach manifold, a map that
is `C^n` at an interior point, `minSmoothness 𝕜 1 ≤ n`, with invertible derivative there, maps the
neighbourhood filter of the point onto that of its image.

* `PartialDiffeomorph.restrOpen`: the restriction of a partial diffeomorphism to an open set.

## ii. Key results

* `PartialDiffeomorph.contMDiffAt_comp_iff`: `f ∘ Φ` is `C^m` at `x` iff `f` is `C^m` at `Φ x`.
* `IsLocalDiffeomorphOn.exists_partialDiffeomorph`: an injective local diffeomorphism on an open
  set is a partial diffeomorphism.
* `ContMDiffAt.map_nhds_eq_of_isInvertible_mfderiv`,
  `Manifold.image_mem_nhds_of_isInvertible_mfderiv`: a map with invertible derivative at an
  interior point maps neighbourhoods onto neighbourhoods.

## iii. Table of contents

- A. Restricting a partial diffeomorphism to an open set

## iv. References

* `Mathlib.Geometry.Manifold.LocalDiffeomorph`
* `Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary`
* `Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv`
-/

/-!
## A. Restricting a partial diffeomorphism to an open set
-/

open Set Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : WithTop ℕ∞}

namespace PartialDiffeomorph

public section

/-- The restriction of a partial diffeomorphism to an open set `s`: source `Φ.source ∩ s`,
target `Φ.target ∩ Φ.symm ⁻¹' s`, and the same maps. -/
@[expose]
def restrOpen (Φ : PartialDiffeomorph I J M N n) (s : Set M) (hs : IsOpen s) :
    PartialDiffeomorph I J M N n where
  __ := Φ.toOpenPartialHomeomorph.restrOpen s hs
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left

variable (Φ : PartialDiffeomorph I J M N n) {s : Set M} (hs : IsOpen s)

@[simp]
lemma restrOpen_source : (Φ.restrOpen s hs).source = Φ.source ∩ s := rfl

@[simp]
lemma restrOpen_target : (Φ.restrOpen s hs).target = Φ.target ∩ Φ.symm ⁻¹' s := rfl

@[simp]
lemma coe_restrOpen : ⇑(Φ.restrOpen s hs) = Φ := rfl

@[simp]
lemma coe_restrOpen_symm : ⇑(Φ.restrOpen s hs).symm = Φ.symm := rfl

/-- Regularity through a partial diffeomorphism: for `x` in the source of a `C^n` partial
diffeomorphism `Φ` and `m ≤ n`, `f ∘ Φ` is `C^m` at `x` exactly when `f` is `C^m` at `Φ x`. -/
lemma contMDiffAt_comp_iff {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] {f : N → M''} {x : M}
    (hx : x ∈ Φ.source) {m : WithTop ℕ∞} (hm : m ≤ n) :
    ContMDiffAt I I'' m (f ∘ Φ) x ↔ ContMDiffAt J I'' m f (Φ x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp x ((Φ.contMDiffOn.contMDiffAt
    (Φ.open_source.mem_nhds hx)).of_le hm)⟩
  have hs : ContMDiffAt J I n Φ.symm (Φ x) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hx))
  have hev : (f ∘ Φ) ∘ Φ.symm =ᶠ[𝓝 (Φ x)] f := by
    filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hx)] with z hz
    exact congrArg f (Φ.right_inv hz)
  exact (ContMDiffAt.comp_of_eq h (hs.of_le hm) (Φ.left_inv hx)).congr_of_eventuallyEq hev.symm

end

end PartialDiffeomorph

public section

/-- An injective local diffeomorphism on an open set `s` is a partial diffeomorphism with source
`s` and target `f '' s`, inverted by `Function.invFunOn f s`: near each point of the image the
inverse agrees with a local inverse, by injectivity. `M` must be nonempty: no partial
diffeomorphism goes from the empty manifold to a nonempty one. -/
lemma IsLocalDiffeomorphOn.exists_partialDiffeomorph [Nonempty M] {f : M → N} {s : Set M}
    (hs : IsOpen s) (hf : IsLocalDiffeomorphOn I J n f s) (hinj : InjOn f s) :
    ∃ Φ : PartialDiffeomorph I J M N n, Φ.source = s ∧ Φ.target = f '' s ∧ (Φ : M → N) = f ∧
      (Φ.symm : N → M) = Function.invFunOn f s := by
  have hh := hf.isLocalHomeomorphOn
  have hd : s.domRestrict f = f ∘ Subtype.val := rfl
  have ho : IsOpenMap (s.domRestrict f) := by
    refine IsOpenMap.of_nhds_le fun x ↦ ?_
    have h : map (s.domRestrict f) (𝓝 x) = 𝓝 (f x) := by
      rw [hd, ← map_map, map_nhds_subtype_val, nhdsWithin_eq_nhds.2 (hs.mem_nhds x.2),
        hh.map_nhds_eq x.2]
    exact h.ge
  have hinv : ∀ y ∈ f '' s, ContMDiffAt J I n (Function.invFunOn f s) y := by
    rintro _ ⟨x, hx, rfl⟩
    have hl := hf ⟨x, hx⟩
    have hg : ContMDiffAt J I n hl.localInverse (f x) := hl.contMDiffAt_localInverse
    refine hg.congr_of_eventuallyEq ?_
    have hgx : hl.localInverse (f x) = x := hl.localInverse_left_inv hl.localInverse_mem_target
    have hmem : ∀ᶠ y in 𝓝 (f x), hl.localInverse y ∈ s :=
      hl.continuousAt_localInverse.preimage_mem_nhds (by rw [hgx]; exact hs.mem_nhds hx)
    filter_upwards [hmem, hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source]
      with y hys hy
    have hfy : f (hl.localInverse y) = y := hl.localInverse_right_inv hy
    have hex : ∃ a ∈ s, f a = y := ⟨_, hys, hfy⟩
    exact hinj (Function.invFunOn_mem hex) hys
      ((Function.invFunOn_eq hex).trans hfy.symm)
  refine ⟨{ toPartialEquiv := hinj.toPartialEquiv f s
            open_source := hs
            open_target := by simpa using ho.isOpen_range
            contMDiffOn_toFun := hf.contMDiffOn
            contMDiffOn_invFun := fun y hy ↦ (hinv y hy).contMDiffWithinAt }, rfl, rfl, rfl, rfl⟩


open Set Filter Topology
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A map `C^n` at an interior point, with invertible derivative, maps `𝓝 x` onto `𝓝 (f x)`. -/
lemma ContMDiffAt.map_nhds_eq_of_isInvertible_mfderiv [CompleteSpace E] {f : M → M'}
    {x : M} {n : ℕ∞ω} (hf : ContMDiffAt I I' n f x) (hn : minSmoothness 𝕜 1 ≤ n)
    (hx : I.IsInteriorPoint x) (hd : (mfderiv I I' f x).IsInvertible) :
    map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, he⟩ : ∃ e : E ≃L[𝕜] E', (e : E →L[𝕜] E') = mfderiv I I' f x := hd
  have hr := range_mem_nhds_isInteriorPoint hx
  have hs : HasStrictFDerivAt (writtenInExtChartAt I I' x f) (e : E →L[𝕜] E')
      (extChartAt I x x) := by
    rw [he, (hf.mdifferentiableAt (one_pos.trans_le (le_minSmoothness.trans hn)).ne').mfderiv,
      fderivWithin_of_mem_nhds hr]
    exact ((contMDiffAt_iff.1 hf).2.contDiffAt hr).hasStrictFDerivAt_of_minSmoothness hn
  have hg := hs.map_nhds_eq_of_equiv
  have hmem : range I' ∈ 𝓝 (writtenInExtChartAt I I' x f (extChartAt I x x)) :=
    hg ▸ mem_map.2 (univ_mem' fun y ↦ by simp [writtenInExtChartAt])
  have hev : f =ᶠ[𝓝 x] (extChartAt I' (f x)).symm ∘ writtenInExtChartAt I I' x f ∘
      extChartAt I x := by
    filter_upwards [chart_source_mem_nhds H x,
      (contMDiffAt_iff.1 hf).1.preimage_mem_nhds (chart_source_mem_nhds H' (f x))] with y hy hfy
    simp [writtenInExtChartAt, (chartAt H x).left_inv hy, (chartAt H' (f x)).left_inv hfy]
  rw [map_congr hev, ← map_map, ← map_map, map_extChartAt_nhds, nhdsWithin_eq_nhds.2 hr, hg,
    ← nhdsWithin_eq_nhds.2 hmem]
  simpa [writtenInExtChartAt] using map_extChartAt_symm_nhdsWithin_range (I := I') (f x)

variable (I) in
/-- A map `C¹` near an interior point, with invertible derivative, carries neighbourhoods to
neighbourhoods. -/
lemma Manifold.image_mem_nhds_of_isInvertible_mfderiv [IsRCLikeNormedField 𝕜] [CompleteSpace E]
    {φ : M → M'} {U : Set M} {x : M} (hU : U ∈ 𝓝 x) (hφ : ContMDiffOn I I' 1 φ U)
    (hx : I.IsInteriorPoint x) (hd : (mfderiv I I' φ x).IsInvertible) :
    φ '' U ∈ 𝓝 (φ x) :=
  (hφ.contMDiffAt hU).map_nhds_eq_of_isInvertible_mfderiv (by simp) hx hd ▸ image_mem_map hU

/-- The second coordinate of a local diffeomorphism to a product is a submersion. -/
lemma IsLocalDiffeomorphAt.surjective_mvfderiv_snd
    {n : ℕ∞ω} {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : M → F × G} {x : M}
    (h : IsLocalDiffeomorphAt I 𝓘(𝕜, F × G) n f x) (hn : n ≠ 0) :
    Function.Surjective (mvfderiv I (Prod.snd ∘ f) x) := by
  have hs : Function.Surjective (mvfderiv I f x) :=
    (h.isInvertible_mfderiv hn).surjective
  intro w
  obtain ⟨u, hu⟩ := hs (0, w)
  refine ⟨u, ?_⟩
  rw [mvfderiv_comp_apply x differentiableAt_snd.mdifferentiableAt
    (h.mdifferentiableAt hn), mvfderiv_eq_fderiv, fderiv_snd]
  exact congrArg Prod.snd hu

/-- A coordinate of a local diffeomorphism to a nontrivial factor cannot be critical. -/
lemma IsLocalDiffeomorphAt.mvfderiv_snd_ne_zero
    {n : ℕ∞ω} {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [Nontrivial G] {f : M → F × G} {x : M}
    (h : IsLocalDiffeomorphAt I 𝓘(𝕜, F × G) n f x) (hn : n ≠ 0) :
    mvfderiv I (Prod.snd ∘ f) x ≠ 0 := by
  intro he
  obtain ⟨w, hw⟩ := exists_ne (0 : G)
  obtain ⟨u, hu⟩ := h.surjective_mvfderiv_snd hn w
  rw [he] at hu
  exact hw hu.symm

end
