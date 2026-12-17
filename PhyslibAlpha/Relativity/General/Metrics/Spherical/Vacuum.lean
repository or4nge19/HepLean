/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.PseudoRiemannian.WarpedProduct.Mass
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Connection
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.KretschmannValue
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.ReissnerNordstromDeSitter

/-!
# Static spherical vacuum metrics on spacetime patches

## i. Overview

On a regular open patch the time equation determines all components of the vacuum
equation with cosmological constant. Differentiating the radial equation gives the
angular equation. The mass first integral then identifies the lapse with the Kottler
profile on each connected range of radii. This classification assumes the static
one-function ansatz of `StaticSphericalMetric`.

## ii. Key results

* `satisfiesEinstein_iff_radial` reduces the intrinsic vacuum equation to one scalar equation.
* `satisfiesEinstein_iff_existsUnique_mass` gives the classification on a connected radial range.
* `satisfiesEinstein_schwarzschildDeSitter` treats every regular open patch, including those
  meeting more than one component of the regular set.
* `kretschmann_eq_iff_zero_mass` detects the zero-mass profile at a single point.

## iii. Table of contents

- A. Regularity of the metric
- B. Reduction to the time equation
- C. Classification
- D. Curvature and mass

## iv. References

The component identities used here are proved in `Metrics.Spherical.EinsteinCurv`.
-/

public section

open scoped Manifold ContDiff Topology
open Filter TopologicalSpace PseudoRiemannian

namespace GeneralRelativity.Metrics.Spherical

/-!
## A. Regularity of the metric
-/

lemma isOpenMap_radius : IsOpenMap radius :=
  (Lorentz.Vector.coordCLM (Sum.inr 0 : Fin 1 ⊕ Fin 3)).isOpenMap
    (fun r ↦ ⟨pointAt r 0, radius_pointAt r 0⟩)

variable {S : StaticSphericalMetric} {U : Opens (SpaceTime 3)}

/-- The intrinsic metric has exactly the regularity of the radial profile on the radii
attained in the patch. -/
lemma isContMDiffPseudoRiemannianBundle_iff {n : ℕ∞ω}
    (hU : (U : Set (SpaceTime 3)) ⊆ regular S) :
    letI := (toCoordinateMetric S).tangentPseudoInner (U := U) hU
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, SpaceTime 3) n (SpaceTime 3)
      (TangentSpace 𝓘(ℝ, SpaceTime 3) : U → Type _) ↔
        ContDiffOn ℝ n S.metricFn (radius '' (U : Set (SpaceTime 3))) := by
  let _ := (toCoordinateMetric S).tangentPseudoInner (U := U) hU
  rw [(toCoordinateMetric S).isContMDiffPseudoRiemannianBundle_iff (U := U) hU]
  simp_rw [toCoordinateMetric_gComp]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    exact ((contDiffAt_gComp_iff S x (hU hx).2.1).mp fun i j ↦
      (h i j).contDiffAt (U.isOpen.mem_nhds hx)).contDiffWithinAt
  · intro h i j x hx
    exact ((contDiffAt_gComp_iff S x (hU hx).2.1).mpr
      (h.contDiffAt ((isOpenMap_radius _ U.isOpen).mem_nhds
        (Set.mem_image_of_mem radius hx))) i j).contDiffWithinAt

/-!
## B. Reduction to the time equation
-/

variable (hU : (U : Set (SpaceTime 3)) ⊆ regular S)
    (hf : ContDiffOn ℝ 2 S.metricFn (radius '' (U : Set (SpaceTime 3))))
    (Λ κ : ℝ)

/-- The time component alone forces the intrinsic vacuum equation on an open patch. -/
lemma satisfiesEinstein_iff_radial :
    let C := toCoordinateMetric S
    letI := C.tangentPseudoInner (U := U) hU
    letI := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
    SatisfiesEinstein 𝓘(ℝ, SpaceTime 3) U Λ κ 0 ↔
      ∀ r ∈ radius '' (U : Set (SpaceTime 3)), r * deriv S.metricFn r + S.metricFn r =
        1 - Λ * r ^ 2 := by
  let C := toCoordinateMetric S
  let _ := C.tangentPseudoInner (U := U) hU
  let _ := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
  have ho := isOpenMap_radius _ U.isOpen
  have hd (r : ℝ) (hr : r ∈ radius '' (U : Set (SpaceTime 3))) :=
    (hf.contDiffAt (ho.mem_nhds hr)).differentiableAt two_ne_zero
  have hn (r : ℝ) (hr : r ∈ radius '' (U : Set (SpaceTime 3))) :
      ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ S.metricFn s :=
    eventually_of_mem (ho.mem_nhds hr) hd
  have h₂ (r : ℝ) (hr : r ∈ radius '' (U : Set (SpaceTime 3))) :=
    ((hf.contDiffAt (ho.mem_nhds hr)).derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hg := (C.isContMDiffPseudoRiemannianBundle_iff (n := 2) (U := U) hU).mp inferInstance
  refine (C.satisfiesEinstein_iff_components (U := U) hU hg Λ κ 0).trans ?_
  simp only [C, Pi.zero_apply, toCoordinateMetric_gComp]
  refine Iff.trans (b := ∀ y : U, ∀ i j, (toCoordinateMetric S).einsteinComp y i j +
    Λ * gComp S y i j = 0) ?_ ?_
  · refine forall_congr' fun y ↦ forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    rw [← mul_zero κ]
    exact Iff.rfl
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    have hr := Set.mem_image_of_mem radius hx
    have h' := h ⟨x, hx⟩ (Sum.inl 0) (Sum.inl 0)
    rw [einstein_tt S x (hU hx) (hd _ hr).continuousAt (hn _ hr) (hd _ hr)
      (hU hx).2.1 (h₂ _ hr), gComp_tt] at h'
    field_simp [(hU hx).1, (hU hx).2.1] at h'
    rw [mul_zero] at h'
    linarith only [(mul_eq_zero.mp h').resolve_left (hU hx).2.1]
  · intro h y i j
    have hx := hU y.2
    have hr := Set.mem_image_of_mem radius y.2
    have h₁ := h _ hr
    have h' := hd _ hr
    have hd' := h₂ _ hr
    have h₂' : radius y * deriv (deriv S.metricFn) (radius y) +
        2 * deriv S.metricFn (radius y) = -(2 * Λ * radius y) := by
      have he := angular_eq_of_radial (d := 1) (b := 1) (c := Λ) h' hd'
        (eventually_of_mem (ho.mem_nhds hr) fun s hs ↦ by rw [one_mul, h s hs])
      norm_num at he
      exact he
    have hc := h'.continuousAt
    have he := hn _ hr
    by_cases hij : i = j
    · subst j
      rcases i with i | i
      · have : i = 0 := Subsingleton.elim _ _
        subst i
        rw [einstein_tt S y hx hc he h' hx.2.1 hd', gComp_tt]
        field_simp [hx.1]
        linear_combination -S.metricFn (radius y) * h₁
      · rcases show i = 0 ∨ i = 1 ∨ i = 2 from by fin_cases i <;> simp with rfl | rfl | rfl
        · rw [einstein_rr S y hx hc he h' hx.2.1 hd', gComp_rr]
          field_simp [hx.1, hx.2.1]
          linear_combination h₁
        · rw [einstein_thetatheta S y hx hc he h' hx.2.1 hd', gComp_thetatheta, h₂']
          ring
        · rw [einstein_phiphi S y hx hc he h' hx.2.1 hd', gComp_phiphi, h₂']
          ring
    · rw [einsteinComp_eq_zero_of_ne S y hx hc he h' hx.2.1 hd' hij, gComp_off _ _ hij,
        mul_zero, add_zero]

/-!
## C. Classification
-/

/-- The four-dimensional spherical normalization of the Tangherlini lapse. -/
private lemma schwarzschildDeSitter_metricFn_eq (m Λ r : ℝ) :
    (schwarzschildDeSitter m Λ).metricFn r =
      1 - 2 * m / r ^ 1 - 2 * Λ * r ^ 2 / (((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 2 : ℝ)) := by
  simp only [schwarzschildDeSitter, Nat.cast_one, pow_one]
  ring

/-- A single mass is forced on a connected range of radii. The spacetime patch itself
can have disconnected time or angular slices. -/
lemma satisfiesEinstein_iff_existsUnique_mass
    (hc : IsConnected (radius '' (U : Set (SpaceTime 3)))) :
    let C := toCoordinateMetric S
    letI := C.tangentPseudoInner (U := U) hU
    letI := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
    SatisfiesEinstein 𝓘(ℝ, SpaceTime 3) U Λ κ 0 ↔
      ∃! m : ℝ, Set.EqOn S.metricFn (schwarzschildDeSitter m Λ).metricFn
        (radius '' (U : Set (SpaceTime 3))) := by
  have h0 : ∀ r ∈ radius '' (U : Set (SpaceTime 3)), r ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hU hx).1
  refine (satisfiesEinstein_iff_radial hU hf Λ κ).trans ?_
  refine Iff.trans ?_ ((radial_eq_iff_existsUnique_tangherlini (isOpenMap_radius _ U.isOpen)
    hc h0 (hf.differentiableOn two_ne_zero) 1 1 Λ).trans ?_)
  · norm_num
  · simp_rw [← schwarzschildDeSitter_metricFn_eq]
    rfl

variable (m : ℝ)

/-- The Kottler profile is smooth on the regular part for every mass and cosmological constant. -/
lemma contDiffOn_schwarzschildDeSitter {n : ℕ∞ω}
    (h : (U : Set (SpaceTime 3)) ⊆ regular (schwarzschildDeSitter m Λ)) :
    ContDiffOn ℝ n (schwarzschildDeSitter m Λ).metricFn (radius '' (U : Set (SpaceTime 3))) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ((contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id (h hx).1)).sub
    ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const _)).contDiffWithinAt

/-- Kottler, including ordinary Schwarzschild at zero cosmological constant, solves the
intrinsic vacuum equation on any regular open patch. -/
lemma satisfiesEinstein_schwarzschildDeSitter
    (h : (U : Set (SpaceTime 3)) ⊆ regular (schwarzschildDeSitter m Λ)) :
    let C := toCoordinateMetric (schwarzschildDeSitter m Λ)
    letI := C.tangentPseudoInner (U := U) h
    letI := (isContMDiffPseudoRiemannianBundle_iff (n := 2) h).mpr
      (contDiffOn_schwarzschildDeSitter Λ m h)
    SatisfiesEinstein 𝓘(ℝ, SpaceTime 3) U Λ κ 0 := by
  apply (satisfiesEinstein_iff_radial h (contDiffOn_schwarzschildDeSitter Λ m h) Λ κ).mpr
  rintro _ ⟨x, hx, rfl⟩
  have hr := (h hx).1
  have hd := ((contDiffOn_schwarzschildDeSitter (n := 2) Λ m h).contDiffAt
    ((isOpenMap_radius _ U.isOpen).mem_nhds
      (Set.mem_image_of_mem radius hx))).differentiableAt two_ne_zero
  have he : (fun r ↦ tangherliniMass 1 1 Λ r ((schwarzschildDeSitter m Λ).metricFn r))
      =ᶠ[𝓝 (radius x)] fun _ ↦ m := by
    filter_upwards [isOpen_ne.mem_nhds hr] with r hr'
    exact (tangherliniMass_eq_iff hr').mpr (schwarzschildDeSitter_metricFn_eq m Λ r)
  have ht := (radial_eq_iff_deriv_tangherliniMass hr hd 1 1 Λ).mpr
    (he.deriv_eq.trans (deriv_const _ m))
  norm_num at ht
  exact ht

/-!
## D. Curvature and mass
-/

/-- On any vacuum patch the Kretschmann scalar splits into a cosmological term and a
nonnegative mass term. This identity is local even when different components have
different masses. -/
lemma kretschmann_of_satisfiesEinstein :
    letI := (toCoordinateMetric S).tangentPseudoInner (U := U) hU
    letI := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
    SatisfiesEinstein 𝓘(ℝ, SpaceTime 3) U Λ κ 0 → ∀ x : U,
      kretschmann S x = 8 * Λ ^ 2 / 3 +
        48 * tangherliniMass 1 1 Λ (radius x) (S.metricFn (radius x)) ^ 2 / radius x ^ 6 := by
  intro h x
  have hx := hU x.2
  have hr := Set.mem_image_of_mem radius x.2
  have ho := (isOpenMap_radius _ U.isOpen).mem_nhds hr
  have hc := hf.contDiffAt ho
  have he := (satisfiesEinstein_iff_radial hU hf Λ κ).mp h
  have h₂ := angular_eq_of_radial (d := 1) (b := 1) (c := Λ)
    (hc.differentiableAt two_ne_zero) ((hc.derivWithin (m := 1) (by norm_num)).differentiableAt_one)
    (eventually_of_mem ho fun s hs ↦ by rw [one_mul, he s hs])
  have hd : deriv S.metricFn (radius x) =
      (1 - Λ * radius x ^ 2 - S.metricFn (radius x)) / radius x :=
    (eq_div_iff hx.1).mpr (by linarith only [he _ hr])
  have hd₂ : deriv (deriv S.metricFn) (radius x) =
      (-(2 * Λ * radius x) - 2 * deriv S.metricFn (radius x)) / radius x :=
    (eq_div_iff hx.1).mpr (by linarith only [h₂])
  rw [kretschmann_value S x hx hx.2.1 hc, hd₂, hd, tangherliniMass]
  push_cast
  field_simp [hx.1]
  ring

/-- On a connected range of radii a single measurement attaining the cosmological value
of the Kretschmann scalar characterizes the zero-mass profile on the whole range. -/
lemma kretschmann_eq_iff_zero_mass (hc : IsConnected (radius '' (U : Set (SpaceTime 3)))) :
    letI := (toCoordinateMetric S).tangentPseudoInner (U := U) hU
    letI := (isContMDiffPseudoRiemannianBundle_iff hU).mpr hf
    SatisfiesEinstein 𝓘(ℝ, SpaceTime 3) U Λ κ 0 → ∀ x : U,
      kretschmann S x = 8 * Λ ^ 2 / 3 ↔
        Set.EqOn S.metricFn (schwarzschildDeSitter 0 Λ).metricFn
          (radius '' (U : Set (SpaceTime 3))) := by
  intro h x
  have hr := (hU x.2).1
  have hm (m : ℝ) (he : Set.EqOn S.metricFn (schwarzschildDeSitter m Λ).metricFn
      (radius '' (U : Set (SpaceTime 3)))) :
      tangherliniMass 1 1 Λ (radius x) (S.metricFn (radius x)) = m :=
    (tangherliniMass_eq_iff hr).mpr ((he (Set.mem_image_of_mem radius x.2)).trans
      (schwarzschildDeSitter_metricFn_eq m Λ _))
  rw [kretschmann_of_satisfiesEinstein hU hf Λ κ h x, add_eq_left,
    div_eq_zero_iff, or_iff_left (pow_ne_zero _ hr)]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sq_eq_zero_iff]
  obtain ⟨m, he, _⟩ := (satisfiesEinstein_iff_existsUnique_mass hU hf Λ κ hc).mp h
  exact ⟨fun h0 ↦ (hm m he).symm.trans h0 ▸ he, hm 0⟩

end GeneralRelativity.Metrics.Spherical
