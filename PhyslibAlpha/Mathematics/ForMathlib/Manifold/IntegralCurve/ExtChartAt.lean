/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.Notation

/-!
# Vector fields and integral curves in an extended chart

`VectorField.writtenInExtChartAt I p v` is the vector field `v` read in the extended chart at `p`:
at `z`, the value of `v` at the chart preimage of `z`, transported into the chart by
`tangentCoordChange`.

## i. Overview

A solution of the chart equation `ġ = v_p (g)` that stays in the interior
of the chart target is carried back by the inverse chart to an integral curve of `v`
(`isMIntegralCurveOn_extChartAt_symm_comp`); conversely an integral curve read in the chart solves
it (`IsMIntegralCurveOn.hasDerivWithinAt_extChartAt`). The chart field is as regular as `v` within
the model range at the chart point of `p`, boundary and corners included
(`VectorField.contDiffWithinAt_writtenInExtChartAt`); on a manifold without boundary it is so at
that point (`VectorField.contDiffAt_writtenInExtChartAt`), and near it when `v` is `C^n` near `p`
(`VectorField.eventually_contDiffAt_writtenInExtChartAt`).

* `VectorField.writtenInExtChartAt`: the chart representative of a vector field.

## ii. Key results

* `hasMFDerivAt_extChartAt_symm_comp`, `isMIntegralCurveOn_extChartAt_symm_comp`: solutions of
  the chart equation are integral curves.
* `IsMIntegralCurveOn.hasDerivWithinAt_extChartAt`: conversely, an integral curve read in any
  chart solves the chart equation.
* `VectorField.contDiffWithinAt_writtenInExtChartAt`, `VectorField.contDiffAt_writtenInExtChartAt`,
  `VectorField.eventually_contDiffAt_writtenInExtChartAt`: regularity of the chart field.

## iii. Table of contents

- A. Vector fields and integral curves in an extended chart

## iv. References

* `Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique`
* `Mathlib.Geometry.Manifold.Notation`
-/

/-!
## A. Vector fields and integral curves in an extended chart
-/

@[expose] public section

open Set Function Filter
open scoped Manifold Topology ContDiff

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} [IsManifold I 1 M]

/-- The fibre coordinate of the extended chart of the tangent bundle at `q₀` is the coordinate
change `tangentCoordChange` from the chart at the base point of `q` to the chart at the base
point of `q₀`. -/
lemma TangentBundle.extChartAt_apply_snd (q₀ q : TangentBundle I M) :
    (extChartAt I.tangent q₀ q).2 = tangentCoordChange I q.1 q₀.1 q.1 q.2 := by
  rw [FiberBundle.extChartAt]
  simp only [PartialEquiv.coe_trans, comp_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe, id]
  change (trivializationAt E (TangentSpace I) q₀.1 q).2 = _
  rw [TangentBundle.trivializationAt_apply, tangentCoordChange_def]
  rfl

namespace VectorField

variable (I) in
/-- The vector field `v` *written in the extended chart* around `p`: at `z`, the value of `v` at
the chart preimage of `z`, transported into the chart by `tangentCoordChange`. Solutions of
`ẏ = writtenInExtChartAt I p v y` in the interior of the chart target are integral curves of `v`
read in the chart (`isMIntegralCurveOn_extChartAt_symm_comp`). -/
noncomputable def writtenInExtChartAt (p : M) (v : (x : M) → TangentSpace I x) (z : E) : E :=
  tangentCoordChange I ((extChartAt I p).symm z) p ((extChartAt I p).symm z)
    (v ((extChartAt I p).symm z))

lemma writtenInExtChartAt_extChartAt {p x : M} (hx : x ∈ (extChartAt I p).source) :
    writtenInExtChartAt I p v (extChartAt I p x) = tangentCoordChange I x p x (v x) := by
  rw [writtenInExtChartAt, (extChartAt I p).left_inv hx]

/-- The chart field is the fibre coordinate of the tangent bundle chart readout of the section
`x ↦ (x, v x)`. -/
lemma writtenInExtChartAt_eq_extChartAt_snd (p : M) :
    writtenInExtChartAt I p v = fun z ↦ (extChartAt I.tangent (⟨p, v p⟩ : TangentBundle I M)
      ((T% v) ((extChartAt I p).symm z))).2 := by
  funext z
  rw [TangentBundle.extChartAt_apply_snd]
  rfl

end VectorField

/-- If `g : ℝ → E` solves the chart equation `ġ = v_p (g)` at `t` and stays
in the interior of the chart target, then `(extChartAt I p).symm ∘ g` is tangent to `v` at `t`.
The derivative of the inverse chart undoes the coordinate change `tangentCoordChange`. -/
lemma hasMFDerivAt_extChartAt_symm_comp {g : ℝ → E} {p : M} {t : ℝ}
    (hg : HasDerivAt g (VectorField.writtenInExtChartAt I p v (g t)) t)
    (hmem : g t ∈ interior (extChartAt I p).target) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I ((extChartAt I p).symm ∘ g) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt I p).symm (g t)))) := by
  have htgt : g t ∈ (extChartAt I p).target := interior_subset hmem
  have hsrc : (extChartAt I p).symm (g t) ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target htgt
  have hrange : range I ∈ 𝓝 (g t) :=
    mem_of_superset (isOpen_interior.mem_nhds hmem)
      (interior_subset.trans (extChartAt_target_subset_range p))
  -- the curve in the model space and the inverse chart
  set w := VectorField.writtenInExtChartAt I p v (g t) with hw
  have hg' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) g t ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hg.hasFDerivAt
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (g t) :=
    (mdifferentiableWithinAt_extChartAt_symm htgt).mdifferentiableAt hrange
  refine (hsymm.hasMFDerivAt.comp t hg').congr_mfderiv ?_
  -- `d(φ⁻¹) (dφ (v xₜ)) = v xₜ`, and `dφ (v xₜ)` is the chart field `w`
  have hinv := congrArg (fun L ↦ L (v ((extChartAt I p).symm (g t))))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) htgt)
  rw [mfderivWithin_of_mem_nhds hrange, (hasMFDerivAt_extChartAt hsrc).mfderiv,
    mfderiv_chartAt_eq_tangentCoordChange hsrc] at hinv
  ext
  change mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (g t) ((1 : ℝ →L[ℝ] ℝ) 1 • w) =
    (1 : ℝ →L[ℝ] ℝ) 1 • v ((extChartAt I p).symm (g t))
  rw [one_apply_eq_self, one_smul, one_smul]
  exact hinv

/-- The chart preimage of a solution of the chart equation is an integral curve of `v` on any set
where the solution stays in the interior of the chart target. -/
lemma isMIntegralCurveOn_extChartAt_symm_comp {g : ℝ → E} {p : M} {s : Set ℝ}
    (hg : ∀ t ∈ s, HasDerivAt g (VectorField.writtenInExtChartAt I p v (g t)) t)
    (hmem : ∀ t ∈ s, g t ∈ interior (extChartAt I p).target) :
    IsMIntegralCurveOn ((extChartAt I p).symm ∘ g) v s :=
  fun t ht ↦ (hasMFDerivAt_extChartAt_symm_comp (hg t ht) (hmem t ht)).hasMFDerivWithinAt

/-- An integral curve of `v`, read in the extended chart at any point `p` whose source it is in,
solves the chart equation `ġ = v_p (g)`. Mathlib's `IsMIntegralCurveOn.hasDerivWithinAt` is the
case of a chart at a point of the curve. -/
lemma IsMIntegralCurveOn.hasDerivWithinAt_extChartAt {γ : ℝ → M} {s : Set ℝ} {p : M}
    (hγ : IsMIntegralCurveOn γ v s) {t : ℝ} (ht : t ∈ s) (hsrc : γ t ∈ (extChartAt I p).source) :
    HasDerivWithinAt ((extChartAt I p) ∘ γ)
      (VectorField.writtenInExtChartAt I p v (extChartAt I p (γ t))) s t := by
  have hsrc' : γ t ∈ (chartAt H p).source := extChartAt_source I p ▸ hsrc
  have h : HasFDerivWithinAt ((extChartAt I p) ∘ γ) (((mfderiv I I (chartAt H p) (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t)))) : ℝ →L[ℝ] E) s t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 ((hasMFDerivWithinAt_extChartAt (I := I)
      hsrc').comp t (hγ t ht) (subset_preimage_image _ _))
  have hv : (1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t) : E) 1 = (v (γ t) : E) := by
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  have h' := @HasFDerivWithinAt.hasDerivWithinAt ℝ _ E _ _ _ _ _ _ _ _ h
  exact h'.congr_deriv (((congrArg (mfderiv I I (chartAt H p) (γ t)) hv).trans
    (congrArg (fun L => L (v (γ t))) (mfderiv_chartAt_eq_tangentCoordChange hsrc'))).trans
      (VectorField.writtenInExtChartAt_extChartAt hsrc).symm)

namespace VectorField

/-- The chart field of a vector field `C^n` at the base point `p` of the chart is `C^n` within the
model range at the chart point of `p`, boundary and corners included. -/
lemma contDiffWithinAt_writtenInExtChartAt {n : WithTop ℕ∞} {p : M}
    (hv : CMDiffAt n (T% v) p) :
    ContDiffWithinAt ℝ n (writtenInExtChartAt I p v) (range I) (extChartAt I p p) := by
  rw [contMDiffAt_iff] at hv
  rw [writtenInExtChartAt_eq_extChartAt_snd]
  exact hv.2.snd

/-- The chart field of a vector field `C^n` at an interior point `p`, the base point of the
chart, is `C^n` at the chart point of `p`, for every `n`: it is the second component of the
tangent bundle chart readout of the section `x ↦ (x, v x)`. -/
lemma contDiffAt_writtenInExtChartAt {n : WithTop ℕ∞} {p : M} (hp : I.IsInteriorPoint p)
    (hv : CMDiffAt n (T% v) p) :
    ContDiffAt ℝ n (writtenInExtChartAt I p v) (extChartAt I p p) :=
  (contDiffWithinAt_writtenInExtChartAt hv).contDiffAt (range_mem_nhds_isInteriorPoint hp)

/-- The chart field of a vector field `C^n` near an interior point `p` is `C^n` near the chart
point of `p`, for every `n : ℕ∞ω`, analytic included: for `n ≠ ∞` from the base point
(`ContDiffAt.eventually`), and for `n = ∞` from the chart readout of the section at each nearby
point, the tangent bundle of a smooth manifold being smooth. -/
lemma eventually_contDiffAt_writtenInExtChartAt {n : ℕ∞ω} [IsManifold I n M] {p : M}
    (hp : I.IsInteriorPoint p) (hv : ∀ᶠ y in 𝓝 p, CMDiffAt n (T% v) y) :
    ∀ᶠ z in 𝓝 (extChartAt I p p), ContDiffAt ℝ n (writtenInExtChartAt I p v) z := by
  rcases eq_or_ne n ∞ with rfl | hn
  · have hint : extChartAt I p p ∈ interior (extChartAt I p).target :=
      I.isInteriorPoint_iff.mp hp
    have hsymm : ∀ᶠ z in 𝓝 (extChartAt I p p),
        ((extChartAt I p).symm z ∈ (chartAt H p).source ∧
          CMDiffAt ∞ (T% v) ((extChartAt I p).symm z)) ∧
        z ∈ interior (extChartAt I p).target := by
      refine Filter.Eventually.and ?_ (isOpen_interior.mem_nhds hint)
      refine (continuousAt_extChartAt_symm p).eventually (p := fun y ↦
        y ∈ (chartAt H p).source ∧ CMDiffAt ∞ (T% v) y) ?_
      rw [(extChartAt I p).left_inv (mem_extChartAt_source p)]
      exact Filter.Eventually.and ((chartAt H p).open_source.mem_nhds (mem_chart_source H p)) hv
    filter_upwards [hsymm] with z ⟨⟨hzs, hzv⟩, hzt⟩
    have hrange : range I ∈ 𝓝 z :=
      mem_of_superset (isOpen_interior.mem_nhds hzt)
        (interior_subset.trans (extChartAt_target_subset_range p))
    have h := (contMDiffAt_iff_of_mem_source (I' := I.tangent)
      (y := (⟨p, v p⟩ : TangentBundle I M)) hzs (by simpa using hzs)).1 hzv
    rw [(extChartAt I p).right_inv (interior_subset hzt)] at h
    rw [writtenInExtChartAt_eq_extChartAt_snd]
    exact (h.2.contDiffAt hrange).snd
  · exact (contDiffAt_writtenInExtChartAt hp hv.self_of_nhds).eventually hn

end VectorField
