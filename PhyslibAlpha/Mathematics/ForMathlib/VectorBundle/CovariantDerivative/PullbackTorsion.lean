/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Pullback
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.LieBracket
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.Related
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.LocalConnectionFormSmooth

/-!
# The torsion identity for pullback connections

Let `∇` be a torsion-free connection on `TM'` and `f : M → M'` a map that is `C²` at `x`.

## i. Overview

The
pullback connection `D = f^* ∇` acts on sections of `f^* TM'`, among them the pushforwards
`df Y : y ↦ T_y f (Y y)` of vector fields on `M`, and satisfies the torsion identity
`D_X (df Y) - D_Y (df X) = df [X, Y]`. No immersion, metric or completeness is assumed.

The proof reads everything in the tangent chart at `f x`. There the readout of `df Y` is the
directional derivative `d φ (Y)` of the chart representative `φ = φ_{f x} ∘ f`, so the flat
derivatives of the chart produce `d φ [X, Y]` by the derivation identity of the Lie bracket
(`VectorField.mvfderiv_mlieBracket`), and the connection form of a torsion-free connection in a
tangent chart is symmetric (`CovariantDerivative.localConnectionForm_comm`), the identity map
being the case `f = id` of the same computation.

* `mfderivAlong`: the differential `T_x f`, valued in the fibre at `x` of `f^* TM'`.

## ii. Key results

* `Bundle.Trivialization.continuousLinearMapAt_trivializationAt_mfderiv`: the readout of a
  pushforward in a tangent chart is a directional derivative of the chart representative.
* `Bundle.Trivialization.mvfderiv_continuousLinearMapAt_mfderiv_sub`: the chart readouts of two
  pushforwards differentiate to the readout of the pushed-forward bracket.
* `Bundle.Trivialization.flatCovariantDerivative_sub`: the flat derivative of a tangent chart is
  torsion-free on its domain.
* `CovariantDerivative.localConnectionForm_comm`: the local connection form of a torsion-free
  connection in a tangent chart is symmetric.
* `CovariantDerivative.pullback_mfderivAlong_sub`: the torsion identity for pullback
  connections, `D_X (df Y) - D_Y (df X) = df [X, Y]`.

## iii. Table of contents

- A. The torsion identity for pullback connections

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Corollary 4.2 (4) (the case of an inclusion).
-/

/-!
## A. The torsion identity for pullback connections
-/

public section

open Bundle FiberBundle Filter Set VectorField
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

section MFDerivAlong

variable (I I')

@[expose] public section

/-- The *differential along a map*: `T_x f`, with values in the fibre at `x` of the pullback
`f^* TM'`. The pushforward `y ↦ mfderivAlong I I' f y (Y y)` of a vector field is then a section
of `f^* TM'`, O'Neill's vector field `df(Y)` on the map `f` (Definition 1.47). -/
noncomputable def mfderivAlong (f : M → M') (x : M) :
    TangentSpace I x →L[ℝ] (f *ᵖ (TangentSpace I' : M' → Type _)) x :=
  mfderiv I I' f x

end

lemma mfderivAlong_apply (f : M → M') (x : M) (v : TangentSpace I x) :
    mfderivAlong I I' f x v = mfderiv I I' f x v :=
  rfl

end MFDerivAlong

namespace Bundle.Trivialization

section Readout

/-- The readout of a pushforward in a tangent chart is the derivative of the chart
representative. -/
lemma continuousLinearMapAt_trivializationAt_mfderiv [IsManifold I' 1 M'] {f : M → M'}
    {p : M'} {y : M} (hy : f y ∈ (chartAt H' p).source) (hf : MDiffAt f y) (v : TangentSpace I y) :
    (trivializationAt E' (TangentSpace I') p).continuousLinearMapAt ℝ (f y)
        (mfderiv I I' f y v) =
      mvfderiv I (extChartAt I' p ∘ f) y v := by
  rw [mvfderiv_comp_apply y (mdifferentiableAt_extChartAt hy) hf v]
  exact (VectorField.mfderiv_extChartAt_apply_eq_trivializationAt hy _).symm

/-- Near a point where `f` is `C¹`, the readout of a pushforward `df Z` in a tangent chart is
the directional derivative of the chart representative of `f`. -/
lemma eventuallyEq_continuousLinearMapAt_mfderiv [IsManifold I 1 M] [IsManifold I' 1 M']
    {f : M → M'} {p : M'} {x : M} (hx : f x ∈ (chartAt H' p).source) (hf : ContMDiffAt I I' 1 f x)
    (Z : Π y, TangentSpace I y) :
    (fun y ↦ (trivializationAt E' (TangentSpace I') p).continuousLinearMapAt ℝ (f y)
        (mfderiv I I' f y (Z y))) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I (extChartAt I' p ∘ f) y (Z y) := by
  filter_upwards [hf.continuousAt.preimage_mem_nhds ((chartAt H' p).open_source.mem_nhds hx),
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp hf] with y hy hfy
  exact continuousLinearMapAt_trivializationAt_mfderiv hy (hfy.mdifferentiableAt one_ne_zero) _

variable [IsManifold I' 2 M']

/-- The chart representative of a map that is `C²` at `x`, in a chart around `f x`, is `C²`
at `x`. -/
lemma contMDiffAt_extChartAt_comp {f : M → M'} {p : M'} {x : M}
    (hx : f x ∈ (chartAt H' p).source) (hf : ContMDiffAt I I' 2 f x) :
    ContMDiffAt I 𝓘(ℝ, E') 2 (extChartAt I' p ∘ f) x :=
  ((contMDiffOn_extChartAt (n := 2)).contMDiffAt
    ((chartAt H' p).open_source.mem_nhds hx)).comp x hf

variable [IsManifold I 1 M]

/-- The chart readout of the pushforward of a differentiable field by a map that is `C²` at `x`
is differentiable at `x`. -/
lemma mdifferentiableAt_continuousLinearMapAt_mfderiv {f : M → M'} {p : M'} {x : M}
    (hx : f x ∈ (chartAt H' p).source) (hf : ContMDiffAt I I' 2 f x)
    {Z : Π y, TangentSpace I y} (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ (trivializationAt E' (TangentSpace I') p).continuousLinearMapAt ℝ (f y)
      (mfderiv I I' f y (Z y))) x :=
  ((contMDiffAt_extChartAt_comp hx hf).mdifferentiableAt_mvfderiv hZ).congr_of_eventuallyEq
    (eventuallyEq_continuousLinearMapAt_mfderiv hx (hf.of_le one_le_two) Z)

/-- The chart readouts of pushforwards obey the bracket identity: read in the tangent chart of
`M'` at `p`, the cross derivatives of `df X` and `df Y` differ by the readout of `df [X, Y]`. -/
lemma mvfderiv_continuousLinearMapAt_mfderiv_sub {f : M → M'} {p : M'} {x : M}
    (hx : f x ∈ (chartAt H' p).source) (hf : ContMDiffAt I I' 2 f x)
    {X Y : Π y, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ (trivializationAt E' (TangentSpace I') p).continuousLinearMapAt ℝ (f y)
        (mfderiv I I' f y (Y y))) x (X x) -
      mvfderiv I (fun y ↦ (trivializationAt E' (TangentSpace I') p).continuousLinearMapAt ℝ (f y)
        (mfderiv I I' f y (X y))) x (Y x) =
      (trivializationAt E' (TangentSpace I') p).continuousLinearMapAt ℝ (f x)
        (mfderiv I I' f x (mlieBracket I X Y x)) := by
  have hev (Z : Π y, TangentSpace I y) :
      mvfderiv I (fun y ↦ (trivializationAt E' (TangentSpace I') p).continuousLinearMapAt ℝ
        (f y) (mfderiv I I' f y (Z y))) x =
        mvfderiv I (fun y ↦ mvfderiv I (extChartAt I' p ∘ f) y (Z y)) x := by
    have h := eventuallyEq_continuousLinearMapAt_mfderiv hx (hf.of_le one_le_two) Z
    unfold mvfderiv
    rw [h.mfderiv_eq, h.self_of_nhds]
    rfl
  rw [hev Y, hev X, ← mvfderiv_mlieBracket (contMDiffAt_extChartAt_comp hx hf) hX hY,
    continuousLinearMapAt_trivializationAt_mfderiv hx (hf.mdifferentiableAt two_ne_zero)]

/-- The flat derivative of a tangent chart is torsion-free on the chart domain:
`D⁰_X Y - D⁰_Y X = [X, Y]`. -/
lemma flatCovariantDerivative_sub {p q : M'}
    (hq : q ∈ (chartAt H' p).source) {X Y : Π y, TangentSpace I' y}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    (trivializationAt E' (TangentSpace I') p).flatCovariantDerivative I' Y q (X q) -
      (trivializationAt E' (TangentSpace I') p).flatCovariantDerivative I' X q (Y q) =
      mlieBracket I' X Y q := by
  have hid (Z : Π y, TangentSpace I' y) :
      (fun y ↦ (trivializationAt E' (TangentSpace I') p).continuousLinearMapAt ℝ y (Z y)) =
        fun y ↦ (trivializationAt E' (TangentSpace I') p).continuousLinearMapAt ℝ (id y)
          (mfderiv I' I' id y (Z y)) := by
    funext y
    rw [mfderiv_id]
    rfl
  have h := mvfderiv_continuousLinearMapAt_mfderiv_sub (f := id) hq contMDiffAt_id hX hY
  rw [← hid, ← hid, mfderiv_id] at h
  simp only [flatCovariantDerivative, ContinuousLinearMap.comp_apply, ← map_sub]
  rw [h]
  exact (trivializationAt E' (TangentSpace I') p).symmL_continuousLinearMapAt (R := ℝ) hq _

/-- The flat derivative of a pulled-back tangent chart satisfies the torsion identity
`D⁰_X (df Y) - D⁰_Y (df X) = df [X, Y]` at every point that `f` maps into the chart domain. -/
lemma flatCovariantDerivative_pullback_mfderivAlong_sub (f : C^1⟮I, M; I', M'⟯) {p : M'}
    {x : M} (hx : f x ∈ (chartAt H' p).source) (hf : ContMDiffAt I I' 2 f x)
    {X Y : Π y, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    ((trivializationAt E' (TangentSpace I') p).pullback f).flatCovariantDerivative I
        (fun y ↦ mfderivAlong I I' f y (Y y)) x (X x) -
      ((trivializationAt E' (TangentSpace I') p).pullback f).flatCovariantDerivative I
        (fun y ↦ mfderivAlong I I' f y (X y)) x (Y x) =
      mfderivAlong I I' f x (mlieBracket I X Y x) := by
  have h := mvfderiv_continuousLinearMapAt_mfderiv_sub hx hf hX hY
  simp only [flatCovariantDerivative, ContinuousLinearMap.comp_apply, ← map_sub]
  rw [pullback_symmL]
  refine (congrArg ((trivializationAt E' (TangentSpace I') p).symmL ℝ (f x)) h).trans ?_
  exact (trivializationAt E' (TangentSpace I') p).symmL_continuousLinearMapAt (R := ℝ) hx _

end Readout

end Bundle.Trivialization

namespace CovariantDerivative

variable [IsManifold I 1 M] [IsManifold I' 2 M'] [FiniteDimensional ℝ E']
  (cov : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))

/-- The local connection form of a torsion-free connection in a tangent chart is symmetric. -/
lemma localConnectionForm_comm (hcov : cov.torsion = 0) {p q : M'}
    (hq : q ∈ (chartAt H' p).source) (v w : TangentSpace I' q) :
    localConnectionForm I' (trivializationAt E' (TangentSpace I') p) cov.isCovariantDerivativeOn
        q v w =
      localConnectionForm I' (trivializationAt E' (TangentSpace I') p) cov.isCovariantDerivativeOn
        q w v := by
  set e := trivializationAt E' (TangentSpace I') p
  have hX := mdifferentiableAt_extend I' E' w
  have hY := mdifferentiableAt_extend I' E' v
  have ht := (cov.torsion_eq_zero_iff.mp hcov) hX hY
  have hflat := Bundle.Trivialization.flatCovariantDerivative_sub (p := p) hq hX hY
  rw [eq_flatCovariantDerivative_add_localConnectionForm e cov.isCovariantDerivativeOn hq hY,
    eq_flatCovariantDerivative_add_localConnectionForm e cov.isCovariantDerivativeOn hq hX]
    at ht
  simp only [add_apply, extend_apply_self] at ht hflat
  rw [← hflat] at ht
  rw [← sub_eq_zero, ← sub_eq_zero.mpr ht]
  abel

/-- A torsion-free connection is symmetric on frame fields at the centre: with `∂_a` the field
constant `a` in the tangent frame at `p`, `∇_b ∂_a = ∇_a ∂_b` at `p`. -/
lemma apply_symmL_trivializationAt_comm (hcov : cov.torsion = 0) (p : M') (a b : E') :
    cov (fun y ↦ (trivializationAt E' (TangentSpace I') p).symmL ℝ y a) p b =
      cov (fun y ↦ (trivializationAt E' (TangentSpace I') p).symmL ℝ y b) p a := by
  have hp := mem_baseSet_trivializationAt E' (TangentSpace I') p
  have h1 := localConnectionForm_symmL I' (trivializationAt E' (TangentSpace I') p)
    cov.isCovariantDerivativeOn hp a
  have h2 := localConnectionForm_symmL I' (trivializationAt E' (TangentSpace I') p)
    cov.isCovariantDerivativeOn hp b
  rw [TangentBundle.symmL_trivializationAt_self] at h1 h2
  rw [← h1, ← h2]
  exact cov.localConnectionForm_comm hcov (mem_chart_source H' p) a b

/-- The torsion identity for pullback connections: for a torsion-free connection `∇` on `TM'`
and `f` of class `C²` at `x`, the pullback connection `D = f^* ∇` satisfies
`D_X (df Y) - D_Y (df X) = df [X, Y]` at `x`. -/
lemma pullback_mfderivAlong_sub (hcov : cov.torsion = 0) (f : C^1⟮I, M; I', M'⟯) {x : M}
    (hf : ContMDiffAt I I' 2 f x) {X Y : Π y, TangentSpace I y}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.pullback f (fun y ↦ mfderivAlong I I' f y (Y y)) x (X x) -
      cov.pullback f (fun y ↦ mfderivAlong I I' f y (X y)) x (Y x) =
      mfderivAlong I I' f x (mlieBracket I X Y x) := by
  have hx : f x ∈ (chartAt H' (f x)).source := mem_chart_source H' (f x)
  have hflat :=
    Bundle.Trivialization.flatCovariantDerivative_pullback_mfderivAlong_sub f hx hf hX hY
  have hΓ := cov.localConnectionForm_comm hcov hx (mfderiv I I' f x (X x))
    (mfderiv I I' f x (Y x))
  have hsplit (Z W : Π y, TangentSpace I y) :
      cov.pullback f (fun y ↦ mfderivAlong I I' f y (Z y)) x (W x) -
        ((trivializationAt E' (TangentSpace I') (f x)).pullback f).flatCovariantDerivative I
          (fun y ↦ mfderivAlong I I' f y (Z y)) x (W x) =
        localConnectionForm I' (trivializationAt E' (TangentSpace I') (f x))
          cov.isCovariantDerivativeOn (f x) (mfderiv I I' f x (Z x)) (mfderiv I I' f x (W x)) := by
    exact sub_eq_iff_eq_add'.2 rfl
  calc _ = (cov.pullback f (fun y ↦ mfderivAlong I I' f y (Y y)) x (X x) -
          ((trivializationAt E' (TangentSpace I') (f x)).pullback f).flatCovariantDerivative I
            (fun y ↦ mfderivAlong I I' f y (Y y)) x (X x)) -
        (cov.pullback f (fun y ↦ mfderivAlong I I' f y (X y)) x (Y x) -
          ((trivializationAt E' (TangentSpace I') (f x)).pullback f).flatCovariantDerivative I
            (fun y ↦ mfderivAlong I I' f y (X y)) x (Y x)) +
        (((trivializationAt E' (TangentSpace I') (f x)).pullback f).flatCovariantDerivative I
            (fun y ↦ mfderivAlong I I' f y (Y y)) x (X x) -
          ((trivializationAt E' (TangentSpace I') (f x)).pullback f).flatCovariantDerivative I
            (fun y ↦ mfderivAlong I I' f y (X y)) x (Y x)) := by abel
    _ = _ := by
      rw [hsplit Y X, hsplit X Y, hflat]
      rw [hΓ]
      abel

end CovariantDerivative
