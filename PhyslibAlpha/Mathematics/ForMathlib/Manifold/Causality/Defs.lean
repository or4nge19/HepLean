/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.UnitInterval
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.IntegralCurve.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Interior
public import PhyslibAlpha.Mathematics.Order.CausalRelation

/-!
# Causality on cone structures: definitions

Causal curves generate the support relation for propagation on a cone manifold.

## i. Overview

A *cone structure* on a manifold assigns to every point a convex cone of tangent vectors that does
not contain `0`: the future causal vectors. The future causal cones of a time orientation of a
Lorentzian metric of any regularity form one (`PseudoRiemannian.TimeOrientation.coneStructure`),
continuous when the metric is (`PseudoRiemannian.TimeOrientation.isContinuous_coneStructure`).
Causality theory is stated once here, for cone structures, with one relation of each kind: nothing
in this file mentions a metric or a sign convention.

Causal curves are locally Lipschitz in charts on any interval, closed, open, half-open or
unbounded, with velocity within the interval in the cone at almost every parameter. A vector is
timelike when it lies in the interior, in the tangent bundle, of the cone bundle (Minguzzi), and
timelike curves are piecewise `C¹` with every one-sided velocity timelike, as in O'Neill. The
relations `J`, `I` and `E` are defined on the manifold, and the type synonym `CausalOrder` carries
`J` as Mathlib's `Preorder`: then `Set.Ici`, `Set.Icc` and `upperClosure` are the causal future of
a point, the causal diamond and the causal future of a set. The theory is in the files that import
this one.

* `Manifold.ConeStructure I M`: a convex cone `C x` of tangent vectors at every point, not
  containing `0`.
* `ConeStructure.IsClosedConeBundle`, `ConeStructure.IsProper`, `ConeStructure.IsContinuous`:
  Minguzzi's regularity hierarchy (Definitions 2.3 and 2.4). The cone bundle with the zero section
  is closed; moreover every point has a timelike vector; moreover the bundle of open cones is
  open.
* `ConeStructure.timelike`: the timelike cones, the fibres of the interior of the cone bundle in
  the tangent bundle.
* `ConeStructure.reverse`, `ConeStructure.Narrower`, `ConeStructure.restrict`: the time-reversed
  cones `-C x`, strictly wider cones, and the restriction to an open subset.
* `ConeStructure.const`: the constant cone structure on a normed space.
* `IsLocallyLipschitzCurveOn I γ s`: near every parameter of `s`, `γ` is Lipschitz in the chart at
  its value.
* `IsFutureInextendibleIn D γ s`, `IsPastInextendibleIn D γ s`: `γ` has no limit in `D` at the top,
  resp. bottom, of `s`, through Mathlib's `atTop` and `atBot` on the parameter subtype.
* `IsPiecewiseConeCurveOn I n S γ s`: piecewise `C^n` on every compact subinterval of `s`, with
  every one-sided velocity in `S`.
* `ConeStructure.IsCausalCurveOn`, `ConeStructure.IsTimelikeCurveOn`, `ConeStructure.IsCausalPath`:
  future-directed causal and timelike curves, and causal paths on `[0, 1]`.
* `ConeStructure.CausalPrec`, `ConeStructure.CausalLE`, `ConeStructure.ChronoLT`,
  `ConeStructure.Horismos`: O'Neill's `p < q`, the relations `J` (`p ≤ q`), `I` (`p ≪ q`) and
  `E = J \ I`.
* `ConeStructure.causalFuture`, `causalPast`, `chronoFuture`, `chronoPast`, `horismosFuture`,
  `diamond`: `J±(A)`, `I±(A)`, `E⁺(A)` and `J(p, q)`.
* `ConeStructure.IsAchronal`: no two points of the set are chronologically related.
* `ConeStructure.IsCausallyPlain`: no causal bubbles; the end of every causal curve lies in the
  closure of the chronological future of its start, and dually (Minguzzi). It is the hypothesis of
  push-up.
* `ConeStructure.CausalOrder`: `M` with `J` as Mathlib's `Preorder`, through `toCausalOrder` and
  `ofCausalOrder`.
* `ConeStructure.IsStronglyCausalAt`, `ConeStructure.IsStronglyCausalOn`: O'Neill's strong
  causality (Definition 14.11), at a point and on a set.
* The causal ladder (Minguzzi 2019, Definition 2.23): `ConeStructure.IsChronological`,
  `IsCausal` (O'Neill, p. 407); `IsFutureDistinguishing`, `IsPastDistinguishing` and
  `IsDistinguishing`, by distinguishing neighbourhoods (Definition 2.16, in O'Neill's form, the
  form of `IsStronglyCausalAt`); `IsReflective`, the
  closure of `J` is `D_f = D_p` (Definition 2.15); `IsCausallyContinuous`, distinguishing and
  reflective; `IsStablyCausal`, a strictly wider continuous cone structure is causal (Definition
  2.13); `IsCausallySimple`, causal with `J` closed; `IsGloballyHyperbolic`, causal with compact
  causal emeralds `J⁺(K₁) ∩ J⁻(K₂)` (Definition 2.20 (β)); and O'Neill's
  `IsGloballyHyperbolicOn X` (Definition 14.20).

**Implementation notes**

Timelike vectors are the fibres of the interior of the cone bundle in `TM`, not the interiors of
the cones: the former set is open in `TM` by definition, so `≪` is open for every cone structure
(`ConeStructure.isOpen_chronoLT`), and the two agree exactly when the open cones form an open set
(`ConeStructure.timelike_cone_eq_interior`), for instance for continuous cone structures. A cone
that degenerates along a line has open cones nearby whose vectors are not timelike
(`Counterexample.ChronoOpen`).

`CausalLE` is the reflexive transitive closure of `CausalPrec`, so the `Preorder` on the causal
order holds by Mathlib's `Relation.ReflTransGen`. O'Neill's definition, `p = q ∨ p < q`, is the
theorem `ConeStructure.causalLE_iff`, which concatenates causal curves.

`IsCausallyPlain` is Minguzzi's absence of causal bubbles. When `≪` is open and every point is a
limit of its chronological future and past, it is equivalent to push-up
(`ConeStructure.isCausallyPlain_iff_trans`; Minguzzi, Theorem 2.8, for proper cone structures).
It is stated with O'Neill's
`<` rather than `J`, so that a boundary point with empty chronological past, such as a point of
`t = 0` in the half-plane `t ≥ 0` of Minkowski space, is not a bubble of itself. Chruściel–Grant
state the absence of bubbles as `∂I^±(p, U) = ∂J^±(p, U)` on cylindrical neighbourhoods of a
continuous metric, where both frontiers are Lipschitz graphs. Here plainness from short curves is
`ConeStructure.isCausallyPlain_iff_forall_nhds`, plainness from an open cover is
`ConeStructure.isCausallyPlain_of_forall_restrict`, and Lipschitz metrics are plain
(`PseudoRiemannian.TimeOrientation.isCausallyPlain_coneStructure_of_locallyLipschitz`).

## ii. Key results

* `ConeStructure`
* `with`
* `IsStablyCausal`
* `IsGloballyHyperbolicOn`

* `Manifold.ConeStructure.toCausalRelation` gives the causal relation used in support bounds.

## iii. Table of contents

- A. Cone fields and admissible curves

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983):
  Chapter 5, p. 146 (piecewise timelike curves do not switch cones at a break); Chapter 14, p. 402
  (the causality relations and the intrinsic causality of open subsets).
* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) 1930001, arXiv:1709.06494 (cone structures and their regularity, Definitions 2.2–2.4,
  pp. 11–15; causal bubbles, Theorem 2.8, pp. 24–25; the ladder, Definitions 2.13, p. 40, 2.15,
  p. 41, 2.16, p. 42, 2.20, p. 48, and 2.23, p. 57).
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019) 3, cited as
  Minguzzi 2019b (future distinguishing neighbourhoods, Theorem 4.44, p. 121).
* P. T. Chruściel, J. D. E. Grant, *On Lorentzian causality with continuous metrics*, Classical
  Quantum Gravity 29 (2012), arXiv:1111.0400 (locally Lipschitz causal curves; causal plainness,
  Definition 1.16, p. 15).
-/

/-!
## A. Cone fields and admissible curves
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A *cone structure*: at every point a convex cone of (future-directed causal) tangent vectors not
containing `0`. -/
@[ext]
structure ConeStructure where
  /-- The future causal cone at `x`. -/
  cone : ∀ x : M, ConvexCone ℝ (TangentSpace I x)
  /-- Causal vectors are nonzero, so causal curves cannot pause. -/
  blunt : ∀ x : M, (cone x).Blunt

variable {I M}

namespace ConeStructure

variable (C : ConeStructure I M)

/-- The cone bundle: the tangent vectors that lie in the cone at their base point. -/
def totalSet : Set (TangentBundle I M) := {v | v.2 ∈ C.cone v.1}

/-- The bundle of open cones: the tangent vectors in the interior of the cone at their base
point. -/
def interiorTotalSet : Set (TangentBundle I M) :=
  {v | v.2 ∈ interior (C.cone v.1 : Set (TangentSpace I v.1))}

section Regularity

variable [IsManifold I 1 M]

/-- A *closed* cone structure (Minguzzi, Definition 2.3): the cone bundle together with the zero
section is closed in the tangent bundle (upper semicontinuity of the cones). -/
def IsClosedConeBundle : Prop := IsClosed (C.totalSet ∪ {v : TangentBundle I M | v.2 = 0})

/-- The *timelike cone structure* of `C`: at `x`, the vectors `v` such that `(x, v)` is interior,
in the tangent bundle, to the cone bundle (Minguzzi, Definition 2.4 and p. 18). Its cones lie in
the open cones of `C`, and are those open cones when `C.interiorTotalSet` is open. -/
def timelike : ConeStructure I M where
  cone x :=
    { carrier := {v | (⟨x, v⟩ : TangentBundle I M) ∈ interior C.totalSet}
      smul_mem' := fun _ hc _ hv ↦ Bundle.mk_smul_mem_interior hc.ne'
        (fun _ _ h ↦ (C.cone _).smul_mem hc h) hv
      add_mem' := fun _ hv _ hw ↦ Bundle.mk_add_mem_interior (R := ℝ)
        (fun _ _ _ h h' ↦ (C.cone _).add_mem h h') hv hw }
  blunt x h := C.blunt x (interior_subset (s := C.totalSet) h)

/-- A *proper* cone structure (Minguzzi, Definition 2.4): closed, with a timelike vector at every
point. Closedness and bluntness already make the closures of the cones salient
(`ConeStructure.IsClosedConeBundle.salient_closure`). -/
structure IsProper : Prop where
  isClosedConeBundle : C.IsClosedConeBundle
  nonempty_timelike : ∀ x, (C.timelike.cone x : Set (TangentSpace I x)).Nonempty

/-- A *continuous* cone structure: proper, and the bundle of open cones is open (lower
semicontinuity). Its timelike cones are then the open cones
(`ConeStructure.timelike_cone_eq_interior`). -/
structure IsContinuous : Prop extends C.IsProper where
  isOpen_interiorTotalSet : IsOpen C.interiorTotalSet

/-- `C'` has strictly wider cones than `C`: every causal vector of `C` is timelike for `C'`
(Minguzzi's `C < C'`). For a continuous `C'` this is `C x ⊆ interior (C' x)`
(`ConeStructure.narrower_iff_of_isOpen`). -/
def Narrower (C' : ConeStructure I M) : Prop :=
  ∀ x, (C.cone x : Set (TangentSpace I x)) ⊆ C'.timelike.cone x

end Regularity

/-- The time-reversed cone structure: the cone at `x` is `-C x`. -/
def reverse : ConeStructure I M where
  cone x := (C.cone x).comap (-LinearMap.id)
  blunt x h := C.blunt x (by rw [ConvexCone.mem_comap, map_zero] at h; exact h)

/-- The restriction of a cone structure to an open subset, a manifold in its own right. -/
def restrict (U : TopologicalSpace.Opens M) : ConeStructure I U where
  cone x := C.cone x
  blunt x := C.blunt x

end ConeStructure

/-- The constant cone structure on a normed space: the cone `K` at every point. Its restrictions to
open subsets are the constant cone structures there. -/
def ConeStructure.const (K : ConvexCone ℝ E) (hK : K.Blunt) : ConeStructure 𝓘(ℝ, E) E where
  cone _ := K
  blunt _ := hK

end Manifold

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- `γ` is *locally Lipschitz on* the parameter set `s`: near every parameter of `s` it stays in the
chart at its value and is Lipschitz there in that chart. For a curve in a normed space it is
Mathlib's `LocallyLipschitzOn`. -/
def IsLocallyLipschitzCurveOn (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∃ U ∈ 𝓝[s] t, ∃ K : NNReal,
    MapsTo γ U (extChartAt I (γ t)).source ∧ LipschitzOnWith K (extChartAt I (γ t) ∘ γ) U

/-- `γ` is *future inextendible in `D`* on `s`: it has no limit in `D` at the top of `s`. A curve
with a last parameter `b` and `γ b ∈ D` is not, and neither is a curve on the empty set. -/
def IsFutureInextendibleIn (D : Set M) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ p ∈ D, ¬ Tendsto (fun t : s ↦ γ t) atTop (𝓝 p)

/-- `γ` is *past inextendible in `D`* on `s`: it has no limit in `D` at the bottom of `s`. -/
def IsPastInextendibleIn (D : Set M) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ p ∈ D, ¬ Tendsto (fun t : s ↦ γ t) atBot (𝓝 p)

/-- `γ` is *future inextendible* on `s`: it has no future endpoint (O'Neill, Ch. 14). -/
abbrev IsFutureInextendibleOn (γ : ℝ → M) (s : Set ℝ) : Prop := IsFutureInextendibleIn univ γ s

/-- `γ` is *past inextendible* on `s`: it has no past endpoint. -/
abbrev IsPastInextendibleOn (γ : ℝ → M) (s : Set ℝ) : Prop := IsPastInextendibleIn univ γ s

variable (I) in
/-- `γ` is *piecewise `C^n` on `s` with one-sided velocities in `S`*: it is piecewise `C^n` on every
compact subinterval of `s`, and on every closed subinterval where it is `C^n` its velocity within
that subinterval lies in `S`. At a break both one-sided velocities therefore lie in `S`. -/
structure IsPiecewiseConeCurveOn (n : ℕ∞ω) (S : ∀ x : M, Set (TangentSpace I x)) (γ : ℝ → M)
    (s : Set ℝ) : Prop where
  ordConnected : s.OrdConnected
  isPiecewiseContMDiffOn : ∀ a b, Icc a b ⊆ s → IsPiecewiseContMDiffOn I n γ a b
  velocityWithin_mem : ∀ c d, c < d → Icc c d ⊆ s → ContMDiffOn 𝓘(ℝ) I n γ (Icc c d) →
    ∀ t ∈ Icc c d, (velocityWithin I γ (Icc c d) t).2 ∈ S (γ t)

namespace Manifold.ConeStructure

variable (C : ConeStructure I M)

/-- A *future-directed causal curve* on the interval `s` (closed, open, half-open or unbounded):
locally Lipschitz, with velocity within `s` in the cone at almost every parameter. One class serves
segments and inextendible curves. -/
structure IsCausalCurveOn (γ : ℝ → M) (s : Set ℝ) : Prop where
  ordConnected : s.OrdConnected
  isLocallyLipschitzCurveOn : IsLocallyLipschitzCurveOn I γ s
  ae_mem_cone : ∀ᵐ t ∂(volume.restrict s),
    MDifferentiableWithinAt 𝓘(ℝ) I γ s t ∧ (velocityWithin I γ s t).2 ∈ C.cone (γ t)

/-- A *causal path*: a continuous map on `[0, 1]` whose extension to `ℝ` is a causal curve on
`[0, 1]`. -/
def IsCausalPath (c : C(unitInterval, M)) : Prop :=
  C.IsCausalCurveOn (IccExtend (zero_le_one' ℝ) c) (Icc 0 1)

/-- O'Neill's `p < q` (Ch. 14, p. 402): a future causal curve runs from `p` to `q`. A causal loop
gives `p < p`, so this is not the strict order of the causal preorder. -/
def CausalPrec (p q : M) : Prop :=
  ∃ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q

/-- The causal relation `J`, `p ≤ q`: the preorder generated by future causal curves. It is
O'Neill's `p = q ∨ p < q` by `causalLE_iff`. -/
def CausalLE (p q : M) : Prop := Relation.ReflTransGen C.CausalPrec p q

/-- The causal support relation generated by future-directed causal curves.
This also gives the support relation for field propagation on a cone manifold.
Closedness of the relation and compactness of diamonds are separate hypotheses. -/
def toCausalRelation : CausalRelation M where
  Precedes := C.CausalLE
  refl _ := Relation.ReflTransGen.refl
  trans := Relation.ReflTransGen.trans

/-- The causal future `J⁺(A)`. -/
def causalFuture (A : Set M) : Set M := C.toCausalRelation.causalFuture A

/-- The causal past `J⁻(A)`. -/
def causalPast (A : Set M) : Set M := C.toCausalRelation.causalPast A

/-- The causal diamond `J(p, q) = J⁺(p) ∩ J⁻(q)`. -/
def diamond (p q : M) : Set M := C.causalFuture {p} ∩ C.causalPast {q}

/-- The causal order: `M` with `J` as Mathlib's `≤`. Its `Set.Ici`, `Set.Icc` and `upperClosure`
are `J⁺(p)`, `J(p, q)` and `J⁺(A)`. -/
def CausalOrder (_C : ConeStructure I M) : Type _ := M

/-- The identification of `M` with its causal order. -/
def toCausalOrder : M ≃ C.CausalOrder := Equiv.refl M

/-- The identification of the causal order with `M`. -/
def ofCausalOrder : C.CausalOrder ≃ M := Equiv.refl M

instance instTopologicalSpaceCausalOrder : TopologicalSpace C.CausalOrder :=
  inferInstanceAs (TopologicalSpace M)

instance instPreorderCausalOrder : Preorder C.CausalOrder where
  le p q := C.CausalLE (C.ofCausalOrder p) (C.ofCausalOrder q)
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

section Timelike

variable [IsManifold I 1 M]

/-- A *future-directed timelike curve* on `s`: piecewise `C¹`, with every one-sided velocity
timelike, in the cones of `C.timelike` (O'Neill, Ch. 5, p. 146: no switch of cone at a break). -/
def IsTimelikeCurveOn (γ : ℝ → M) (s : Set ℝ) : Prop :=
  IsPiecewiseConeCurveOn I 1 (fun x ↦ (C.timelike.cone x : Set (TangentSpace I x))) γ s

/-- The chronological relation `I`, `p ≪ q`: a future timelike curve runs from `p` to `q`. -/
def ChronoLT (p q : M) : Prop :=
  ∃ γ : ℝ → M, C.IsTimelikeCurveOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q

/-- The horismos `E = J \ I`. -/
def Horismos (p q : M) : Prop := C.CausalLE p q ∧ ¬ C.ChronoLT p q

/-- The chronological future `I⁺(A)`. -/
def chronoFuture (A : Set M) : Set M := {q | ∃ p ∈ A, C.ChronoLT p q}

/-- The chronological past `I⁻(A)`. -/
def chronoPast (A : Set M) : Set M := {p | ∃ q ∈ A, C.ChronoLT p q}

/-- The future horismos `E⁺(A) = J⁺(A) \ I⁺(A)` (O'Neill, text before Def. 14.59). -/
def horismosFuture (A : Set M) : Set M := C.causalFuture A \ C.chronoFuture A

/-- `A` is *achronal*: no two of its points are chronologically related (O'Neill, p. 413). -/
def IsAchronal (A : Set M) : Prop := ∀ p ∈ A, ∀ q ∈ A, ¬ C.ChronoLT p q

/-- A cone structure is *causally plain*, or has no causal bubbles (Minguzzi), if the end of every
causal curve is a limit of the chronological future of its start and its start a limit of the
chronological past of its end: `p < q` puts `q` in the closure of `I⁺(p)` and `p` in the closure
of `I⁻(q)`. This is a condition on endpoints; that the causal curves themselves are limits of
timelike curves is a stronger statement, not assumed. -/
structure IsCausallyPlain : Prop where
  /-- The end of a causal curve is a limit of the chronological future of its start. -/
  mem_closure_chronoFuture ⦃p q : M⦄ : C.CausalPrec p q → q ∈ closure (C.chronoFuture {p})
  /-- The start of a causal curve is a limit of the chronological past of its end. -/
  mem_closure_chronoPast ⦃p q : M⦄ : C.CausalPrec p q → p ∈ closure (C.chronoPast {q})

end Timelike

end Manifold.ConeStructure

end Curves

section StrongCausality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold.ConeStructure

variable (C : ConeStructure I M)

/-- *Strong causality at `p`* (O'Neill, Definition 14.11): every neighbourhood `U` of `p` contains
a neighbourhood `V` of `p` such that every causal curve on `[0, 1]` with both endpoints in `V`
stays in `U`. -/
def IsStronglyCausalAt (p : M) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) →
    γ 0 ∈ V → γ 1 ∈ V → MapsTo γ (Icc 0 1) U

/-- *Strong causality on a set* `K`: strong causality at every point of `K`. -/
def IsStronglyCausalOn (K : Set M) : Prop := ∀ p ∈ K, C.IsStronglyCausalAt p

end Manifold.ConeStructure

end StrongCausality

section Ladder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold.ConeStructure

variable (C : ConeStructure I M)

/-- A cone structure is *causal* (O'Neill, p. 407) if there is no closed causal curve. -/
def IsCausal : Prop := ∀ p, ¬ C.CausalPrec p p

/-- A cone structure is *future distinguishing* (Minguzzi 2019, Definition 2.16, future half;
Minguzzi 2019b, Theorem 4.44 (iii)) if every neighbourhood `U` of a point `p` contains a
neighbourhood `V` of `p` such that a causal curve from `p` ending in `V` stays in `U`. This is
the form of `IsStronglyCausalAt` (O'Neill, Definition 14.11); Minguzzi's open `V` met by each such
curve in a connected set gives it. -/
def IsFutureDistinguishing : Prop :=
  ∀ p, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) →
    γ 0 = p → γ 1 ∈ V → MapsTo γ (Icc 0 1) U

/-- A cone structure is *past distinguishing* if every neighbourhood `U` of a point `p` contains a
neighbourhood `V` of `p` such that a causal curve from `V` ending at `p` stays in `U`. -/
def IsPastDistinguishing : Prop :=
  ∀ p, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) →
    γ 0 ∈ V → γ 1 = p → MapsTo γ (Icc 0 1) U

/-- A cone structure is *distinguishing* (Minguzzi 2019, Definition 2.16, in O'Neill's form) if
it is future and past distinguishing: every neighbourhood of `p` contains one whose causal curves
through `p` with ends in it do not leave the first (`ConeStructure.isDistinguishing_iff`). -/
structure IsDistinguishing : Prop where
  /-- Causal curves from `p` returning near `p` stay near `p`. -/
  isFutureDistinguishing : C.IsFutureDistinguishing
  /-- Causal curves to `p` starting near `p` stay near `p`. -/
  isPastDistinguishing : C.IsPastDistinguishing

/-- A cone structure is *reflective* (Minguzzi 2019, Definition 2.15) if the closure of `J` is
`D_f = {(p, q) | q ∈ closure J⁺(p)}` and `D_p = {(p, q) | p ∈ closure J⁻(q)}`. Both lie in the
closure of `J`, so only the reverse inclusions are asked (`ConeStructure.isReflective_iff`). -/
structure IsReflective : Prop where
  /-- The closure of `J` lies in `D_f`. -/
  mem_closure_causalFuture ⦃p q : M⦄ :
    (p, q) ∈ closure {x : M × M | C.CausalLE x.1 x.2} → q ∈ closure (C.causalFuture {p})
  /-- The closure of `J` lies in `D_p`. -/
  mem_closure_causalPast ⦃p q : M⦄ :
    (p, q) ∈ closure {x : M × M | C.CausalLE x.1 x.2} → p ∈ closure (C.causalPast {q})

/-- A cone structure is *causally continuous* (Minguzzi 2019, Definition 2.23) if it is
distinguishing and reflective. -/
structure IsCausallyContinuous : Prop extends C.IsDistinguishing where
  /-- The closure of `J` is `D_f = D_p`. -/
  isReflective : C.IsReflective

/-- A cone structure is *causally simple* (Minguzzi 2019, Definition 2.23) if it is causal and `J`
is closed: the causal order has Mathlib's `OrderClosedTopology`. -/
structure IsCausallySimple : Prop where
  /-- There is no closed causal curve. -/
  isCausal : C.IsCausal
  /-- `J` is closed. -/
  orderClosedTopology : OrderClosedTopology C.CausalOrder

/-- A cone structure is *globally hyperbolic* (Minguzzi 2019, Definition 2.20 (β)) if it is causal
and its causal emeralds `J⁺(K₁) ∩ J⁻(K₂)`, `K₁` and `K₂` compact, are compact. Compact diamonds
`J(p, q)` characterize it under chronological accessibility
(`ConeStructure.isGloballyHyperbolic_iff_compactIccSpace`), not for every cone structure. -/
structure IsGloballyHyperbolic : Prop where
  /-- There is no closed causal curve. -/
  isCausal : C.IsCausal
  /-- The causal emeralds are compact. -/
  isCompact_causalFuture_inter_causalPast ⦃K₁ K₂ : Set M⦄ :
    IsCompact K₁ → IsCompact K₂ → IsCompact (C.causalFuture K₁ ∩ C.causalPast K₂)

/-- Global hyperbolicity adds causality to the compactness condition of Green theory. -/
lemma isGloballyHyperbolic_iff_hasCompactCausalDiamonds :
    C.IsGloballyHyperbolic ↔ C.IsCausal ∧ C.toCausalRelation.HasCompactCausalDiamonds :=
  ⟨fun h ↦ ⟨h.isCausal, fun _ _ hK hL ↦ h.isCompact_causalFuture_inter_causalPast hK hL⟩,
    fun h ↦ ⟨h.1, fun _ _ hK hL ↦ h.2 _ _ hK hL⟩⟩

section Definitions

variable [IsManifold I 1 M]

/-- A cone structure is *chronological* (O'Neill, p. 407) if there is no closed timelike curve. -/
def IsChronological : Prop := ∀ p, ¬ C.ChronoLT p p

/-- A cone structure is *stably causal* (Minguzzi 2019, Definition 2.13) if a continuous cone
structure with strictly wider cones is causal. -/
def IsStablyCausal : Prop :=
  ∃ C' : ConeStructure I M, C.Narrower C' ∧ C'.IsContinuous ∧ C'.IsCausal

end Definitions

/-- A subset `X` is *globally hyperbolic* (O'Neill, Definition 14.20) if strong causality holds on
`X` and the diamond of any two points `p < q` of `X` is compact and contained in `X`. -/
structure IsGloballyHyperbolicOn (X : Set M) : Prop where
  /-- Strong causality holds on `X`. -/
  isStronglyCausalOn : C.IsStronglyCausalOn X
  /-- The diamonds of points `p < q` of `X` are compact. -/
  isCompact_diamond : ∀ p ∈ X, ∀ q ∈ X, C.CausalPrec p q → IsCompact (C.diamond p q)
  /-- The diamonds of points `p < q` of `X` lie in `X`. -/
  diamond_subset : ∀ p ∈ X, ∀ q ∈ X, C.CausalPrec p q → C.diamond p q ⊆ X

end Manifold.ConeStructure

end Ladder
