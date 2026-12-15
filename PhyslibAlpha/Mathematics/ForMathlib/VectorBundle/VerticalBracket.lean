/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Lie.Subalgebra
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Vertical
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.Related
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.LieAlgebra
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The vertical fields of a vector bundle form a Lie subalgebra

Vertical vector fields on the total space of a vector bundle `E` are the fields with values in the
kernel of the tangent map of the projection, that is the fields related to `0` by the projection.

## i. Overview

Related fields have related brackets, so the bracket of two vertical fields is vertical, and the
identification `Bundle.verticalSection` of vertical fields with sections of the pullback `π *ᵖ E`
carries a bracket on those sections: the *vertical bracket*. In a linear trivialization `e` it is
the bracket of the fibre coefficients, $D_f \Psi_e[\Phi_e] - D_f \Phi_e[\Psi_e]$, with derivatives
in the fibre variable at a fixed base point, as for the characteristic of the bracket of
evolutionary vector fields. The vertical bracket of two `C^n` sections is `C^m` for `m + 1 ≤ n`,
on a `C¹` bundle over a `C¹` base, and at a regularity closed under the bracket the vertical
sections form a Lie algebra, embedded in the Lie algebra of vector fields on the total space.

* `Bundle.verticalOfLe`: a `C^n` section of `π *ᵖ E` read as a `C^m` section, for `m ≤ n`.
* `Bundle.verticalBracket`: the vertical bracket of two sections of `π *ᵖ E`.
* `Bundle.verticalSectionLieHom`: `Bundle.verticalSection` as a morphism of Lie algebras.
* `Bundle.verticalLieSubalgebra`: the Lie subalgebra of vertical vector fields.

**Implementation notes**

The bracket at `p` is read in the chart of the total space at `p` itself
(`VectorField.mlieBracket_eq_lieBracketWithin_extChartAt`), where only the `C¹` charts of the total
space enter, and it is carried to any linear trivialization by the coordinate change of `E` at the
single base point of `p` (`Bundle.Trivialization.fderiv_fibre_eq_coordChangeL`), which is linear.
So the regularity of the bracket does not ask the total space to be of class `minSmoothness 𝕜 2`,
as `VectorField.contMDiffAt_mlieBracket` does.

## ii. Key results

* `Bundle.mfderiv_proj_mlieBracket_verticalSection`: the bracket of two vertical fields is
  vertical.
* `Bundle.trivialization_verticalBracket_snd`: the vertical bracket in a linear trivialization.
* `Bundle.contMDiffAt_mlieBracket_verticalSection`: the bracket of two `C^n` vertical fields is
  `C^m` for `m + 1 ≤ n`.
* `Bundle.verticalSection_verticalBracket`: `Bundle.verticalSection` carries the vertical bracket
  to the bracket of vector fields.
* `Bundle.coe_verticalLieSubalgebra`: the vertical Lie subalgebra is the set of `C^n` vector
  fields with values in the kernel of the tangent map of the projection.

## iii. Table of contents

- A. Coordinate changes of fibre coefficients
- B. Charts of the total space and readouts of vertical fields
- C. Lowering the class of a section of `π *ᵖ E`
- D. The vertical bracket
- E. The Lie algebra of vertical fields

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques*, 8.5.6.
* D. J. Saunders, *The Geometry of Jet Bundles*, Lemma 3.2.4.
* P. J. Olver, *Applications of Lie Groups to Differential Equations*, Proposition 5.15.
-/

@[expose] public section

noncomputable section

open Bundle Set Filter VectorField
open scoped Manifold Topology ContDiff

variable {𝕜 : Type*} {B : Type*} {F : Type*} {E : B → Type*}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

namespace Bundle

/-!
## A. Coordinate changes of fibre coefficients
-/

namespace Trivialization

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E] in
/-- The inverse of `e'` after the coordinate change from `e` to `e'` is the inverse of `e`. -/
lemma symm_apply_coordChangeL (e e' : Trivialization F (π F E)) [e.IsLinear 𝕜]
    [e'.IsLinear 𝕜] {b : B} (hb : b ∈ e.baseSet ∩ e'.baseSet) (y : F) :
    e'.symm b (e.coordChangeL 𝕜 e' b y) = e.symm b y := by
  rw [Trivialization.coordChangeL_apply e e' hb, e'.symm_apply_apply_mk hb.2]

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E] in
/-- The fibre coordinate of a vector in `e'` is the coordinate change of its coordinate in `e`. -/
lemma snd_apply_mk_eq_coordChangeL (e e' : Trivialization F (π F E)) [e.IsLinear 𝕜]
    [e'.IsLinear 𝕜] {b : B} (hb : b ∈ e.baseSet ∩ e'.baseSet) (v : E b) :
    (e' ⟨b, v⟩).2 = e.coordChangeL 𝕜 e' b (e ⟨b, v⟩).2 := by
  rw [Trivialization.coordChangeL_apply e e' hb, e.symm_apply_apply_mk hb.1]

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E] in
/-- The coefficient `f ↦ (e' ⟨b, Θ ⟨b, e'.symm b f⟩⟩).2` of a map `Θ` into the fibres, read in
`e'`, is its coefficient in `e` conjugated by the coordinate change from `e` to `e'` at `b`. -/
lemma snd_apply_fibre_eq_coordChangeL (e e' : Trivialization F (π F E)) [e.IsLinear 𝕜]
    [e'.IsLinear 𝕜] {b : B} (hb : b ∈ e.baseSet ∩ e'.baseSet)
    (Θ : ∀ p : TotalSpace F E, E p.proj) :
    (fun f => (e' ⟨b, Θ ⟨b, e'.symm b f⟩⟩).2) =
      e.coordChangeL 𝕜 e' b ∘ (fun f => (e ⟨b, Θ ⟨b, e.symm b f⟩⟩).2) ∘
        (e.coordChangeL 𝕜 e' b).symm := by
  funext f
  simp only [Function.comp_apply]
  rw [snd_apply_mk_eq_coordChangeL (𝕜 := 𝕜) e e' hb, ← symm_apply_coordChangeL (𝕜 := 𝕜) e e' hb,
    ContinuousLinearEquiv.apply_symm_apply]

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E] in
/-- The derivative in the fibre variable of the coefficient of `Θ`, in the direction of the
coefficient of `Φ`, read in `e'`, is the image under the coordinate change from `e` to `e'` of the
same expression read in `e`: the coordinate change at the single base point `p.proj` is linear.
-/
lemma fderiv_fibre_eq_coordChangeL (e e' : Trivialization F (π F E)) [e.IsLinear 𝕜]
    [e'.IsLinear 𝕜] {p : TotalSpace F E} (hp : p.proj ∈ e.baseSet ∩ e'.baseSet)
    (Θ Φ : ∀ p : TotalSpace F E, E p.proj) :
    fderiv 𝕜 (fun f => (e' ⟨p.proj, Θ ⟨p.proj, e'.symm p.proj f⟩⟩).2) (e' p).2
        (e' ⟨p.proj, Φ p⟩).2 =
      e.coordChangeL 𝕜 e' p.proj
        (fderiv 𝕜 (fun f => (e ⟨p.proj, Θ ⟨p.proj, e.symm p.proj f⟩⟩).2) (e p).2
          (e ⟨p.proj, Φ p⟩).2) := by
  have hpt : (e' p).2 = e.coordChangeL 𝕜 e' p.proj (e p).2 :=
    snd_apply_mk_eq_coordChangeL (𝕜 := 𝕜) e e' hp p.2
  rw [snd_apply_fibre_eq_coordChangeL (𝕜 := 𝕜) e e' hp Θ,
    (e.coordChangeL 𝕜 e' p.proj).comp_fderiv, (e.coordChangeL 𝕜 e' p.proj).symm.comp_right_fderiv,
    hpt, snd_apply_mk_eq_coordChangeL (𝕜 := 𝕜) e e' hp (Φ p)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

end Trivialization

/-!
## B. Charts of the total space and readouts of vertical fields
-/

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
/-- The inverse of the extended chart of the total space, at a pair whose base part lies over
the base set of the trivialization: the point over the inverse base chart with the given fibre
coordinate. -/
lemma extChartAt_totalSpace_symm_apply (p₀ : TotalSpace F E) {c : EB}
    (hc : (extChartAt IB p₀.proj).symm c ∈ (trivializationAt F E p₀.proj).baseSet) (f : F) :
    (extChartAt (IB.prod 𝓘(𝕜, F)) p₀).symm (c, f) =
      ⟨(extChartAt IB p₀.proj).symm c,
        (trivializationAt F E p₀.proj).symm ((extChartAt IB p₀.proj).symm c) f⟩ := by
  rw [FiberBundle.extChartAt, PartialEquiv.trans_symm_eq_symm_trans_symm,
    (trivializationAt F E p₀.proj).mk_symm hc f]
  rfl

omit [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
/-- A point lies in the chart domain of `p₀` iff it lies over the base set of the trivialization
at `p₀.proj` and over the chart domain of `p₀.proj`. -/
lemma mem_chartAt_totalSpace_source_iff (p₀ : TotalSpace F E) {p : TotalSpace F E} :
    p ∈ (chartAt (ModelProd HB F) p₀).source ↔
      p.proj ∈ (trivializationAt F E p₀.proj).baseSet ∩ (chartAt HB p₀.proj).source := by
  rw [FiberBundle.chartedSpace_chartAt, OpenPartialHomeomorph.trans_source]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hb := (trivializationAt F E p₀.proj).mem_source.1 h₁
    have h₂' : (trivializationAt F E p₀.proj p).1 ∈ (chartAt HB p₀.proj).source ∧
        (trivializationAt F E p₀.proj p).2 ∈ (univ : Set F) := h₂
    rw [(trivializationAt F E p₀.proj).coe_fst' hb] at h₂'
    exact ⟨hb, h₂'.1⟩
  · intro hp
    refine ⟨(trivializationAt F E p₀.proj).mem_source.2 hp.1, ?_⟩
    show (trivializationAt F E p₀.proj p).1 ∈ (chartAt HB p₀.proj).source ∧
      (trivializationAt F E p₀.proj p).2 ∈ (univ : Set F)
    rw [(trivializationAt F E p₀.proj).coe_fst' hp.1]
    exact ⟨hp.2, mem_univ _⟩

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
/-- Read in the chart of the total space at `p₀`, a fibre coefficient in the trivialization at
`p₀.proj` is, at the chart point of `(y, f)`, the coefficient at the point over `y` with fibre
coordinate `f`. -/
lemma trivializationAt_snd_comp_extChartAt_symm (Θ : ∀ p : TotalSpace F E, E p.proj)
    (p₀ : TotalSpace F E) {y : B}
    (hy : y ∈ (trivializationAt F E p₀.proj).baseSet ∩ (chartAt HB p₀.proj).source) (f : F) :
    ((fun q : TotalSpace F E => (trivializationAt F E p₀.proj ⟨q.proj, Θ q⟩).2) ∘
        (extChartAt (IB.prod 𝓘(𝕜, F)) p₀).symm) (extChartAt IB p₀.proj y, f) =
      (trivializationAt F E p₀.proj ⟨y, Θ ⟨y, (trivializationAt F E p₀.proj).symm y f⟩⟩).2 := by
  have hy' : y ∈ (extChartAt IB p₀.proj).source := by simpa only [extChartAt_source] using hy.2
  have hc : (extChartAt IB p₀.proj).symm (extChartAt IB p₀.proj y) ∈
      (trivializationAt F E p₀.proj).baseSet := by
    rw [(extChartAt IB p₀.proj).left_inv hy']; exact hy.1
  exact congrArg (fun q : TotalSpace F E => (trivializationAt F E p₀.proj ⟨q.proj, Θ q⟩).2)
    ((extChartAt_totalSpace_symm_apply p₀ hc f).trans
      (congrArg (fun a : B => (⟨a, (trivializationAt F E p₀.proj).symm a f⟩ : TotalSpace F E))
        ((extChartAt IB p₀.proj).left_inv hy')))

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
/-- A vertical derivative in the chart is a fibre derivative: in the chart of the total space at
`p₀`, the derivative of the chart reading of a fibre coefficient in a direction `(0, g)`, at the
chart point of `p`, is the derivative of the coefficient along the fibre through `p`. -/
lemma fderivWithin_trivializationAt_comp_extChartAt_symm_inr
    (Θ : ∀ p : TotalSpace F E, E p.proj) {p₀ p : TotalSpace F E}
    (hp : p ∈ (chartAt (ModelProd HB F) p₀).source)
    (hΘ : DifferentiableWithinAt 𝕜
      ((fun q : TotalSpace F E => (trivializationAt F E p₀.proj ⟨q.proj, Θ q⟩).2) ∘
        (extChartAt (IB.prod 𝓘(𝕜, F)) p₀).symm) (range (IB.prod 𝓘(𝕜, F)))
      (extChartAt (IB.prod 𝓘(𝕜, F)) p₀ p)) (g : F) :
    fderivWithin 𝕜 ((fun q : TotalSpace F E => (trivializationAt F E p₀.proj ⟨q.proj, Θ q⟩).2) ∘
        (extChartAt (IB.prod 𝓘(𝕜, F)) p₀).symm) (range (IB.prod 𝓘(𝕜, F)))
        (extChartAt (IB.prod 𝓘(𝕜, F)) p₀ p) ((0 : EB), g) =
      fderiv 𝕜 (fun f => (trivializationAt F E p₀.proj
        ⟨p.proj, Θ ⟨p.proj, (trivializationAt F E p₀.proj).symm p.proj f⟩⟩).2)
        (trivializationAt F E p₀.proj p).2 g := by
  have hy := (mem_chartAt_totalSpace_source_iff p₀).1 hp
  have hrange : (range (IB.prod 𝓘(𝕜, F)) : Set (EB × F)) = range IB ×ˢ univ := by
    rw [ModelWithCorners.range_prod]; simp
  rw [extChartAt_totalSpace_apply hy.1, hrange] at hΘ ⊢
  rw [fderivWithin_prod_univ_apply_inr hΘ (mem_range_self _) g]
  exact congrArg (fun G : F → F => fderiv 𝕜 G (trivializationAt F E p₀.proj p).2 g)
    (funext fun f => trivializationAt_snd_comp_extChartAt_symm Θ p₀ hy f)

section Readout

variable [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB]

/-- In the tangent trivialization at `p₀`, at every point of the chart domain of `p₀`, a vertical
vector reads as `(0, w)` with `w` its fibre coordinate: the tangent coordinate changes have no
cross term on vertical vectors (`tangentCoordChange_totalSpace_inr`). -/
lemma trivializationAt_tangent_verticalAt {p₀ p : TotalSpace F E}
    (hp : p ∈ (chartAt (ModelProd HB F) p₀).source) (v : E p.proj) :
    (trivializationAt (EB × F) (TangentSpace (IB.prod 𝓘(𝕜, F))) p₀
        ⟨p, verticalAt (IB := IB) p v⟩).2 =
      ((0 : EB), (trivializationAt F E p₀.proj ⟨p.proj, v⟩).2) := by
  have hpp : p.proj ∈ (trivializationAt F E p.proj).baseSet := mem_baseSet_trivializationAt F E _
  have hpp₀ : p.proj ∈ (trivializationAt F E p₀.proj).baseSet :=
    ((mem_chartAt_totalSpace_source_iff p₀).1 hp).1
  rw [verticalAt_apply]
  refine (tangentCoordChange_totalSpace_inr (IB := IB) hp _).trans (Prod.ext rfl ?_)
  show Trivialization.coordChangeL 𝕜 (trivializationAt F E p.proj) (trivializationAt F E p₀.proj)
      p.proj ((trivializationAt F E p.proj ⟨p.proj, v⟩).2) =
    (trivializationAt F E p₀.proj ⟨p.proj, v⟩).2
  rw [Trivialization.coordChangeL_apply _ _ ⟨hpp, hpp₀⟩,
    Trivialization.symm_apply_apply_mk _ hpp v]

/-- The chart representative at `p₀` of a vertical field, on the chart target: `(0, w)` with `w`
the coordinate of the field in the trivialization at `p₀.proj`. -/
lemma mpullbackWithin_extChartAt_symm_verticalAt {p₀ : TotalSpace F E}
    (Φ : ∀ p : TotalSpace F E, E p.proj) {z : EB × F}
    (hz : z ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p₀).target) :
    mpullbackWithin 𝓘(𝕜, EB × F) (IB.prod 𝓘(𝕜, F)) (extChartAt (IB.prod 𝓘(𝕜, F)) p₀).symm
        (fun p => verticalAt (IB := IB) p (Φ p)) (range (IB.prod 𝓘(𝕜, F))) z =
      ((0 : EB), (trivializationAt F E p₀.proj
        ⟨((extChartAt (IB.prod 𝓘(𝕜, F)) p₀).symm z).proj,
          Φ ((extChartAt (IB.prod 𝓘(𝕜, F)) p₀).symm z)⟩).2) := by
  rw [mpullbackWithin_extChartAt_symm_eqOn (IB.prod 𝓘(𝕜, F)) _ p₀ hz]
  exact trivializationAt_tangent_verticalAt (by
    simpa only [extChartAt_source] using (extChartAt (IB.prod 𝓘(𝕜, F)) p₀).map_target hz) _

end Readout

/-!
## C. Lowering the class of a section of `π *ᵖ E`
-/

section OfLe

variable {n m : ℕ∞ω}

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
/-- A `C^n` section of `π *ᵖ E` read as a `C^m` section, for `m ≤ n`. The pullback is along the
projection as a `C^m` map, so the bundle changes with the class; the function does not. -/
def verticalOfLe (h : m ≤ n)
    (Φ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) :
    Cₛ^m⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E m *ᵖ E⟯ :=
  ⟨fun p => Φ p, fun p =>
    (contMDiffAt_section_iff (F := F) (E := projCMDiff (IB := IB) F E m *ᵖ E)
      (s := fun p => Φ p) p).2
    (((contMDiffAt_section_iff (F := F) (E := projCMDiff (IB := IB) F E n *ᵖ E)
      (s := fun p => Φ p) p).1 (Φ.contMDiff p)).of_le h)⟩

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
@[simp] lemma verticalOfLe_apply (h : m ≤ n)
    (Φ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) (p : TotalSpace F E) :
    verticalOfLe h Φ p = Φ p :=
  rfl

end OfLe

/-!
## D. The vertical bracket
-/

section Bracket

variable {n m : ℕ∞ω} [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB]

omit [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB] in
/-- A tangent vector with vanishing base part is the vertical vector of its fibre part. -/
lemma verticalAt_symm_snd {p : TotalSpace F E} (w : TangentSpace (IB.prod 𝓘(𝕜, F)) p)
    (hw : w.1 = 0) :
    verticalAt (IB := IB) p ((trivializationAt F E p.proj).symm p.proj w.2) = w := by
  rw [verticalAt_apply, Trivialization.apply_mk_symm _ (mem_baseSet_trivializationAt F E p.proj)]
  exact Prod.ext hw.symm rfl

/-- The bracket of two vertical fields is vertical: vertical fields are related to `0` by the
projection, and the bracket of related fields is related (Bourbaki, *Variétés* 8.5.6). -/
lemma mfderiv_proj_mlieBracket_verticalSection (hn : n ≠ 0)
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) (p : TotalSpace F E) :
    mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) p
      (mlieBracket (IB.prod 𝓘(𝕜, F)) (fun q => verticalSection F E IB n Φ q)
        (fun q => verticalSection F E IB n Ψ q) p) = 0 := by
  refine mfderiv_apply_mlieBracket_eq_zero (n := ω) (contMDiffAt_proj E) le_top
    ((contDiffWithinAt_mpullbackWithin_extChartAt_symm (IB.prod 𝓘(𝕜, F))
      (verticalSection F E IB n Φ) p).differentiableWithinAt hn)
    ((contDiffWithinAt_mpullbackWithin_extChartAt_symm (IB.prod 𝓘(𝕜, F))
      (verticalSection F E IB n Ψ) p).differentiableWithinAt hn)
    (Filter.Eventually.of_forall fun q => ?_) (Filter.Eventually.of_forall fun q => ?_) <;>
  · rw [mfderiv_proj]
    rfl

/-- The base part of the bracket of two vertical fields vanishes. -/
lemma mlieBracket_verticalSection_fst (hn : n ≠ 0)
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) (p : TotalSpace F E) :
    (mlieBracket (IB.prod 𝓘(𝕜, F)) (fun q => verticalSection F E IB n Φ q)
      (fun q => verticalSection F E IB n Ψ q) p).1 = 0 := by
  have h := mfderiv_proj_mlieBracket_verticalSection hn Φ Ψ p
  rw [mfderiv_proj] at h
  exact h

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] [IsManifold IB 1 B]
  [ContMDiffVectorBundle 1 F E IB] in
/-- The chart reading at `p₀` of the fibre coefficient of a `C^n` section of `π *ᵖ E`, in the
trivialization at `p₀.proj`, is `C^n` at the centre of the chart, within the model range. -/
lemma contDiffWithinAt_trivializationAt_comp_extChartAt_symm
    (Θ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) (p₀ : TotalSpace F E) :
    ContDiffWithinAt 𝕜 n
      ((fun q : TotalSpace F E => (trivializationAt F E p₀.proj ⟨q.proj, (Θ q : E q.proj)⟩).2) ∘
        (extChartAt (IB.prod 𝓘(𝕜, F)) p₀).symm) (range (IB.prod 𝓘(𝕜, F)))
      (extChartAt (IB.prod 𝓘(𝕜, F)) p₀ p₀) :=
  (contMDiffAt_iff_source.1 ((contMDiffAt_section_iff (F := F)
    (E := projCMDiff (IB := IB) F E n *ᵖ E) (s := fun q => Θ q) p₀).1
      (Θ.contMDiff p₀))).contDiffWithinAt

omit [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB] in
/-- The fibre coefficients of a `C^n` section of `π *ᵖ E` are `C^n` along the fibres, in every
linear trivialization and over every point of its base set; so the fibre derivatives in the
trivialization formula for the vertical bracket are genuine derivatives. -/
lemma contDiffAt_trivialization_fibre
    (Θ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯)
    (e : Trivialization F (π F E)) [e.IsLinear 𝕜] {y : B} (hy : y ∈ e.baseSet) (f : F) :
    ContDiffAt 𝕜 n (fun f' => (e ⟨y, Θ ⟨y, e.symm y f'⟩⟩).2) f := by
  set e₀ := trivializationAt F E y
  have hb : y ∈ e₀.baseSet ∩ e.baseSet := ⟨mem_baseSet_trivializationAt F E y, hy⟩
  set p : TotalSpace F E := ⟨y, e₀.symm y ((e₀.coordChangeL 𝕜 e y).symm f)⟩
  have hy₀ : y ∈ e₀.baseSet ∩ (chartAt HB y).source := ⟨hb.1, mem_chart_source HB y⟩
  have hext : extChartAt (IB.prod 𝓘(𝕜, F)) p p =
      (extChartAt IB y y, (e₀.coordChangeL 𝕜 e y).symm f) := by
    rw [extChartAt_totalSpace_apply (p := p) (x := p) hb.1, e₀.apply_mk_symm hb.1]
  have hG := contDiffWithinAt_trivializationAt_comp_extChartAt_symm Θ p
  rw [hext] at hG
  have hslice : ContDiffAt 𝕜 n (fun f' => (e₀ ⟨y, Θ ⟨y, e₀.symm y f'⟩⟩).2)
      ((e₀.coordChangeL 𝕜 e y).symm f) := by
    refine contDiffWithinAt_univ.1 ((hG.comp _ (contDiffWithinAt_const.prodMk
      contDiffWithinAt_id) fun f' _ => ?_).congr (fun f' _ => ?_) ?_)
    · rw [ModelWithCorners.range_prod]
      exact ⟨mem_range_self _, mem_range_self _⟩
    · exact (trivializationAt_snd_comp_extChartAt_symm (fun q => Θ q) p hy₀ f').symm
    · exact (trivializationAt_snd_comp_extChartAt_symm (fun q => Θ q) p hy₀ _).symm
  rw [Trivialization.snd_apply_fibre_eq_coordChangeL (𝕜 := 𝕜) e₀ e hb (fun q => Θ q)]
  exact (e₀.coordChangeL 𝕜 e y).contDiff.contDiffAt.comp f
    (hslice.comp f (e₀.coordChangeL 𝕜 e y).symm.contDiff.contDiffAt)

/-- The fibre part of the bracket of two vertical fields at `p`, read in the trivialization at
`p.proj`, is $D_f \Psi_e[\Phi_e] - D_f \Phi_e[\Psi_e]$ at `p`. The bracket at `p` is the model-space
bracket of the chart representatives at `p`
(`VectorField.mlieBracket_eq_lieBracketWithin_extChartAt`), whose base components vanish; only the
`C¹` charts of the total space enter.

Use with care as it abuses the defeq `TangentSpace (IB.prod 𝓘(𝕜, F)) p = EB × F`. -/
lemma mlieBracket_verticalSection_snd (hn : n ≠ 0)
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) (p : TotalSpace F E) :
    (mlieBracket (IB.prod 𝓘(𝕜, F)) (fun q => verticalSection F E IB n Φ q)
        (fun q => verticalSection F E IB n Ψ q) p).2 =
      fderiv 𝕜 (fun f => (trivializationAt F E p.proj
          ⟨p.proj, Ψ ⟨p.proj, (trivializationAt F E p.proj).symm p.proj f⟩⟩).2)
          (trivializationAt F E p.proj p).2 (trivializationAt F E p.proj ⟨p.proj, Φ p⟩).2 -
        fderiv 𝕜 (fun f => (trivializationAt F E p.proj
          ⟨p.proj, Φ ⟨p.proj, (trivializationAt F E p.proj).symm p.proj f⟩⟩).2)
          (trivializationAt F E p.proj p).2 (trivializationAt F E p.proj ⟨p.proj, Ψ p⟩).2 := by
  set Mk := IB.prod 𝓘(𝕜, F)
  set e := trivializationAt F E p.proj
  have hp : p ∈ (chartAt (ModelProd HB F) p).source := mem_chart_source _ p
  have hp' : p ∈ (extChartAt Mk p).source := mem_extChartAt_source p
  have hz₀r : extChartAt Mk p p ∈ range Mk :=
    extChartAt_target_subset_range p (mem_extChartAt_target p)
  -- the chart representatives at `p`, near the centre
  have hrep : ∀ Θ : Cₛ^n⟮Mk; F, projCMDiff (IB := IB) F E n *ᵖ E⟯,
      mpullbackWithin 𝓘(𝕜, EB × F) Mk (extChartAt Mk p).symm
          (fun q => verticalSection F E IB n Θ q) (range Mk) =ᶠ[𝓝[range Mk] extChartAt Mk p p]
        fun z => ((0 : EB), ((fun q : TotalSpace F E => (e ⟨q.proj, (Θ q : E q.proj)⟩).2) ∘
          (extChartAt Mk p).symm) z) := by
    intro Θ
    filter_upwards [extChartAt_target_mem_nhdsWithin p] with z hz
    exact mpullbackWithin_extChartAt_symm_verticalAt (fun q => Θ q) hz
  have hD : ∀ (Θ : Cₛ^n⟮Mk; F, projCMDiff (IB := IB) F E n *ᵖ E⟯) (g : F),
      fderivWithin 𝕜 (mpullbackWithin 𝓘(𝕜, EB × F) Mk (extChartAt Mk p).symm
        (fun q => verticalSection F E IB n Θ q) (range Mk)) (range Mk) (extChartAt Mk p p)
          ((0 : EB), g) =
      ((0 : EB), fderiv 𝕜 (fun f => (e ⟨p.proj, Θ ⟨p.proj, e.symm p.proj f⟩⟩).2) (e p).2 g) := by
    intro Θ g
    have hd := (contDiffWithinAt_trivializationAt_comp_extChartAt_symm Θ p).differentiableWithinAt
      hn
    rw [(hrep Θ).fderivWithin_eq ((hrep Θ).self_of_nhdsWithin hz₀r),
      ((hasFDerivWithinAt_const _ _ _).prodMk hd.hasFDerivWithinAt).fderivWithin
        (Mk.uniqueDiffOn _ hz₀r)]
    exact Prod.ext rfl (fderivWithin_trivializationAt_comp_extChartAt_symm_inr (fun q => Θ q) hp
      hd g)
  have hval : ∀ Θ : Cₛ^n⟮Mk; F, projCMDiff (IB := IB) F E n *ᵖ E⟯,
      mpullbackWithin 𝓘(𝕜, EB × F) Mk (extChartAt Mk p).symm
        (fun q => verticalSection F E IB n Θ q) (range Mk) (extChartAt Mk p p) =
      ((0 : EB), (e ⟨p.proj, Θ p⟩).2) := by
    intro Θ
    rw [(hrep Θ).self_of_nhdsWithin hz₀r]
    exact congrArg (fun q : TotalSpace F E => ((0 : EB), (e ⟨q.proj, (Θ q : E q.proj)⟩).2))
      ((extChartAt Mk p).left_inv hp')
  have key := mlieBracket_eq_lieBracketWithin_extChartAt (I := Mk)
    (fun q => verticalSection F E IB n Φ q) (fun q => verticalSection F E IB n Ψ q) p
  unfold lieBracketWithin at key
  rw [hval Φ, hval Ψ, hD Ψ, hD Φ] at key
  exact congrArg Prod.snd key

/-- Over the base set of a linear trivialization `e`, the bracket of the vertical fields of `Φ` and
`Ψ` is the vertical vector whose coordinate in `e` is $D_f \Psi_e[\Phi_e] - D_f \Phi_e[\Psi_e]$: the
formula `mlieBracket_verticalSection_snd` at the centre, moved to `e` by the linear coordinate
change at `p.proj`. -/
lemma mlieBracket_verticalSection_eq_verticalAt (hn : n ≠ 0)
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯)
    (e : Trivialization F (π F E)) [e.IsLinear 𝕜] {p : TotalSpace F E}
    (hp : p.proj ∈ e.baseSet) :
    mlieBracket (IB.prod 𝓘(𝕜, F)) (fun q => verticalSection F E IB n Φ q)
        (fun q => verticalSection F E IB n Ψ q) p =
      verticalAt (IB := IB) p (e.symm p.proj
        (fderiv 𝕜 (fun f => (e ⟨p.proj, Ψ ⟨p.proj, e.symm p.proj f⟩⟩).2) (e p).2
            (e ⟨p.proj, Φ p⟩).2 -
          fderiv 𝕜 (fun f => (e ⟨p.proj, Φ ⟨p.proj, e.symm p.proj f⟩⟩).2) (e p).2
            (e ⟨p.proj, Ψ p⟩).2)) := by
  have hb : p.proj ∈ (trivializationAt F E p.proj).baseSet ∩ e.baseSet :=
    ⟨mem_baseSet_trivializationAt F E p.proj, hp⟩
  rw [Trivialization.fderiv_fibre_eq_coordChangeL (𝕜 := 𝕜) _ e hb (fun q => Ψ q) (fun q => Φ q),
    Trivialization.fderiv_fibre_eq_coordChangeL (𝕜 := 𝕜) _ e hb (fun q => Φ q) (fun q => Ψ q),
    ← map_sub, Trivialization.symm_apply_coordChangeL (𝕜 := 𝕜) _ e hb,
    ← mlieBracket_verticalSection_snd hn Φ Ψ p]
  exact (verticalAt_symm_snd _ (mlieBracket_verticalSection_fst hn Φ Ψ p)).symm

omit [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] [IsManifold IB 1 B]
  [ContMDiffVectorBundle 1 F E IB] in
/-- The fibre derivative of the coefficient of `Ψ` in the direction of the coefficient of `Φ`, in
the trivialization at `p₀.proj`, is `C^m` at `p₀` for `m + 1 ≤ n`: in the chart at `p₀` it is the
derivative of a `C^n` map in a `C^n` direction
(`fderivWithin_trivializationAt_comp_extChartAt_symm_inr`). -/
lemma contMDiffAt_fderiv_trivializationAt_fibre (hmn : m + 1 ≤ n)
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) (p₀ : TotalSpace F E) :
    ContMDiffAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) m (fun p : TotalSpace F E => fderiv 𝕜 (fun f =>
        (trivializationAt F E p₀.proj
          ⟨p.proj, Ψ ⟨p.proj, (trivializationAt F E p₀.proj).symm p.proj f⟩⟩).2)
        (trivializationAt F E p₀.proj p).2 (trivializationAt F E p₀.proj ⟨p.proj, Φ p⟩).2) p₀ := by
  set Mk := IB.prod 𝓘(𝕜, F)
  set e := trivializationAt F E p₀.proj
  set G : (∀ p : TotalSpace F E, E p.proj) → EB × F → F := fun Θ =>
    (fun q : TotalSpace F E => (e ⟨q.proj, Θ q⟩).2) ∘ (extChartAt Mk p₀).symm
  have hn1 : (1 : ℕ∞ω) ≤ n := le_add_self.trans hmn
  have hmn' : m ≤ n := le_self_add.trans hmn
  have hz₀r : extChartAt Mk p₀ p₀ ∈ range Mk :=
    extChartAt_target_subset_range p₀ (mem_extChartAt_target p₀)
  have hGΦ := contDiffWithinAt_trivializationAt_comp_extChartAt_symm Φ p₀
  have hGΨ := contDiffWithinAt_trivializationAt_comp_extChartAt_symm Ψ p₀
  -- the candidate in the chart
  have hK : ContDiffWithinAt 𝕜 m (fun z => fderivWithin 𝕜 (G fun q => Ψ q) (range Mk) z
      ((0 : EB), G (fun q => Φ q) z)) (range Mk) (extChartAt Mk p₀ p₀) :=
    (hGΨ.fderivWithin_right Mk.uniqueDiffOn hmn hz₀r).clm_apply
      (contDiffWithinAt_const.prodMk (hGΦ.of_le hmn'))
  have hKM : ContMDiffAt Mk 𝓘(𝕜, F) m ((fun z => fderivWithin 𝕜 (G fun q => Ψ q) (range Mk) z
      ((0 : EB), G (fun q => Φ q) z)) ∘ extChartAt Mk p₀) p₀ := by
    refine contMDiffAt_iff_source.2 (contMDiffWithinAt_iff_contDiffWithinAt.2
      (hK.congr_of_eventuallyEq ?_ ?_))
    · filter_upwards [extChartAt_target_mem_nhdsWithin p₀] with z hz
      simp only [Function.comp_apply, (extChartAt Mk p₀).right_inv hz]
    · simp only [Function.comp_apply, (extChartAt Mk p₀).right_inv (mem_extChartAt_target p₀)]
  -- the chart reading of `Ψ` is differentiable at the chart points near `p₀`
  have hnear : ∀ᶠ p in 𝓝 p₀,
      DifferentiableWithinAt 𝕜 (G fun q => Ψ q) (range Mk) (extChartAt Mk p₀ p) := by
    rw [← Filter.eventually_map, map_extChartAt_nhds p₀]
    have hev := (hGΨ.of_le hn1).eventually (by simp)
    rw [insert_eq_of_mem hz₀r] at hev
    filter_upwards [hev] with z hz using hz.differentiableWithinAt one_ne_zero
  refine hKM.congr_of_eventuallyEq ?_
  filter_upwards [hnear, (chartAt (ModelProd HB F) p₀).open_source.mem_nhds
    (mem_chart_source (ModelProd HB F) p₀)] with p hpd hps
  have hps' : p ∈ (extChartAt Mk p₀).source := by rwa [extChartAt_source]
  show fderiv 𝕜 _ (e p).2 (e ⟨p.proj, Φ p⟩).2 =
    fderivWithin 𝕜 (G fun q => Ψ q) (range Mk) (extChartAt Mk p₀ p)
      ((0 : EB), G (fun q => Φ q) (extChartAt Mk p₀ p))
  rw [fderivWithin_trivializationAt_comp_extChartAt_symm_inr (fun q => Ψ q) hps hpd]
  exact congrArg (fderiv 𝕜 _ (e p).2) (congrArg (fun q : TotalSpace F E =>
    (e ⟨q.proj, (Φ q : E q.proj)⟩).2) ((extChartAt Mk p₀).left_inv hps')).symm

/-- The bracket of two `C^n` vertical fields is `C^m` for `m + 1 ≤ n`, on a `C¹` bundle over a `C¹`
base: in a trivialization it is the vertical vector of the difference of two fibre derivatives
(`mlieBracket_verticalSection_eq_verticalAt`), each `C^m`
(`contMDiffAt_fderiv_trivializationAt_fibre`). The total space need not be of class
`minSmoothness 𝕜 2`. -/
lemma contMDiffAt_mlieBracket_verticalSection (hmn : m + 1 ≤ n)
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) (p₀ : TotalSpace F E) :
    ContMDiffAt (IB.prod 𝓘(𝕜, F)) ((IB.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, EB × F)) m
      (fun p => TotalSpace.mk' (EB × F) p (mlieBracket (IB.prod 𝓘(𝕜, F))
        (fun q => verticalSection F E IB n Φ q) (fun q => verticalSection F E IB n Ψ q) p)) p₀ := by
  have hn : n ≠ 0 := fun h => by simp [h] at hmn
  set e := trivializationAt F E p₀.proj
  have hU : ∀ᶠ p in 𝓝 p₀, p.proj ∈ e.baseSet :=
    (FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E p₀.proj))
  refine ((contMDiffAt_verticalAt_iff_trivializationAt (IB := IB) (n := m)
    (Φ := fun p : TotalSpace F E => e.symm p.proj
      (fderiv 𝕜 (fun f => (e ⟨p.proj, Ψ ⟨p.proj, e.symm p.proj f⟩⟩).2) (e p).2
          (e ⟨p.proj, Φ p⟩).2 -
        fderiv 𝕜 (fun f => (e ⟨p.proj, Φ ⟨p.proj, e.symm p.proj f⟩⟩).2) (e p).2
          (e ⟨p.proj, Ψ p⟩).2)) p₀).2 ?_).congr_of_eventuallyEq ?_
  · refine ((contMDiffAt_fderiv_trivializationAt_fibre hmn Φ Ψ p₀).sub
      (contMDiffAt_fderiv_trivializationAt_fibre hmn Ψ Φ p₀)).congr_of_eventuallyEq ?_
    filter_upwards [hU] with p hp
    exact congrArg Prod.snd (e.apply_mk_symm hp _)
  · filter_upwards [hU] with p hp
    exact congrArg (TotalSpace.mk p) (mlieBracket_verticalSection_eq_verticalAt hn Φ Ψ e hp)

/-- The *vertical bracket* of two `C^n` sections of `π *ᵖ E`: the section whose value at `p` is
the fibre part of the bracket of the corresponding vertical vector fields. It is `C^m` for
`m + 1 ≤ n` (`contMDiffAt_mlieBracket_verticalSection`), on a `C¹` bundle over a `C¹` base. -/
def verticalBracket (hmn : m + 1 ≤ n)
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) :
    Cₛ^m⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E m *ᵖ E⟯ where
  toFun p := (trivializationAt F E p.proj).symm p.proj
    (mlieBracket (IB.prod 𝓘(𝕜, F)) (fun q => verticalSection F E IB n Φ q)
      (fun q => verticalSection F E IB n Ψ q) p).2
  contMDiff_toFun p := (contMDiffAt_verticalAt_iff (IB := IB) (n := m) p).1
    ((contMDiffAt_mlieBracket_verticalSection hmn Φ Ψ p).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => congrArg (TotalSpace.mk q)
        (verticalAt_symm_snd _ (mlieBracket_verticalSection_fst
          (zero_lt_one.trans_le (le_add_self.trans hmn)).ne' Φ Ψ q))))

@[simp] lemma verticalBracket_apply (hmn : m + 1 ≤ n)
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) (p : TotalSpace F E) :
    verticalBracket hmn Φ Ψ p = (trivializationAt F E p.proj).symm p.proj
      (mlieBracket (IB.prod 𝓘(𝕜, F)) (fun q => verticalSection F E IB n Φ q)
        (fun q => verticalSection F E IB n Ψ q) p).2 :=
  rfl

/-- The vertical vector of the vertical bracket is the bracket of the vertical vector fields,
pointwise. -/
lemma verticalAt_verticalBracket (hmn : m + 1 ≤ n)
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) (p : TotalSpace F E) :
    verticalAt (IB := IB) p (verticalBracket hmn Φ Ψ p) =
      mlieBracket (IB.prod 𝓘(𝕜, F)) (fun q => verticalSection F E IB n Φ q)
        (fun q => verticalSection F E IB n Ψ q) p :=
  verticalAt_symm_snd _ (mlieBracket_verticalSection_fst (fun h => by simp [h] at hmn) Φ Ψ p)

/-- In a linear trivialization `e`, at the point over `y` with fibre coordinate `f`, the
coordinate of the vertical bracket is the bracket of the fibre coefficients,
$D_f \Psi_e[\Phi_e] - D_f \Phi_e[\Psi_e]$ at `(y, f)`, with derivatives in the fibre variable at the
fixed base point `y` (`contDiffAt_trivialization_fibre`). -/
lemma trivialization_verticalBracket_snd (hmn : m + 1 ≤ n)
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯)
    (e : Trivialization F (π F E)) [e.IsLinear 𝕜] {y : B} (hy : y ∈ e.baseSet) (f : F) :
    (e ⟨y, verticalBracket hmn Φ Ψ ⟨y, e.symm y f⟩⟩).2 =
      fderiv 𝕜 (fun f' => (e ⟨y, Ψ ⟨y, e.symm y f'⟩⟩).2) f (e ⟨y, Φ ⟨y, e.symm y f⟩⟩).2 -
        fderiv 𝕜 (fun f' => (e ⟨y, Φ ⟨y, e.symm y f'⟩⟩).2) f (e ⟨y, Ψ ⟨y, e.symm y f⟩⟩).2 := by
  have hn : n ≠ 0 := fun h => by simp [h] at hmn
  have h := (verticalAt_verticalBracket hmn Φ Ψ ⟨y, e.symm y f⟩).trans
    (mlieBracket_verticalSection_eq_verticalAt hn Φ Ψ e (p := ⟨y, e.symm y f⟩) hy)
  rw [verticalAt_injective _ h, e.apply_mk_symm hy]
  simp only [e.apply_mk_symm hy]

/-- `verticalSection` is a Lie algebra map: the vertical field of the vertical bracket is the
bracket of the vertical fields, as `C^m` sections of the tangent bundle of the total space. The
class `minSmoothness 𝕜 2` of the total space is what `ContMDiffSection.mlieBracket` asks; the
pointwise identity `verticalAt_verticalBracket` needs none of it. -/
lemma verticalSection_verticalBracket
    [IsManifold (IB.prod 𝓘(𝕜, F)) (minSmoothness 𝕜 2) (TotalSpace F E)] (hmn : m + 1 ≤ n)
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) :
    verticalSection F E IB m (verticalBracket hmn Φ Ψ) =
      ContMDiffSection.mlieBracket (IB.prod 𝓘(𝕜, F)) hmn (verticalSection F E IB n Φ)
        (verticalSection F E IB n Ψ) :=
  ContMDiffSection.ext fun p => verticalAt_verticalBracket hmn Φ Ψ p

end Bracket

/-!
## E. The Lie algebra of vertical fields
-/

section LieAlgebra

variable {n : ℕ∞ω} [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB]
  [hn : Fact (minSmoothness 𝕜 ∞ ≤ n)]

/-- The vertical bracket, at a regularity closed under it. -/
instance instBracketVertical :
    Bracket Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯
      Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯ :=
  ⟨verticalBracket (minSmoothness_infty_le_iff.1 hn.out).1⟩

/-- `verticalBracket` at a regularity closed under it is the bracket instance, whatever the
witness of the closure. -/
lemma verticalBracket_eq_lie (hnn : n + 1 ≤ n)
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) :
    verticalBracket hnn Φ Ψ = ⁅Φ, Ψ⁆ :=
  rfl

variable [IsManifold IB n B] [ContMDiffVectorBundle n F E IB]

/-- `verticalSection` carries the bracket of vertical sections to the bracket of vector fields. -/
lemma verticalSection_lie
    (Φ Ψ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) :
    verticalSection F E IB n ⁅Φ, Ψ⁆ = ⁅verticalSection F E IB n Φ, verticalSection F E IB n Ψ⁆ :=
  have : IsManifold (IB.prod 𝓘(𝕜, F)) (minSmoothness 𝕜 2) (TotalSpace F E) :=
    .of_le (minSmoothness_infty_le_iff.1 hn.out).2
  (verticalSection_verticalBracket _ Φ Ψ).trans (ContMDiffSection.mlieBracket_eq_lie _ _ _)

/-- The vertical sections are a Lie ring, transported from the vector fields of the total space
along the injective `verticalSection`. -/
instance instLieRingVertical :
    LieRing Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯ where
  add_lie Φ Ψ Χ := verticalSection_injective (by simp only [verticalSection_lie, map_add, add_lie])
  lie_add Φ Ψ Χ := verticalSection_injective (by simp only [verticalSection_lie, map_add, lie_add])
  lie_self Φ := verticalSection_injective (by simp only [verticalSection_lie, lie_self, map_zero])
  leibniz_lie Φ Ψ Χ := verticalSection_injective (by
    simp only [verticalSection_lie, map_add]
    exact leibniz_lie _ _ _)

/-- The vertical sections are a Lie algebra over `𝕜`. -/
instance instLieAlgebraVertical :
    LieAlgebra 𝕜 Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯ where
  lie_smul c Φ Ψ := verticalSection_injective (by
    simp only [verticalSection_lie, map_smul, lie_smul])

variable (IB F E n) in
/-- `verticalSection` as a morphism of Lie algebras from the sections of `π *ᵖ E` to the vector
fields on the total space: the vertical fields form a Lie subalgebra (Saunders, *The Geometry of
Jet Bundles*, Lemma 3.2.4). -/
def verticalSectionLieHom :
    Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯ →ₗ⁅𝕜⁆
      Cₛ^n⟮IB.prod 𝓘(𝕜, F); EB × F, TangentSpace (IB.prod 𝓘(𝕜, F)) (M := TotalSpace F E)⟯ :=
  { verticalSection F E IB n with map_lie' := verticalSection_lie _ _ }

@[simp] lemma coe_verticalSectionLieHom :
    ⇑(verticalSectionLieHom F E IB n) = verticalSection F E IB n :=
  rfl

lemma verticalSectionLieHom_injective : Function.Injective (verticalSectionLieHom F E IB n) :=
  verticalSection_injective

variable (IB F E n) in
/-- The Lie subalgebra of vertical vector fields on the total space. -/
def verticalLieSubalgebra : LieSubalgebra 𝕜
    Cₛ^n⟮IB.prod 𝓘(𝕜, F); EB × F, TangentSpace (IB.prod 𝓘(𝕜, F)) (M := TotalSpace F E)⟯ :=
  (verticalSectionLieHom F E IB n).range

/-- The vertical Lie subalgebra is the set of `C^n` vector fields with values in the kernel of the
tangent map of the projection. -/
lemma coe_verticalLieSubalgebra :
    (verticalLieSubalgebra F E IB n : Set
      Cₛ^n⟮IB.prod 𝓘(𝕜, F); EB × F, TangentSpace (IB.prod 𝓘(𝕜, F)) (M := TotalSpace F E)⟯) =
      {X | ∀ p, X p ∈ LinearMap.ker (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) p).toLinearMap} :=
  (LieHom.coe_range _).trans range_verticalSection

end LieAlgebra

end Bundle
