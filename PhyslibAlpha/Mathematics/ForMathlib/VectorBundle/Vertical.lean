/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.MDifferentiable
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.Pullback

/-!
# The vertical subbundle of a vector bundle is the pullback of the bundle

Let `E` be a vector bundle over `B` with model fibre `F`.

## i. Overview

A tangent vector to the total space at
`p` is *vertical* when the tangent map of the projection kills it. The vertical tangent vectors at
`p` are identified with the fibre `E p.proj`, which is the fibre at `p` of the pullback bundle
`π *ᵖ E`, and the vertical `C^n` vector fields on the total space are the `C^n` sections of
`π *ᵖ E`.

* `Bundle.verticalAt`: the vertical tangent vector at `p` with a given fibre value.
* `Bundle.verticalEquiv`: the linear equivalence between `E p.proj` and the kernel of the tangent
  map of the projection at `p`.
* `Bundle.projCMDiff`: the projection as a bundled `C^n` map, along which `E` is pulled back.
* `Bundle.verticalSection`: the injective linear map from `C^n` sections of `π *ᵖ E` to `C^n`
  vector fields on the total space.

## ii. Key results

* `Bundle.range_verticalAt`, `Bundle.verticalAt_injective`: the vertical vectors at `p` are the
  kernel of the tangent map of the projection at `p`, injectively parametrized by `E p.proj`.
* `Bundle.trivializationAt_verticalAt`: read in a tangent trivialization, the vertical vector with
  fibre value `v` is `(0, w)`, with `w` the reading of `v` in the corresponding trivialization of
  `E`.
* `Bundle.contMDiffAt_verticalAt_iff`: a vertical vector field is `C^n` exactly when its fibre
  part is a `C^n` section of `π *ᵖ E`.
* `Bundle.hasMFDerivAt_smul_fibre`: scaling the fibres by `a` has tangent map `(u, w) ↦ (u, a w)`
  in the preferred charts.
* `Bundle.range_verticalSection`: the vertical sections are the `C^n` vector fields with values in
  the kernel of the tangent map of the projection.

## iii. Table of contents

- A. The vertical subbundle of a vector bundle is the pullback of the bundle

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.Pullback`
* `Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection`
-/

/-!
## A. The vertical subbundle of a vector bundle is the pullback of the bundle
-/

public noncomputable section

open Bundle Set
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

/-- The vertical tangent vector at `p` with a given fibre value, read in the trivialization at
`p.proj`. -/
@[expose] def verticalAt (p : TotalSpace F E) : E p.proj →L[𝕜] TangentSpace (IB.prod 𝓘(𝕜, F)) p :=
  (ContinuousLinearMap.inr 𝕜 EB F).comp
    ((trivializationAt F E p.proj).continuousLinearMapAt 𝕜 p.proj)

lemma verticalAt_apply (p : TotalSpace F E) (v : E p.proj) :
    verticalAt (IB := IB) p v = ((0 : EB), (trivializationAt F E p.proj ⟨p.proj, v⟩).2) :=
  Prod.ext rfl (congrFun
    (Trivialization.coe_linearMapAt_of_mem _ (mem_baseSet_trivializationAt F E p.proj)) v)

@[simp] lemma verticalAt_fst (p : TotalSpace F E) (v : E p.proj) :
    (verticalAt (IB := IB) p v).1 = 0 :=
  rfl

lemma verticalAt_injective (p : TotalSpace F E) :
    Function.Injective (verticalAt (IB := IB) p) := by
  intro v v' h
  have hb := mem_baseSet_trivializationAt F E p.proj
  rw [← (trivializationAt F E p.proj).symmL_continuousLinearMapAt (R := 𝕜) hb v,
    ← (trivializationAt F E p.proj).symmL_continuousLinearMapAt (R := 𝕜) hb v']
  exact congrArg ((trivializationAt F E p.proj).symmL 𝕜 p.proj) (congrArg Prod.snd h)

/-- A tangent vector to the total space with vanishing base component is the vertical vector of
its fibre component, read back through the trivialization at `p.proj`. -/
lemma eq_verticalAt_of_fst_eq_zero {p : TotalSpace F E} {w : TangentSpace (IB.prod 𝓘(𝕜, F)) p}
    (hw : w.1 = 0) :
    w = verticalAt (IB := IB) p ((trivializationAt F E p.proj).symm p.proj w.2) := by
  rw [verticalAt_apply, Trivialization.apply_mk_symm _ (mem_baseSet_trivializationAt F E p.proj)]
  exact Prod.ext hw rfl

/-- Scaling the fibres by `a` is differentiable, with tangent map `(u, w) ↦ (u, a w)` in the
preferred charts. -/
lemma hasMFDerivAt_smul_fibre (a : 𝕜) (p : TotalSpace F E) :
    HasMFDerivAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
      (fun w : TotalSpace F E ↦ (⟨w.proj, a • w.2⟩ : TotalSpace F E)) p
      ((ContinuousLinearMap.fst 𝕜 EB F).prod (a • ContinuousLinearMap.snd 𝕜 EB F)) := by
  have hT : p.proj ∈ (trivializationAt F E p.proj).baseSet :=
    mem_baseSet_trivializationAt F E p.proj
  have hev : (fun w : TotalSpace F E ↦ (trivializationAt F E p.proj ⟨w.proj, a • w.2⟩).2) =ᶠ[𝓝 p]
      a • fun w ↦ (trivializationAt F E p.proj w).2 := by
    filter_upwards [(FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds
      ((trivializationAt F E p.proj).open_baseSet.mem_nhds hT)] with w hw
    rw [← (trivializationAt F E p.proj).continuousLinearMapAt_apply_of_mem (R := 𝕜) hw, map_smul,
      (trivializationAt F E p.proj).continuousLinearMapAt_apply_of_mem (R := 𝕜) hw]
    rfl
  have hfib := ((hasMFDerivAt_trivializationAt_snd (IB := IB) p).const_smul a
    ).congr_of_eventuallyEq_abuse hev
  have hd : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
      (fun w : TotalSpace F E ↦ (⟨w.proj, a • w.2⟩ : TotalSpace F E)) p := by
    rw [mdifferentiableAt_totalSpace]
    exact ⟨(hasMFDerivAt_proj (IB := IB) p).mdifferentiableAt, hfib.mdifferentiableAt⟩
  refine hd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  refine (mfderiv_totalSpace hd u).trans (Prod.ext ?_ ?_)
  · exact congrArg (fun L ↦ L u) (mfderiv_proj (IB := IB) p)
  · exact congrArg (fun L ↦ L u) hfib.mfderiv

section Kernel

variable [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB]

omit [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] [IsManifold IB 1 B]
  [ContMDiffVectorBundle 1 F E IB] in
/-- A tangent vector to the total space is vertical iff its base component vanishes. -/
lemma mem_ker_mfderiv_proj_iff (p : TotalSpace F E) (w : TangentSpace (IB.prod 𝓘(𝕜, F)) p) :
    w ∈ LinearMap.ker (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) p).toLinearMap ↔ w.1 = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_proj]
  rfl

omit [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB] in
/-- The vertical vectors at `p` are the fibre over `p.proj`: the range of `verticalAt p` is the
kernel of the tangent map of the projection at `p`. -/
lemma range_verticalAt (p : TotalSpace F E) :
    LinearMap.range (verticalAt (IB := IB) p).toLinearMap =
      LinearMap.ker (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) p).toLinearMap := by
  ext w
  rw [mem_ker_mfderiv_proj_iff]
  constructor
  · rintro ⟨v, rfl⟩
    rfl
  · intro hw
    refine ⟨(trivializationAt F E p.proj).symm p.proj w.2, ?_⟩
    rw [ContinuousLinearMap.coe_coe, verticalAt_apply,
      Trivialization.apply_mk_symm _ (mem_baseSet_trivializationAt F E p.proj)]
    exact Prod.ext hw.symm rfl

/-- The fibre of the pullback `π *ᵖ E` at `p` is the vertical subspace, the kernel of the tangent
map of the projection at `p`. -/
@[expose] def verticalEquiv (p : TotalSpace F E) :
    E p.proj ≃ₗ[𝕜] LinearMap.ker (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) p).toLinearMap :=
  (LinearEquiv.ofInjective (verticalAt (IB := IB) p).toLinearMap
    (verticalAt_injective p)).trans (LinearEquiv.ofEq _ _ (range_verticalAt p))

omit [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB] in
@[simp] lemma coe_verticalEquiv_apply (p : TotalSpace F E) (v : E p.proj) :
    (verticalEquiv (IB := IB) p v : TangentSpace (IB.prod 𝓘(𝕜, F)) p) = verticalAt p v :=
  rfl

end Kernel

section Smoothness

variable (F E) in
/-- The bundle projection as a bundled `C^n` map, so that the pullback bundle `π *ᵖ E` is a `C^n`
vector bundle over the total space. -/
@[expose] def projCMDiff (n : ℕ∞ω) : C^n⟮IB.prod 𝓘(𝕜, F), TotalSpace F E; IB, B⟯ :=
  ⟨π F E, contMDiff_proj E⟩

omit [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
@[simp] lemma projCMDiff_apply (n : ℕ∞ω) (p : TotalSpace F E) :
    projCMDiff (IB := IB) F E n p = p.proj :=
  rfl

variable {n : ℕ∞ω} [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB]

omit [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] [IsManifold IB 1 B]
  [ContMDiffVectorBundle 1 F E IB] in
/-- A point of the total space in the chart at `p₀` projects into the base set of the
trivialization of `E` at `p₀.proj`. -/
lemma proj_mem_baseSet_trivializationAt_of_mem_chart_source {p₀ p : TotalSpace F E}
    (hp : p ∈ (chartAt (ModelProd HB F) p₀).source) :
    p.proj ∈ (trivializationAt F E p₀.proj).baseSet := by
  rw [FiberBundle.chartedSpace_chartAt] at hp
  exact (trivializationAt F E p₀.proj).mem_source.mp hp.1

/-- Read in the tangent trivialization at `p₀`, the vertical vector at `p` with fibre value `v` is
`(0, w)`, where `w` is `v` read in the trivialization of `E` at the base point of `p₀`
(`tangentCoordChange_totalSpace_inr`). -/
lemma trivializationAt_verticalAt {p₀ p : TotalSpace F E}
    (hp : p ∈ (chartAt (ModelProd HB F) p₀).source) (v : E p.proj) :
    (trivializationAt (EB × F) (TangentSpace (IB.prod 𝓘(𝕜, F))) p₀
        ⟨p, verticalAt (IB := IB) p v⟩).2 =
      ((0 : EB), (trivializationAt F E p₀.proj ⟨p.proj, v⟩).2) := by
  have hpp : p.proj ∈ (trivializationAt F E p.proj).baseSet := mem_baseSet_trivializationAt F E _
  rw [verticalAt_apply]
  refine (tangentCoordChange_totalSpace_inr (IB := IB) hp _).trans (Prod.ext rfl ?_)
  show Trivialization.coordChangeL 𝕜 (trivializationAt F E p.proj)
      (trivializationAt F E p₀.proj) p.proj ((trivializationAt F E p.proj ⟨p.proj, v⟩).2) =
    (trivializationAt F E p₀.proj ⟨p.proj, v⟩).2
  rw [Trivialization.coordChangeL_apply _ _
    ⟨hpp, proj_mem_baseSet_trivializationAt_of_mem_chart_source hp⟩,
    Trivialization.symm_apply_apply_mk _ hpp v]

/-- A vertical vector field is `C^n` at `p₀` exactly when its fibre part, read in the trivialization
of `E` at the base point of `p₀`, is: the tangent coordinate changes have no cross term on vertical
vectors (`tangentCoordChange_totalSpace_inr`). -/
lemma contMDiffAt_verticalAt_iff_trivializationAt {Φ : ∀ p : TotalSpace F E, E p.proj}
    (p₀ : TotalSpace F E) :
    ContMDiffAt (IB.prod 𝓘(𝕜, F)) ((IB.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, EB × F)) n
        (fun p => TotalSpace.mk' (EB × F) p (verticalAt (IB := IB) p (Φ p))) p₀ ↔
      ContMDiffAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) n
        (fun p => (trivializationAt F E p₀.proj ⟨p.proj, Φ p⟩).2) p₀ := by
  refine (contMDiffAt_section_iff (E := TangentSpace (IB.prod 𝓘(𝕜, F))) p₀).trans ?_
  -- near `p₀`, the readout of the field in the frame at `p₀` is `(0, w)`, `w` the readout of `Φ`
  have hread : ∀ᶠ p in 𝓝 p₀,
      (trivializationAt (EB × F) (TangentSpace (IB.prod 𝓘(𝕜, F))) p₀
          ⟨p, verticalAt (IB := IB) p (Φ p)⟩).2 =
        ((0 : EB), (trivializationAt F E p₀.proj ⟨p.proj, Φ p⟩).2) := by
    filter_upwards [(chartAt (ModelProd HB F) p₀).open_source.mem_nhds
      (mem_chart_source (ModelProd HB F) p₀)] with p hp
    exact trivializationAt_verticalAt hp (Φ p)
  constructor
  · intro h
    have := (ContinuousLinearMap.contMDiff (ContinuousLinearMap.snd 𝕜 EB F)).contMDiffAt.comp p₀ h
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hread] with p hp
    rw [Function.comp_apply, hp]
    rfl
  · intro h
    have := (ContinuousLinearMap.contMDiff (ContinuousLinearMap.inr 𝕜 EB F)).contMDiffAt.comp p₀ h
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hread] with p hp
    rw [hp]
    rfl

/-- A vertical vector field is `C^n` exactly when its fibre part is a `C^n` section of `π *ᵖ E`.
-/
lemma contMDiffAt_verticalAt_iff {Φ : ∀ p : TotalSpace F E, E p.proj}
    (p₀ : TotalSpace F E) :
    ContMDiffAt (IB.prod 𝓘(𝕜, F)) ((IB.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, EB × F)) n
        (fun p => TotalSpace.mk' (EB × F) p (verticalAt (IB := IB) p (Φ p))) p₀ ↔
      ContMDiffAt (IB.prod 𝓘(𝕜, F)) ((IB.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, F)) n
        (fun p => TotalSpace.mk' F (E := projCMDiff (IB := IB) F E n *ᵖ E) p (Φ p)) p₀ :=
  (contMDiffAt_verticalAt_iff_trivializationAt p₀).trans
    (contMDiffAt_section_iff (F := F) (E := projCMDiff (IB := IB) F E n *ᵖ E)
      (s := fun p => Φ p) p₀).symm

variable (IB F E n) in
/-- The vertical vector field `p ↦ verticalAt p (Φ p)` of a `C^n` section `Φ` of the pullback
bundle `π *ᵖ E`. This map is linear and injective, with range the vector fields with values in the
kernel of the tangent map of the projection (`range_verticalSection`). -/
@[expose] def verticalSection :
    Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯ →ₗ[𝕜]
      Cₛ^n⟮IB.prod 𝓘(𝕜, F); EB × F, TangentSpace (IB.prod 𝓘(𝕜, F)) (M := TotalSpace F E)⟯ where
  toFun Φ := ⟨fun p => verticalAt p (Φ p),
    fun p => (contMDiffAt_verticalAt_iff (IB := IB) (Φ := fun p => Φ p) p).2 (Φ.contMDiff p)⟩
  map_add' Φ Ψ := by
    ext p
    exact map_add (verticalAt (𝕜 := 𝕜) (IB := IB) p) (Φ p) (Ψ p)
  map_smul' c Φ := by
    ext p
    exact map_smul (verticalAt (𝕜 := 𝕜) (IB := IB) p) c (Φ p)

@[simp] lemma verticalSection_apply
    (Φ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) (p : TotalSpace F E) :
    verticalSection F E IB n Φ p = verticalAt p (Φ p) :=
  rfl

lemma verticalSection_injective : Function.Injective (verticalSection F E IB n) :=
  fun _ _ h => ContMDiffSection.ext fun p =>
    verticalAt_injective (IB := IB) p (congrArg (fun X => X p) h)

/-- The vertical sections are exactly the `C^n` vector fields on the total space with values in
the kernel of the tangent map of the projection. -/
lemma range_verticalSection :
    Set.range (verticalSection F E IB n) =
      {X | ∀ p, X p ∈ LinearMap.ker (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) p).toLinearMap} := by
  ext X
  constructor
  · rintro ⟨Φ, rfl⟩ p
    exact (range_verticalAt (IB := IB) p) ▸ ⟨Φ p, rfl⟩
  · intro hX
    set Φ : ∀ p : TotalSpace F E, E p.proj :=
      fun p => (trivializationAt F E p.proj).symm p.proj (X p).2 with hΦ
    have hXΦ : ∀ p, verticalAt (IB := IB) p (Φ p) = X p := fun p => by
      rw [hΦ, verticalAt_apply,
        Trivialization.apply_mk_symm _ (mem_baseSet_trivializationAt F E p.proj)]
      exact Prod.ext ((mem_ker_mfderiv_proj_iff p (X p)).1 (hX p)).symm rfl
    refine ⟨⟨Φ, fun p => (contMDiffAt_verticalAt_iff (IB := IB) (Φ := Φ) p).1 ?_⟩,
      ContMDiffSection.ext hXΦ⟩
    exact (X.contMDiff p).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => congrArg (TotalSpace.mk q) (hXΦ q))

end Smoothness

end Bundle
