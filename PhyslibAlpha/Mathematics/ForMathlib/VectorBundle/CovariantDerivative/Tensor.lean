/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basis
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.Polarization
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.MFDeriv.VectorValued
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.PullbackWithin

/-!
# Covariant derivatives of multilinear forms

* `CovariantDerivative.tensor` differentiates an arbitrary covariant tensor field on
  a finite-rank vector bundle.

## i. Overview

The result is linear in the direction and multilinear
  in the original arguments. No fibre norm is chosen. The intrinsic
  `HasTensorDerivAt` relation specifies the derivative on test sections.
  In the absence of a witness the value is zero, as for `homBundle`.
* `Bundle.Trivialization.tensorCoordinates` expresses a field in a local frame.

## ii. Key results

* `tensor_one_eq_homBundle` and `tensor_two_eq_homBundle` identify the first two
  positive ranks with the dual and iterated Hom connections.
* `CovariantDerivative.mvfderivWithin_tensor_apply` is the Leibniz rule along any
  differentiable map within a set of unique differentiability. In particular it works
  at the ends of a curve.
* `tensor_apply_of_mem_baseSet` computes the derivative in any admissible
  frame. The raw expression need not vanish for a nondifferentiable field.

## iii. Table of contents

- A. Covariant derivatives of multilinear forms

## iv. References

* `Mathlib.LinearAlgebra.Multilinear.Basis`
-/

/-!
## A. Covariant derivatives of multilinear forms
-/

public noncomputable section

open Bundle Filter Function
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}

namespace MultilinearMap

section Inserts

variable {R W Z : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
  [AddCommMonoid Z] [Module R Z]

/-- Insert an endomorphism in each argument, one at a time, and add. -/
@[expose] def sumInserts (T : (Fin n → W) →ₘₗ[R] Z) :
    Module.End R W →ₗ[R] (Fin n → W) →ₘₗ[R] Z where
  toFun A := ∑ i : Fin n, T.compLinearMap (update (fun _ ↦ LinearMap.id) i A)
  map_add' A B := by
    ext v
    simp only [add_apply, sum_apply, compLinearMap_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h (C : Module.End R W) :
        (fun j ↦ update (fun _ ↦ LinearMap.id) i C j (v j)) = update v i (C (v i)) :=
      funext fun j ↦ Function.apply_update (fun k (L : Module.End R W) ↦ L (v k))
        (fun _ ↦ LinearMap.id) i C j
    rw [h, h, h, LinearMap.add_apply, T.map_update_add]
  map_smul' c A := by
    ext v
    simp only [RingHom.id_apply, smul_apply, sum_apply, compLinearMap_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h (C : Module.End R W) :
        (fun j ↦ update (fun _ ↦ LinearMap.id) i C j (v j)) = update v i (C (v i)) :=
      funext fun j ↦ Function.apply_update (fun k (L : Module.End R W) ↦ L (v k))
        (fun _ ↦ LinearMap.id) i C j
    rw [h, h, LinearMap.smul_apply, T.map_update_smul, RingHom.id_apply]

/-- The slot formula for the infinitesimal action of an endomorphism. -/
@[simp] lemma sumInserts_apply (T : (Fin n → W) →ₘₗ[R] Z) (A : Module.End R W) (v : Fin n → W) :
    T.sumInserts A v = ∑ i, T (update v i (A (v i))) := by
  simp only [sumInserts, LinearMap.coe_mk, AddHom.coe_mk, sum_apply, compLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg T (funext fun j ↦ ?_)
  exact Function.apply_update (fun k (L : Module.End R W) ↦ L (v k))
    (fun _ ↦ LinearMap.id) i A j

/-- Permuting arguments transports the insertion sum, without symmetry assumptions. -/
lemma sumInserts_domDomCongr (T : (Fin n → W) →ₘₗ[R] Z) (A : Module.End R W)
    (σ : Equiv.Perm (Fin n)) :
    (T.domDomCongr σ).sumInserts A = (T.sumInserts A).domDomCongr σ := by
  ext v
  simp only [sumInserts_apply, domDomCongr_apply]
  refine Fintype.sum_equiv σ.symm _ _ fun i ↦ ?_
  exact congrArg T (by
    simpa only [Equiv.apply_symm_apply] using!
      update_comp_eq_of_injective v σ.injective (σ.symm i) (A (v i)))

end Inserts

/-- The linear equivalence between curried bilinear maps and two-slot tensors.
The first argument occupies slot zero. -/
@[expose] def ofBilinear {R : Type*} [CommSemiring R] {U Z : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid Z] [Module R Z] :
    (U →ₗ[R] U →ₗ[R] Z) ≃ₗ[R] (Fin 2 → U) →ₘₗ[R] Z :=
  ((LinearEquiv.refl R U).arrowCongr
    (ofSubsingletonₗ R (RingHom.id R) U Z (0 : Fin 1))).trans
      (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 2 ↦ U) Z).symm

/-- Evaluation of the uncurried bilinear map in slot order. -/
@[simp] lemma ofBilinear_apply {R : Type*} [CommSemiring R] {U Z : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid Z] [Module R Z]
    (B : U →ₗ[R] U →ₗ[R] Z) (v : Fin 2 → U) :
    ofBilinear B v = B (v 0) (v 1) := rfl

/-- The inverse equivalence evaluates on the ordered pair of arguments. -/
@[simp] lemma ofBilinear_symm_apply {R U Z : Type*} [CommSemiring R]
    [AddCommMonoid U] [Module R U] [AddCommMonoid Z] [Module R Z]
    (T : (Fin 2 → U) →ₘₗ[R] Z) (u v : U) : ofBilinear.symm T u v = T ![u, v] := by
  exact DFunLike.congr_fun (ofBilinear.apply_symm_apply T) ![u, v]

end MultilinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A fixed continuous linear change of coordinates in the target preserves and
reflects differentiability of a vector-valued map on a manifold. -/
lemma ContinuousLinearEquiv.comp_mdifferentiableAt_iff
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] (e : F ≃L[𝕜] G)
    {f : M → F} {x : M} :
    MDifferentiableAt I 𝓘(𝕜, G) (e ∘ f) x ↔ MDifferentiableAt I 𝓘(𝕜, F) f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.toContinuousLinearMap.mdifferentiableAt.comp x h⟩
  simpa only [ContinuousLinearEquiv.coe_coe, Function.comp_def, e.symm_apply_apply] using
    e.symm.toContinuousLinearMap.mdifferentiableAt.comp x h

/-- The manifold product rule for a varying multilinear form and varying arguments. -/
lemma HasMFDerivWithinAt.multilinear_apply
    {T : M → F [×n]→L[𝕜] 𝕜} {v : Fin n → M → F} {s : Set M} {x : M}
    {T' : E →L[𝕜] F [×n]→L[𝕜] 𝕜} {v' : Fin n → E →L[𝕜] F}
    (hT : HasMFDerivWithinAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) T s x T')
    (hv : ∀ i, HasMFDerivWithinAt I 𝓘(𝕜, F) (v i) s x (v' i)) :
    HasMFDerivWithinAt I 𝓘(𝕜) (fun y ↦ T y (v · y)) s x
      (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n ↦ F) 𝕜 (v · x) ∘L T' +
        ∑ i, (T x).toContinuousLinearMap (v · x) i ∘L v' i : E →L[𝕜] 𝕜) := by
  refine ⟨?_, ?_⟩
  · have hc := (ContinuousMultilinearMap.hasStrictFDerivAt_uncurry
      (T x, (v · x))).hasFDerivAt.continuousAt
    exact hc.tendsto.comp (hT.1.prodMk_nhds
      (tendsto_pi_nhds.mpr fun i ↦ (hv i).1))
  · simpa only [mfld_simps] using!
      hT.2.continuousMultilinearMap_apply (fun i ↦ (hv i).2)

/-- The differential of a multilinear evaluation within a set. -/
lemma mvfderivWithin_multilinear_apply
    {T : M → F [×n]→L[𝕜] 𝕜} {v : Fin n → M → F} {s : Set M} {x : M}
    (hs : UniqueMDiffWithinAt I s x) (hT : MDifferentiableWithinAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) T s x)
    (hv : ∀ i, MDiffAt[s] (v i) x) (u : TangentSpace I x) :
    mvfderivWithin I (fun y ↦ T y (v · y)) s x u =
      mvfderivWithin I T s x u (v · x) +
        ∑ i, T x (update (v · x) i (mvfderivWithin I (v i) s x u)) := by
  have h := (hT.hasMFDerivWithinAt.multilinear_apply
    (fun i ↦ (hv i).hasMFDerivWithinAt)).mfderivWithin hs
  have he (A : E →L[𝕜] 𝕜) (B : Fin n → E →L[𝕜] 𝕜) (w : E) :
      (A + ∑ i, B i) w = A w + ∑ i, B i w := by rw [add_apply, sum_apply]
  exact (DFunLike.congr_fun h u).trans (he
    (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n ↦ F) 𝕜 (v · x) ∘L
      (mfderivWithin I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) T s x : E →L[𝕜] F [×n]→L[𝕜] 𝕜))
    (fun i ↦ (T x).toContinuousLinearMap (v · x) i ∘L
      (mfderivWithin I 𝓘(𝕜, F) (v i) s x : E →L[𝕜] F)) u)

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

/-- Components of a tensor in a bundle trivialization, as one multilinear map on
the model fibre. -/
@[expose] def Bundle.Trivialization.tensorCoordinates (e : Trivialization F (π F V)) [e.IsLinear 𝕜]
    (T : Π x, (Fin n → V x) →ₘₗ[𝕜] 𝕜) (x : M) : F [×n]→L[𝕜] 𝕜 :=
  ⟨(T x).compLinearMap (fun _ ↦ (e.symmL 𝕜 x).toLinearMap),
    MultilinearMap.continuous_of_finiteDimensional _⟩

/-- In a finite dimensional model, scalar evaluations detect differentiability.
A finite family of evaluations on a basis admits a continuous linear left inverse. -/
lemma mdifferentiableAt_multilinear_iff {p : M} {g : M → F [×n]→L[𝕜] 𝕜} :
    MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) g p ↔
      ∀ a, MDifferentiableAt I 𝓘(𝕜) (fun y ↦ g y a) p := by
  constructor
  · exact fun h a ↦
      (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n ↦ F) 𝕜 a).mdifferentiableAt.comp p h
  intro h
  let b := Module.finBasis 𝕜 F
  let A : (F [×n]→L[𝕜] 𝕜) →ₗ[𝕜] ((Fin n → Fin (Module.finrank 𝕜 F)) → 𝕜) :=
    LinearMap.pi fun i ↦
      (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n ↦ F) 𝕜 (fun j ↦ b (i j))).toLinearMap
  have ha : Injective A := by
    intro T U he
    have hu : T.toMultilinearMap = U.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ ↦ b) fun i ↦ congrFun he i
    exact ContinuousMultilinearMap.ext fun v ↦ DFunLike.congr_fun hu v
  obtain ⟨B, hB⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  have he : B.toContinuousLinearMap ∘ (A ∘ g) = g :=
    funext fun y ↦ DFunLike.congr_fun hB (g y)
  have hd : MDifferentiableAt I 𝓘(𝕜, (Fin n → Fin (Module.finrank 𝕜 F)) → 𝕜)
      (A ∘ g) p := mdifferentiableAt_pi_space.mpr fun i ↦ h _
  exact he ▸ B.toContinuousLinearMap.mdifferentiableAt.comp p hd

namespace Bundle.Trivialization

variable [ContMDiffVectorBundle 1 F V I] {p : M} {T : Π y, (Fin n → V y) →ₘₗ[𝕜] 𝕜}

/-- A tensor is differentiable in a frame iff it evaluates differentiably on
every tuple of differentiable sections. This includes the empty tuple. -/
lemma mdifferentiableAt_tensorCoordinates_iff_apply (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] (hp : p ∈ e.baseSet) :
    MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) (e.tensorCoordinates T) p ↔
      ∀ w : Fin n → Π y, V y, (∀ i, MDiffAt (T% (w i)) p) →
        MDifferentiableAt I 𝓘(𝕜) (fun y ↦ T y (w · y)) p := by
  constructor
  · intro h w hw
    have hd := h.mdifferentiableWithinAt (s := Set.univ)
    have h₁ := hd.hasMFDerivWithinAt.multilinear_apply fun i ↦
      (e.mdifferentiableAt_continuousLinearMapAt_section hp (hw i)).mdifferentiableWithinAt
        |>.hasMFDerivWithinAt
    refine (mdifferentiableWithinAt_univ.mp h₁.mdifferentiableWithinAt).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hp] with y hy
    exact congrArg (T y) (funext fun i ↦ (e.symmL_continuousLinearMapAt hy (w i y)).symm)
  intro h
  refine mdifferentiableAt_multilinear_iff.mpr fun a ↦ ?_
  exact h (fun i y ↦ e.symmL 𝕜 y (a i)) fun i ↦
    ((e.contMDiffOn_symmL_const (I := I) (n := 1) (a i)).contMDiffAt
      (e.open_baseSet.mem_nhds hp)).mdifferentiableAt one_ne_zero

/-- Differentiability of a tensor is independent of the admissible frame. -/
lemma mdifferentiableAt_tensorCoordinates_iff (e e' : Trivialization F (π F V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    (hp : p ∈ e.baseSet) (hp' : p ∈ e'.baseSet) :
    MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) (e.tensorCoordinates T) p ↔
      MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) (e'.tensorCoordinates T) p :=
  (e.mdifferentiableAt_tensorCoordinates_iff_apply hp).trans
    (e'.mdifferentiableAt_tensorCoordinates_iff_apply hp').symm

end Bundle.Trivialization

namespace CovariantDerivative

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [ContMDiffVectorBundle 1 F V I]

variable (I F V) in
omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I] in
/-- Without regularity constraints every vector bundle admits a connection.
Use the flat derivative of the preferred frame separately at each point. -/
lemma nonempty : Nonempty (CovariantDerivative I F V) := by
  refine ⟨⟨fun σ x ↦ (trivializationAt F V x).flatCovariantDerivative I σ x, ?_⟩⟩
  have h := Trivialization.isCovariantDerivativeOn_flatCovariantDerivative_trivializationAt
    (I := I) (F := F) (V := V)
  exact ⟨fun {_ _ x} hu hv _ ↦ (h x).add hu hv rfl,
    fun {_ _ x} hu hf _ ↦ (h x).leibniz hu hf rfl⟩

section Intrinsic

variable (cov : CovariantDerivative I F V)
  {T : Π y, (Fin n → V y) →ₘₗ[𝕜] 𝕜} {p : M}

/-- The intrinsic Leibniz rule defining the derivative of a tensor at a point.
It includes differentiability of every scalar evaluation on test sections. -/
@[expose] def HasTensorDerivAt (T : Π y, (Fin n → V y) →ₘₗ[𝕜] 𝕜) (p : M)
    (D : TangentSpace I p →ₗ[𝕜] (Fin n → V p) →ₘₗ[𝕜] 𝕜) : Prop :=
  ∀ w : Fin n → Π y, V y, (∀ i, MDiffAt (T% (w i)) p) →
    MDifferentiableAt I 𝓘(𝕜) (fun y ↦ T y (w · y)) p ∧
    ∀ u, D u (w · p) = mvfderiv I (fun y ↦ T y (w · y)) p u -
      ∑ i, T p (update (w · p) i (cov (w i) p u))

variable {cov} in
omit [VectorBundle 𝕜 F V] [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  [ContMDiffVectorBundle 1 F V I] in
/-- Sections with prescribed values separate derivatives of tensors. -/
lemma HasTensorDerivAt.unique
    {D D' : TangentSpace I p →ₗ[𝕜] (Fin n → V p) →ₘₗ[𝕜] 𝕜}
    (h : cov.HasTensorDerivAt T p D) (h' : cov.HasTensorDerivAt T p D') : D = D' := by
  ext u v
  let w := fun i ↦ FiberBundle.extend F (v i)
  have hw (i) : MDiffAt (T% (w i)) p := FiberBundle.mdifferentiableAt_extend ..
  have he : (w · p) = v := funext fun _ ↦ FiberBundle.extend_apply_self ..
  rw [← he, (h w hw).2, (h' w hw).2]

/-- Every admissible frame gives a witness for the intrinsic Leibniz rule. -/
lemma exists_hasTensorDerivAt (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (hp : p ∈ e.baseSet)
    (hT : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) (e.tensorCoordinates T) p) :
    ∃ D, cov.HasTensorDerivAt T p D ∧ ∀ u v,
      D u v = mvfderiv I (e.tensorCoordinates T) p u (fun i ↦ e.continuousLinearMapAt 𝕜 p (v i)) -
        ∑ i, T p (update v i (localConnectionForm I e cov.isCovariantDerivativeOn p (v i) u)) := by
  let Γ := localConnectionForm I e cov.isCovariantDerivativeOn p
  let A : TangentSpace I p →ₗ[𝕜] Module.End 𝕜 (V p) :=
    LinearMap.flip ((ContinuousLinearMap.coeLM 𝕜).comp Γ.toLinearMap)
  let dT := mvfderiv I (e.tensorCoordinates T) p
  let D :=
    (MultilinearMap.compLinearMapₗ (fun _ ↦ (e.continuousLinearMapAt 𝕜 p).toLinearMap)).comp
      (ContinuousMultilinearMap.toMultilinearMapLinear.comp dT.toLinearMap) -
      (T p).sumInserts.comp A
  have he (u : TangentSpace I p) (v : Fin n → V p) :
      D u v = dT u (fun i ↦ e.continuousLinearMapAt 𝕜 p (v i)) -
        ∑ i, T p (update v i (Γ (v i) u)) := by
    simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, sub_apply,
      MultilinearMap.sumInserts_apply]
    rfl
  refine ⟨D, fun w hw ↦ ⟨(e.mdifferentiableAt_tensorCoordinates_iff_apply hp).mp hT w hw,
    fun u ↦ ?_⟩, he⟩
  let b := fun i y ↦ e.continuousLinearMapAt 𝕜 y (w i y)
  have hb (i) : MDifferentiableAt I 𝓘(𝕜, F) (b i) p :=
    e.mdifferentiableAt_continuousLinearMapAt_section hp (hw i)
  have h : (fun y ↦ T y (w · y)) =ᶠ[𝓝 p] fun y ↦ e.tensorCoordinates T y (b · y) := by
    filter_upwards [e.open_baseSet.mem_nhds hp] with y hy
    exact congrArg (T y) (funext fun i ↦ (e.symmL_continuousLinearMapAt hy (w i y)).symm)
  have h₁ (i : Fin n) (z : F) :
      e.tensorCoordinates T p (update (b · p) i z) =
        T p (update (w · p) i (e.symmL 𝕜 p z)) := by
    have h₂ : (e.symmL 𝕜 p) ∘ (b · p) = (w · p) :=
      funext fun j ↦ e.symmL_continuousLinearMapAt hp _
    exact congrArg (T p) ((Function.comp_update (e.symmL 𝕜 p) (b · p) i z).trans (by rw [h₂]))
  have h₂ := mvfderivWithin_multilinear_apply (uniqueMDiffWithinAt_univ I (x := p))
    hT.mdifferentiableWithinAt (fun i ↦ (hb i).mdifferentiableWithinAt) u
  simp only [mvfderivWithin_univ, h₁] at h₂
  have hc (i) : cov (w i) p u = e.symmL 𝕜 p (mvfderiv I (b i) p u) + Γ (w i p) u := by
    rw [eq_flatCovariantDerivative_add_localConnectionForm e cov.isCovariantDerivativeOn hp
      (hw i)]
    rfl
  rw [he, h.mvfderiv_eq, h₂]
  simp only [hc, MultilinearMap.map_update_add, Finset.sum_add_distrib]
  unfold b dT
  abel

open Classical in
/-- The derivative specified by evaluation on differentiable sections in every rank.
As for the induced Hom connection, non-differentiable inputs have derivative zero. -/
@[expose] def tensor (T : Π x, (Fin n → V x) →ₘₗ[𝕜] 𝕜) (x : M) :
    TangentSpace I x →ₗ[𝕜] (Fin n → V x) →ₘₗ[𝕜] 𝕜 :=
  if h : ∃ D, cov.HasTensorDerivAt T x D then h.choose else 0

variable {cov} in
omit [VectorBundle 𝕜 F V] [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  [ContMDiffVectorBundle 1 F V I] in
/-- A witness of the Leibniz rule computes the derivative. -/
lemma HasTensorDerivAt.tensor_eq {D : TangentSpace I p →ₗ[𝕜] (Fin n → V p) →ₘₗ[𝕜] 𝕜}
    (h : cov.HasTensorDerivAt T p D) : cov.tensor T p = D := by
  have hex : ∃ D, cov.HasTensorDerivAt T p D := ⟨D, h⟩
  rw [tensor, dite_eq_left hex]
  exact hex.choose_spec.unique h

/-- The intrinsic derivative evaluated in any frame containing the point. -/
lemma tensor_apply_of_mem_baseSet (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (hp : p ∈ e.baseSet)
    (hT : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) (e.tensorCoordinates T) p)
    (u : TangentSpace I p) (v : Fin n → V p) :
    cov.tensor T p u v =
      mvfderiv I (e.tensorCoordinates T) p u (fun i ↦ e.continuousLinearMapAt 𝕜 p (v i)) -
        ∑ i, T p (update v i (localConnectionForm I e cov.isCovariantDerivativeOn p (v i) u)) := by
  obtain ⟨D, hD, he⟩ := cov.exists_hasTensorDerivAt e hp hT
  rw [hD.tensor_eq, he]

/-- Failure of differentiability in any admissible frame gives the Hom default. -/
lemma tensor_eq_zero_of_not_mdifferentiableAt
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] (hp : p ∈ e.baseSet)
    (hT : ¬ MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) (e.tensorCoordinates T) p) :
    cov.tensor T p = 0 := by
  rw [tensor, dite_eq_right]
  rintro ⟨D, hD⟩
  exact hT ((e.mdifferentiableAt_tensorCoordinates_iff_apply hp).mpr fun w hw ↦ (hD w hw).1)

/-- Preferred-frame computation on differentiable inputs. -/
lemma tensor_apply
    (hT : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates T) p)
    (u : TangentSpace I p) (v : Fin n → V p) :
    cov.tensor T p u v =
      let e := trivializationAt F V p
      mvfderiv I (e.tensorCoordinates T) p u (fun i ↦ e.continuousLinearMapAt 𝕜 p (v i)) -
        ∑ i, T p (update v i (localConnectionForm I e cov.isCovariantDerivativeOn p (v i) u)) :=
  cov.tensor_apply_of_mem_baseSet _ (FiberBundle.mem_baseSet_trivializationAt F V p) hT u v

open Classical in
/-- Total computation in a local frame, including the default value when
there is no derivative. The whole formula is conditional, because the
connection correction alone can be nonzero on such a germ. -/
lemma tensor_apply_ite (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (hp : p ∈ e.baseSet) (u : TangentSpace I p) (v : Fin n → V p) :
    cov.tensor T p u v =
      if MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) (e.tensorCoordinates T) p then
        mvfderiv I (e.tensorCoordinates T) p u (fun i ↦ e.continuousLinearMapAt 𝕜 p (v i)) -
          ∑ i, T p (update v i (localConnectionForm I e cov.isCovariantDerivativeOn p (v i) u))
      else 0 := by
  split
  · exact cov.tensor_apply_of_mem_baseSet e hp ‹_› u v
  · rw [cov.tensor_eq_zero_of_not_mdifferentiableAt e hp ‹_›]
    rfl

/-- Equality of germs suffices, even when neither field is differentiable. -/
lemma tensor_congr_of_eventuallyEq {U : Π y, (Fin n → V y) →ₘₗ[𝕜] 𝕜}
    (h : ∀ᶠ y in 𝓝 p, T y = U y) : cov.tensor T p = cov.tensor U p := by
  let e := trivializationAt F V p
  have hp := FiberBundle.mem_baseSet_trivializationAt F V p
  have he : e.tensorCoordinates T =ᶠ[𝓝 p] e.tensorCoordinates U := by
    filter_upwards [h] with y hy
    ext v
    simp [Trivialization.tensorCoordinates, hy]
  by_cases hd : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) (e.tensorCoordinates T) p
  · ext u v
    rw [cov.tensor_apply_of_mem_baseSet e hp hd,
      cov.tensor_apply_of_mem_baseSet e hp (hd.congr_of_eventuallyEq he.symm), he.mvfderiv_eq,
      h.self_of_nhds]
  · rw [cov.tensor_eq_zero_of_not_mdifferentiableAt e hp hd,
      cov.tensor_eq_zero_of_not_mdifferentiableAt e hp
        (fun hU ↦ hd (hU.congr_of_eventuallyEq he))]

omit [VectorBundle 𝕜 F V] [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  [ContMDiffVectorBundle 1 F V I] in
/-- The derivative of the zero tensor vanishes in all ranks. -/
@[simp] lemma tensor_zero (n : ℕ) (p : M) :
    cov.tensor (0 : Π y, (Fin n → V y) →ₘₗ[𝕜] 𝕜) p = 0 := by
  apply HasTensorDerivAt.tensor_eq
  intro w _
  refine ⟨mdifferentiableAt_const (c := (0 : 𝕜)), fun u ↦ ?_⟩
  simp [mvfderiv_const]

end Intrinsic

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : N → M} {s : Set N} {x : N} {T : Π y, (Fin n → V y) →ₘₗ[𝕜] 𝕜}
  {v : Fin n → Π y, V (f y)}

/-- **Leibniz rule along a map**. The first term differentiates the tensor and
each summand differentiates one of the vectors along the map. -/
lemma mvfderivWithin_tensor_apply (cov : CovariantDerivative I F V)
    (hs : UniqueMDiffWithinAt J s x) (hf : MDifferentiableWithinAt J I f s x)
    (hT : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V (f x)).tensorCoordinates T) (f x))
    (hv : ∀ i, MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, v i y⟩ : TotalSpace F V)) s x) (u : TangentSpace J x) :
    MDifferentiableWithinAt J 𝓘(𝕜) (fun y ↦ T (f y) (v · y)) s x ∧
    mvfderivWithin J (fun y ↦ T (f y) (v · y)) s x u =
      cov.tensor T (f x) (mfderivWithin J I f s x u) (v · x) +
        ∑ i, T (f x) (update (v · x) i (cov.pullbackWithin J f s (v i) x u)) := by
  let e := trivializationAt F V (f x)
  let a := e.tensorCoordinates T ∘ f
  let b := fun i y ↦ e.continuousLinearMapAt 𝕜 (f y) (v i y)
  have ha : MDifferentiableWithinAt J 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) a s x :=
    hT.comp_mdifferentiableWithinAt x hf
  have hb (i) : MDifferentiableWithinAt J 𝓘(𝕜, F) (b i) s x :=
    Trivialization.mdifferentiableWithinAt_continuousLinearMapAt_trivializationAt (hv i)
  have hx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V (f x)
  have he (y) (hy : f y ∈ e.baseSet) : T (f y) (v · y) = a y (b · y) :=
    congrArg (T (f y)) (funext fun i ↦ (e.symmL_continuousLinearMapAt hy (v i y)).symm)
  have h : (fun y ↦ T (f y) (v · y)) =ᶠ[𝓝[s] x] fun y ↦ a y (b · y) := by
    filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds hx)] with y hy using he y hy
  refine ⟨(ha.hasMFDerivWithinAt.multilinear_apply fun i ↦
    (hb i).hasMFDerivWithinAt).mdifferentiableWithinAt.congr_of_eventuallyEq h (he x hx), ?_⟩
  rw [h.mvfderivWithin_eq (he x hx), mvfderivWithin_multilinear_apply hs ha hb,
    cov.tensor_apply hT]
  have h₁ (i : Fin n) (w : F) :
      a x (update (b · x) i w) = T (f x) (update (v · x) i (e.symmL 𝕜 (f x) w)) := by
    have h₂ : (e.symmL 𝕜 (f x)) ∘ (b · x) = (v · x) :=
      funext fun j ↦ e.symmL_continuousLinearMapAt hx _
    exact congrArg (T (f x)) ((Function.comp_update (e.symmL 𝕜 (f x)) (b · x) i w).trans
      (by rw [h₂]))
  simp only [pullbackWithin_eq_localConnectionForm, add_apply,
    ContinuousLinearMap.comp_apply, MultilinearMap.map_update_add, Finset.sum_add_distrib, h₁]
  unfold a
  rw [mvfderiv_comp_mfderivWithin x hT hf hs, ContinuousLinearMap.comp_apply]
  unfold b e
  abel

/-- Tensorial evaluation on test sections. In particular the expression on the right
depends only on the values of the sections at the point. -/
lemma tensor_apply_section (cov : CovariantDerivative I F V)
    {p : M} {w : Fin n → Π y, V y}
    (hT : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates T) p)
    (hw : ∀ i, MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (T% (w i)) p)
    (u : TangentSpace I p) :
    cov.tensor T p u (w · p) = mvfderiv I (fun y ↦ T y (w · y)) p u -
      ∑ i, T p (update (w · p) i (cov (w i) p u)) := by
  obtain ⟨D, hD, -⟩ := cov.exists_hasTensorDerivAt _
    (FiberBundle.mem_baseSet_trivializationAt F V p) hT
  rw [hD.tensor_eq]
  exact (hD w hw).2 u

section Operations

variable (cov : CovariantDerivative I F V) {p : M}
  {U : Π y, (Fin n → V y) →ₘₗ[𝕜] 𝕜}

/-- A differentiable tensor satisfies the defining evaluation law. -/
lemma hasTensorDerivAt
    (hT : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates T) p) :
    cov.HasTensorDerivAt T p (cov.tensor T p) := by
  obtain ⟨D, hD, -⟩ := cov.exists_hasTensorDerivAt _
    (FiberBundle.mem_baseSet_trivializationAt F V p) hT
  rw [hD.tensor_eq]
  exact hD

/-- Additivity on differentiable germs. -/
lemma tensor_add
    (hT : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates T) p)
    (hU : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates U) p) :
    cov.tensor (T + U) p = cov.tensor T p + cov.tensor U p := by
  apply HasTensorDerivAt.tensor_eq
  intro w hw
  obtain ⟨ht, ht'⟩ := cov.hasTensorDerivAt hT w hw
  obtain ⟨hu, hu'⟩ := cov.hasTensorDerivAt hU w hw
  refine ⟨ht.add hu, fun u ↦ ?_⟩
  simp only [Pi.add_apply, LinearMap.add_apply, add_apply, ht', hu',
    mvfderiv_fun_add ht hu, Finset.sum_add_distrib]
  abel

/-- The Leibniz rule for a scalar function times a tensor. -/
lemma tensor_smul {a : M → 𝕜} (ha : MDiffAt a p)
    (hT : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates T) p) :
    cov.tensor (a • T) p = a p • cov.tensor T p + (mvfderiv I a p).toLinearMap.smulRight (T p) := by
  apply HasTensorDerivAt.tensor_eq
  intro w hw
  obtain ⟨ht, ht'⟩ := cov.hasTensorDerivAt hT w hw
  refine ⟨ha.smul ht, fun u ↦ ?_⟩
  simp only [Pi.smul_apply', LinearMap.add_apply, LinearMap.smul_apply, add_apply, smul_apply,
    LinearMap.smulRight_apply, ht', mvfderiv_fun_smul ha ht, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe, Finset.smul_sum, smul_sub]
  abel

/-- Rank zero has no connection term. -/
lemma tensor_zero_slots {S : Π y, (Fin 0 → V y) →ₘₗ[𝕜] 𝕜}
    (hS : MDifferentiableAt I 𝓘(𝕜, F [×0]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates S) p) (u : TangentSpace I p) :
    cov.tensor S p u 0 = mvfderiv I (fun y ↦ S y 0) p u := by
  have h := (cov.hasTensorDerivAt hS 0 (fun i ↦ Fin.elim0 i)).2 u
  rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
  exact h

/-- Currying one argument gives the Hom connection rule in every positive rank. -/
lemma tensor_curryLeft {S : Π y, (Fin (n + 1) → V y) →ₘₗ[𝕜] 𝕜} {w : Π y, V y}
    (hS : MDifferentiableAt I 𝓘(𝕜, F [×n + 1]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates S) p)
    (hw : MDiffAt (T% w) p) (u : TangentSpace I p) :
    (cov.tensor S p u).curryLeft (w p) =
      cov.tensor (fun y ↦ (S y).curryLeft (w y)) p u - (S p).curryLeft (cov w p u) := by
  let R := fun y ↦ (S y).curryLeft (w y)
  have hc : cov.HasTensorDerivAt R p
      (LinearMap.flip ((multilinearCurryLeftEquiv (RingHom.id 𝕜)
        (fun _ : Fin (n + 1) ↦ V p) 𝕜).toLinearMap.comp (cov.tensor S p)) (w p) +
          (S p).curryLeft.comp (cov w p).toLinearMap) := by
    intro z hz
    let W := Fin.cons (α := fun _ : Fin (n + 1) ↦ Π y, V y) w z
    have hW (i) : MDiffAt (T% (W i)) p := by
      cases i using Fin.cases with
      | zero => exact hw
      | succ i => exact hz i
    have he (y) : (W · y) = Fin.cons (α := fun _ ↦ V y) (w y) (z · y) := by
      funext i
      cases i using Fin.cases <;> rfl
    obtain ⟨hd, hd'⟩ := cov.hasTensorDerivAt hS W hW
    simp only [he] at hd hd'
    refine ⟨hd, fun v ↦ ?_⟩
    have hv := hd' v
    rw [Fin.sum_univ_succ, Fin.update_cons_zero] at hv
    simp only [W, Fin.cons_zero, Fin.cons_succ, ← Fin.cons_update] at hv
    exact (congrArg (· + S p (Fin.cons (α := fun _ ↦ V p) (cov w p v) (z · p))) hv).trans (by
      simp only [R, MultilinearMap.curryLeft_apply]
      abel)
  rw [hc.tensor_eq, LinearMap.add_apply]
  exact (add_sub_cancel_right _ _).symm

end Operations

/-- Covariant differentiation commutes with every permutation of the arguments. -/
lemma tensor_domDomCongr (cov : CovariantDerivative I F V) {p : M}
    (u : TangentSpace I p) (σ : Equiv.Perm (Fin n)) :
    cov.tensor (fun y ↦ (T y).domDomCongr σ) p u = (cov.tensor T p u).domDomCongr σ := by
  let L := (ContinuousMultilinearMap.domDomCongrₗᵢ 𝕜 F 𝕜 σ).toContinuousLinearEquiv
  by_cases hT : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates T) p
  case neg =>
    have hn := mt (L.comp_mdifferentiableAt_iff (I := I) (x := p)
      (f := (trivializationAt F V p).tensorCoordinates T)).mp hT
    have hp := FiberBundle.mem_baseSet_trivializationAt F V p
    rw [cov.tensor_eq_zero_of_not_mdifferentiableAt _ hp (T := fun y ↦ (T y).domDomCongr σ) hn,
      cov.tensor_eq_zero_of_not_mdifferentiableAt _ hp hT]
    rfl
  have hσ : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates (fun y ↦ (T y).domDomCongr σ)) p :=
    L.toContinuousLinearMap.mdifferentiableAt.comp p hT
  ext a
  let w := fun i ↦ FiberBundle.extend F (a i)
  have hw (i) : MDiffAt (T% (w i)) p := FiberBundle.mdifferentiableAt_extend ..
  have hw' : (w · p) = a := funext fun _ ↦ FiberBundle.extend_apply_self ..
  rw [← hw', MultilinearMap.domDomCongr_apply, cov.tensor_apply_section hσ hw,
    cov.tensor_apply_section hT (fun i ↦ hw (σ i))]
  refine congrArg (_ - ·) (Fintype.sum_equiv σ.symm _ _ fun i ↦ ?_)
  simp only [MultilinearMap.domDomCongr_apply, Equiv.apply_symm_apply]
  exact congrArg (T p) (by
    simpa only [Equiv.apply_symm_apply] using!
      update_comp_eq_of_injective (w · p) σ.injective (σ.symm i) (cov (w i) p u))


section Hom

open FiberBundle ContinuousLinearMap

variable {p : M} {α : Π y, V y →L[𝕜] 𝕜} {B : Π y, V y →L[𝕜] V y →L[𝕜] 𝕜}

omit [ContMDiffVectorBundle 1 F V I] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- In rank one, differentiability of tensor components is precisely differentiability
of the dual section. The identification works in both directions. -/
lemma mdifferentiableAt_tensorCoordinates_one_iff :
    MDifferentiableAt I 𝓘(𝕜, F [×1]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates
        (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id 𝕜) _ _ (0 : Fin 1)
          (α y).toLinearMap)) p ↔
      MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] 𝕜)
        (E := fun y ↦ V y →L[𝕜] 𝕜) y (α y)) p := by
  let L := (ContinuousMultilinearMap.ofSubsingletonₗᵢ 𝕜 F (0 : Fin 1)
    (G' := 𝕜)).toContinuousLinearEquiv
  let a := fun y ↦ inCoordinates F V 𝕜 (Trivial M 𝕜) p y p y (α y)
  have he : (trivializationAt F V p).tensorCoordinates
      (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id 𝕜) _ _ (0 : Fin 1)
        (α y).toLinearMap) = L ∘ a := by
    funext y
    ext v
    suffices α y ((trivializationAt F V p).symmL 𝕜 y (v 0)) = a y (v 0) from this
    simp [a, inCoordinates]
  rw [he, mdifferentiableAt_hom_bundle]
  exact L.comp_mdifferentiableAt_iff.trans
    ⟨fun h ↦ ⟨mdifferentiableAt_id, h⟩, fun h ↦ h.2⟩

omit [ContMDiffVectorBundle 1 F V I] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- Differentiability of a two-slot tensor in components agrees with differentiability
as a section of the iterated Hom bundle. -/
lemma mdifferentiableAt_tensorCoordinates_two_iff :
    MDifferentiableAt I 𝓘(𝕜, F [×2]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates
        (fun y ↦ MultilinearMap.ofBilinear (B y).toLinearMap₁₂)) p ↔
      MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] 𝕜)
        (E := fun y ↦ V y →L[𝕜] V y →L[𝕜] 𝕜) y (B y)) p := by
  let L := ((ContinuousLinearEquiv.refl 𝕜 F).arrowCongr
    (ContinuousMultilinearMap.ofSubsingletonₗᵢ 𝕜 F (0 : Fin 1)
      (G' := 𝕜)).toContinuousLinearEquiv).trans
    (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin 2 ↦ F) 𝕜).symm.toContinuousLinearEquiv
  let b := fun y ↦ inCoordinates F V (F →L[𝕜] 𝕜) (fun y ↦ V y →L[𝕜] 𝕜) p y p y (B y)
  have he : (trivializationAt F V p).tensorCoordinates
      (fun y ↦ MultilinearMap.ofBilinear (B y).toLinearMap₁₂) =ᶠ[𝓝 p] L ∘ b := by
    filter_upwards [(trivializationAt F V p).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V p)] with y hy
    ext v
    suffices B y ((trivializationAt F V p).symmL 𝕜 y (v 0))
        ((trivializationAt F V p).symmL 𝕜 y (v 1)) = b y (v 0) (v 1) from this
    unfold b
    rw [inCoordinates_apply_eq₂ hy hy (by simp)]
    simp [Trivialization.symmL_apply _ hy]
  rw [mdifferentiableAt_hom_bundle]
  have hl := ContinuousLinearEquiv.comp_mdifferentiableAt_iff
    (I := I) (f := b) (x := p) (F := F →L[𝕜] F →L[𝕜] 𝕜) (G := F [×2]→L[𝕜] 𝕜) L
  exact ⟨fun h ↦ ⟨mdifferentiableAt_id, hl.mp (h.congr_of_eventuallyEq he.symm)⟩,
    fun h ↦ (hl.mpr h.2).congr_of_eventuallyEq he⟩

/-- On one-forms the tensor derivative is the dual connection induced by the
given connection and the trivial scalar connection. -/
lemma tensor_one_eq_homBundle (cov : CovariantDerivative I F V)
    (u : TangentSpace I p) :
    cov.tensor (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id 𝕜) _ _ (0 : Fin 1)
        (α y).toLinearMap) p u =
      MultilinearMap.ofSubsingleton (RingHom.id 𝕜) _ _ 0
        (cov.homBundle (trivial I M 𝕜) α p u).toLinearMap := by
  by_cases hα : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] 𝕜)
      (E := fun y ↦ V y →L[𝕜] 𝕜) y (α y)) p
  case neg =>
    have hn := mt (mdifferentiableAt_tensorCoordinates_one_iff (I := I)).mp hα
    rw [cov.tensor_eq_zero_of_not_mdifferentiableAt _
      (mem_baseSet_trivializationAt F V p) hn]
    ext v
    simp [homBundle, IsCovariantDerivativeOn.homBundleAt, hα]
  ext v
  let w := fun i ↦ FiberBundle.extend F (v i)
  have hw (i) : MDiffAt (T% (w i)) p := mdifferentiableAt_extend ..
  have hw' : (w · p) = v := funext fun _ ↦ extend_apply_self ..
  rw [← hw', cov.tensor_apply_section (mdifferentiableAt_tensorCoordinates_one_iff.mpr hα) hw,
    Fin.sum_univ_one]
  suffices mvfderiv I (fun y ↦ α y (w 0 y)) p u -
      α p (update (w · p) 0 (cov (w 0) p u) 0) =
      cov.homBundle (trivial I M 𝕜) α p u (w 0 p) from this
  rw [update_self, cov.homBundle_apply (trivial I M 𝕜) hα (hw 0), trivial_apply]

/-- On bilinear forms the two covariant slots are the two successive applications of
the Hom connection, with the original argument order. -/
lemma tensor_two_eq_homBundle (cov : CovariantDerivative I F V)
    (u : TangentSpace I p) :
    cov.tensor (fun y ↦ MultilinearMap.ofBilinear (B y).toLinearMap₁₂) p u =
      MultilinearMap.ofBilinear
        (cov.homBundle (cov.homBundle (trivial I M 𝕜)) B p u).toLinearMap₁₂ := by
  by_cases hB : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] 𝕜)
      (E := fun y ↦ V y →L[𝕜] V y →L[𝕜] 𝕜) y (B y)) p
  case neg =>
    have hn := mt (mdifferentiableAt_tensorCoordinates_two_iff (I := I)).mp hB
    rw [cov.tensor_eq_zero_of_not_mdifferentiableAt _
      (mem_baseSet_trivializationAt F V p) hn]
    ext v
    simp [homBundle, IsCovariantDerivativeOn.homBundleAt, hB]
  ext v
  let w := fun i ↦ FiberBundle.extend F (v i)
  have hw (i) : MDiffAt (T% (w i)) p := mdifferentiableAt_extend ..
  have hw' : (w · p) = v := funext fun _ ↦ extend_apply_self ..
  rw [← hw', cov.tensor_apply_section (mdifferentiableAt_tensorCoordinates_two_iff.mpr hB) hw,
    Fin.sum_univ_two]
  simp only [MultilinearMap.ofBilinear_apply, toLinearMap₁₂_apply_apply_apply, update_self,
    update_of_ne zero_ne_one, update_of_ne one_ne_zero,
    cov.homBundle_homBundle_apply cov (trivial I M 𝕜) hB (hw 0) (hw 1), trivial_apply,
    ← sub_sub]

end Hom

end CovariantDerivative
