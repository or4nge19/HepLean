/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Density.Defs
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Orientation.FrameSign

/-!
# Densities on a module

A `χ`-density on a `K`-module `V` (`Module.Density χ V W ι`, defined in
`PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Density.Defs`) is a function of frames `ι → V`
that
scales by `χ (det L)` and vanishes off the bases.

## i. Overview

This file proves that the densities form a line
when `V` has a basis indexed by `ι` and are `0` otherwise, and develops pullbacks, products and
ratios for every character, then the orientation, top-form and bilinear-form densities, the
pointwise norm and the polar decomposition for `χ = |·|`.

* `Module.Density.evalEquiv`: evaluation at a basis, a linear equivalence onto `W`.
* `Module.Density.domDomCongrₗ`, `Module.Density.comapₗ`: reindexing and pullback, linearly.
* `Module.Density.smulRight`: the vector-valued density `b ↦ μ b • w`.
* `Module.Density.orientationEquiv`: top-degree alternating maps are densities, against any
  orientation (Bourbaki, *Variétés* 10.3.3).
* `MulChar.absRpow s`: the character `x ↦ |x| ^ s` of the `s`-densities (`MulChar.absRpow_one`:
  the `1`-densities are the densities); the modulus of a locally compact field is
  `MeasureTheory.modulusChar`.

## ii. Key results

* `Module.Density.apply_eq_det_smul`, `Module.Density.ext_basis`: `ρ b = χ (e.det b) • ρ e`, so a
  density is determined by its value on one basis.
* `Module.Density.eq_zero_of_isEmpty`: without a basis indexed by `ι` the only density is `0`; no
  index type carries junk densities.
* `Module.Density.comap_apply`, `Module.Density.prod_apply_sumElim`: pullback and product; the
  product does not depend on the bases that define it (`Module.Density.prod_eq_ofBasis`) and is
  bilinear (`Module.Density.add_prod`, `Module.Density.smul_prod`, …).
* `Module.Density.ratio_smul_self`: `σ = (σ / ρ) • ρ` for `ρ ≠ 0`.
* `Module.Density.ofTwisted_eq`: a twisted form gives the same density against every orientation.
* `Module.Density.unit_eq`, `Module.Density.unit_smul_normDensity`: the direction of a density
  does not depend on the frame, and `ρ b = ρ.normDensity b • ρ.unit`.
* `Module.Density.ofBilin_apply`: the volume density of a bilinear form is
  `b ↦ √|det (g (b i) (b j))|` (O'Neill 7.19), and it vanishes exactly for a degenerate form
  (`Module.Density.ofBilin_eq_zero_iff`).
* `Orientation.toSignDensity_injective`, `AlternatingMap.toDensity_apply`: an orientation is a
  sign-density of value `± 1` on bases; top forms are `id`-densities.

Beats Bourbaki's densities (*Variétés* 10.1.5, real or over a locally compact field through
`mod`) by allowing any multiplicative character of any commutative ring and values in any module;
beats the real densities read on arbitrary frames by having no junk index type: every statement
here holds for every `ι`, with no rank hypothesis.

## iii. Table of contents

- A. Densities on a module

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1.5, 10.2.6,
  10.3.3, 10.4.2–10.4.4.
* S. Lang, *Differential and Riemannian Manifolds*, X §1, XI §4 and XIII §3.
* B. O'Neill, *Semi-Riemannian Geometry*, 7.18–7.19.
-/

/-!
## A. Densities on a module
-/

@[expose] public section

open Module

noncomputable section

namespace Module.Density

variable {K : Type*} [CommRing K] {V ι : Type*} [AddCommGroup V] [Module K V]

section Basic

variable {R : Type*} [CommMonoidWithZero R] {χ : MulChar K R} {W : Type*} [Zero W] [SMul R W]

@[simp]
lemma toFun_eq_coe (ρ : Module.Density χ V W ι) : ρ.toFun = ⇑ρ :=
  rfl

@[simp]
lemma coe_mk (f : (ι → V) → W) (h h') : ⇑(⟨f, h, h'⟩ : Module.Density χ V W ι) = f :=
  rfl

@[ext]
lemma ext {ρ σ : Module.Density χ V W ι} (h : ∀ b, ρ b = σ b) : ρ = σ :=
  DFunLike.ext _ _ h

lemma coe_injective :
    Function.Injective (DFunLike.coe : Module.Density χ V W ι → (ι → V) → W) :=
  DFunLike.coe_injective

@[norm_cast]
lemma coe_inj {ρ σ : Module.Density χ V W ι} : ⇑ρ = ⇑σ ↔ ρ = σ :=
  DFunLike.coe_fn_eq

/-- A frame on which a density does not vanish is a basis. -/
lemma linearIndependent_and_span_eq_top_of_apply_ne_zero (ρ : Module.Density χ V W ι)
    {b : ι → V} (hb : ρ b ≠ 0) :
    LinearIndependent K b ∧ Submodule.span K (Set.range b) = ⊤ :=
  not_not.1 (mt ρ.map_eq_zero_of_not_basis hb)

/-- A density vanishes on linearly dependent frames. -/
lemma map_eq_zero_of_not_linearIndependent (ρ : Module.Density χ V W ι) {b : ι → V}
    (hb : ¬LinearIndependent K b) : ρ b = 0 :=
  ρ.map_eq_zero_of_not_basis fun h ↦ hb h.1

/-- A frame on which a density does not vanish is the frame of a basis. -/
lemma exists_basis_coe_eq_of_apply_ne_zero (ρ : Module.Density χ V W ι) {b : ι → V}
    (hb : ρ b ≠ 0) : ∃ e : Basis ι K V, ⇑e = b :=
  ⟨Basis.mk (ρ.linearIndependent_and_span_eq_top_of_apply_ne_zero hb).1
    (ρ.linearIndependent_and_span_eq_top_of_apply_ne_zero hb).2.ge, Basis.coe_mk _ _⟩

/-- A density scales by `χ (det L)` along an invertible map `L`, read as a linear equivalence. -/
lemma map_linearEquiv (ρ : Module.Density χ V W ι) (L : V ≃ₗ[K] V) (b : ι → V) :
    ρ (⇑L ∘ b) = χ (LinearMap.det (L : V →ₗ[K] V)) • ρ b :=
  ρ.map_comp L b

end Basic

section Group

variable {R : Type*} [CommSemiring R] {χ : MulChar K R} {W : Type*} [AddCommGroup W]
  [Module R W]

instance instInhabited : Inhabited (Module.Density χ V W ι) :=
  ⟨0⟩

@[simp, norm_cast]
lemma coe_zero : ⇑(0 : Module.Density χ V W ι) = 0 :=
  rfl

lemma zero_apply (b : ι → V) : (0 : Module.Density χ V W ι) b = 0 :=
  rfl

@[simp, norm_cast]
lemma coe_add (ρ σ : Module.Density χ V W ι) : ⇑(ρ + σ) = ⇑ρ + ⇑σ :=
  rfl

lemma add_apply (ρ σ : Module.Density χ V W ι) (b : ι → V) : (ρ + σ) b = ρ b + σ b :=
  rfl

@[simp, norm_cast]
lemma coe_neg (ρ : Module.Density χ V W ι) : ⇑(-ρ) = -⇑ρ :=
  rfl

lemma neg_apply (ρ : Module.Density χ V W ι) (b : ι → V) : (-ρ) b = -ρ b :=
  rfl

@[simp, norm_cast]
lemma coe_sub (ρ σ : Module.Density χ V W ι) : ⇑(ρ - σ) = ⇑ρ - ⇑σ :=
  rfl

lemma sub_apply (ρ σ : Module.Density χ V W ι) (b : ι → V) : (ρ - σ) b = ρ b - σ b :=
  rfl

@[simp, norm_cast]
lemma coe_smul {S : Type*} [SMulZeroClass S W] [SMulCommClass S R W] (c : S)
    (ρ : Module.Density χ V W ι) : ⇑(c • ρ) = c • ⇑ρ :=
  rfl

lemma smul_apply {S : Type*} [SMulZeroClass S W] [SMulCommClass S R W] (c : S)
    (ρ : Module.Density χ V W ι) (b : ι → V) : (c • ρ) b = c • ρ b :=
  rfl

/-- Evaluation of densities, as an additive monoid homomorphism into the functions of frames. -/
def coeAddHom : Module.Density χ V W ι →+ (ι → V) → W where
  toFun := DFunLike.coe
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, norm_cast]
lemma coe_sum {α : Type*} (s : Finset α) (ρ : α → Module.Density χ V W ι) :
    ⇑(∑ a ∈ s, ρ a) = ∑ a ∈ s, ⇑(ρ a) :=
  map_sum coeAddHom ρ s

lemma sum_apply {α : Type*} (s : Finset α) (ρ : α → Module.Density χ V W ι) (b : ι → V) :
    (∑ a ∈ s, ρ a) b = ∑ a ∈ s, ρ a b := by
  rw [coe_sum, Finset.sum_apply]

/-- The `W`-valued density `b ↦ μ b • w` of a scalar density `μ` and a vector `w`. -/
def smulRight (μ : Module.Density χ V R ι) (w : W) : Module.Density χ V W ι :=
  ⟨fun b ↦ μ b • w, fun L b ↦ by rw [μ.map_comp, smul_assoc],
    fun b hb ↦ by rw [μ.map_eq_zero_of_not_basis hb, zero_smul]⟩

@[simp]
lemma smulRight_apply (μ : Module.Density χ V R ι) (w : W) (b : ι → V) :
    μ.smulRight w b = μ b • w :=
  rfl

@[simp]
lemma smulRight_zero (μ : Module.Density χ V R ι) : μ.smulRight (0 : W) = 0 :=
  ext fun b ↦ smul_zero (μ b)

lemma smulRight_add (μ : Module.Density χ V R ι) (w w' : W) :
    μ.smulRight (w + w') = μ.smulRight w + μ.smulRight w' :=
  ext fun b ↦ smul_add (μ b) w w'

lemma smulRight_smul (μ : Module.Density χ V R ι) (c : R) (w : W) :
    μ.smulRight (c • w) = c • μ.smulRight w :=
  ext fun b ↦ smul_comm (μ b) c w

/-- Without a basis indexed by `ι` there is only one density. -/
instance instSubsingleton [IsEmpty (Basis ι K V)] : Subsingleton (Module.Density χ V W ι) :=
  ⟨fun ρ σ ↦ by rw [ρ.eq_zero_of_isEmpty, σ.eq_zero_of_isEmpty]⟩

lemma exists_apply_ne_zero {ρ : Module.Density χ V W ι} (hρ : ρ ≠ 0) : ∃ b, ρ b ≠ 0 := by
  by_contra h
  exact hρ (ext fun b ↦ not_not.1 fun hb ↦ h ⟨b, hb⟩)

/-- A density is unchanged by a linear endomorphism `L` with `χ (det L) = 1`. -/
lemma map_comp_of_apply_det_eq_one (ρ : Module.Density χ V W ι) {L : V →ₗ[K] V}
    (hL : χ (LinearMap.det L) = 1) (b : ι → V) : ρ (⇑L ∘ b) = ρ b := by
  rw [ρ.map_comp, hL, one_smul]

@[simp]
lemma domDomCongr_apply {ι' : Type*} (σ : ι ≃ ι') (ρ : Module.Density χ V W ι) (b : ι' → V) :
    ρ.domDomCongr σ b = ρ (b ∘ ⇑σ) :=
  rfl

@[simp]
lemma domDomCongr_refl (ρ : Module.Density χ V W ι) : ρ.domDomCongr (Equiv.refl ι) = ρ :=
  rfl

lemma domDomCongr_trans {ι' ι'' : Type*} (σ : ι ≃ ι') (σ' : ι' ≃ ι'')
    (ρ : Module.Density χ V W ι) :
    ρ.domDomCongr (σ.trans σ') = (ρ.domDomCongr σ).domDomCongr σ' :=
  rfl

/-- Reindexing the frames, as a linear equivalence. -/
def domDomCongrₗ {ι' : Type*} (σ : ι ≃ ι') :
    Module.Density χ V W ι ≃ₗ[R] Module.Density χ V W ι' where
  toFun := domDomCongr σ
  invFun := domDomCongr σ.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ρ := ext fun b ↦ congrArg ρ (funext fun i ↦ congrArg b (σ.symm_apply_apply i))
  right_inv ρ := ext fun b ↦ congrArg ρ (funext fun i ↦ congrArg b (σ.apply_symm_apply i))

@[simp]
lemma domDomCongrₗ_apply {ι' : Type*} (σ : ι ≃ ι') (ρ : Module.Density χ V W ι) :
    domDomCongrₗ (χ := χ) (V := V) (W := W) (R := R) σ ρ = ρ.domDomCongr σ :=
  rfl

@[simp]
lemma domDomCongrₗ_symm {ι' : Type*} (σ : ι ≃ ι') :
    (domDomCongrₗ (χ := χ) (V := V) (W := W) (R := R) σ).symm = domDomCongrₗ σ.symm :=
  rfl

end Group

section RingGroup

variable {R : Type*} [CommRing R] {χ : MulChar K R} {W : Type*} [AddCommGroup W] [Module R W]

@[simp]
lemma zero_smulRight (w : W) : (0 : Module.Density χ V R ι).smulRight w = 0 :=
  ext fun _ ↦ zero_smul R w

lemma smul_smulRight (c : R) (μ : Module.Density χ V R ι) (w : W) :
    (c • μ).smulRight w = c • μ.smulRight w :=
  ext fun b ↦ smul_assoc c (μ b) w

lemma add_smulRight (μ ν : Module.Density χ V R ι) (w : W) :
    (μ + ν).smulRight w = μ.smulRight w + ν.smulRight w :=
  ext fun b ↦ add_smul (μ b) (ν b) w

@[simp]
lemma smulRight_one (μ : Module.Density χ V R ι) : μ.smulRight (1 : R) = μ :=
  ext fun b ↦ mul_one (μ b)

end RingGroup

section Line

variable {R : Type*} [CommSemiring R] {χ : MulChar K R} {W : Type*} [AddCommGroup W]
  [Module R W] [Fintype ι] [DecidableEq ι]

@[simp]
lemma ofBasis_apply (e : Basis ι K V) (w : W) (b : ι → V) :
    ofBasis (χ := χ) e w b = χ (e.det b) • w :=
  rfl

lemma ofBasis_apply_self (e : Basis ι K V) (w : W) : ofBasis (χ := χ) e w e = w := by
  rw [ofBasis_apply, e.det_self, MulChar.map_one, one_smul]

lemma eq_ofBasis (ρ : Module.Density χ V W ι) (e : Basis ι K V) : ρ = ofBasis e (ρ e) :=
  ext fun b ↦ by rw [ofBasis_apply, ρ.apply_eq_det_smul e]

/-- A density is determined by its value on one basis. -/
lemma ext_basis (e : Basis ι K V) {ρ σ : Module.Density χ V W ι} (h : ρ e = σ e) : ρ = σ := by
  rw [ρ.eq_ofBasis e, σ.eq_ofBasis e, h]

lemma ext_basis_iff (e : Basis ι K V) {ρ σ : Module.Density χ V W ι} : ρ = σ ↔ ρ e = σ e :=
  ⟨fun h ↦ h ▸ rfl, ext_basis e⟩

lemma eq_zero_iff_apply_basis_eq_zero (e : Basis ι K V) {ρ : Module.Density χ V W ι} :
    ρ = 0 ↔ ρ e = 0 :=
  ext_basis_iff e

/-- **Densities form a line**: evaluation at a basis is a linear equivalence onto `W`. -/
def evalEquiv (e : Basis ι K V) : Module.Density χ V W ι ≃ₗ[R] W where
  toFun ρ := ρ e
  invFun := ofBasis e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ρ := (ρ.eq_ofBasis e).symm
  right_inv := ofBasis_apply_self e

@[simp]
lemma evalEquiv_apply (e : Basis ι K V) (ρ : Module.Density χ V W ι) : evalEquiv e ρ = ρ e :=
  rfl

@[simp]
lemma evalEquiv_symm_apply (e : Basis ι K V) (w : W) :
    (evalEquiv (χ := χ) e).symm w = ofBasis e w :=
  rfl

@[simp]
lemma ofBasis_zero (e : Basis ι K V) : ofBasis (χ := χ) e (0 : W) = 0 :=
  (evalEquiv e).symm.map_zero

@[simp]
lemma ofBasis_add (e : Basis ι K V) (w w' : W) :
    ofBasis (χ := χ) e (w + w') = ofBasis e w + ofBasis e w' :=
  (evalEquiv e).symm.map_add w w'

@[simp]
lemma ofBasis_smul (e : Basis ι K V) (c : R) (w : W) :
    ofBasis (χ := χ) e (c • w) = c • ofBasis e w :=
  (evalEquiv e).symm.map_smul c w

@[simp]
lemma ofBasis_neg (e : Basis ι K V) (w : W) : ofBasis (χ := χ) e (-w) = -ofBasis e w :=
  (evalEquiv e).symm.map_neg w

@[simp]
lemma ofBasis_sub (e : Basis ι K V) (w w' : W) :
    ofBasis (χ := χ) e (w - w') = ofBasis e w - ofBasis e w' :=
  (evalEquiv e).symm.map_sub w w'

@[simp]
lemma ofBasis_inj (e : Basis ι K V) {w w' : W} :
    ofBasis (χ := χ) e w = ofBasis e w' ↔ w = w' :=
  (evalEquiv e).symm.injective.eq_iff

/-- Changing the basis of `ofBasis` multiplies the value by `χ` of the determinant. -/
lemma ofBasis_eq_ofBasis (e e' : Basis ι K V) (w : W) :
    ofBasis (χ := χ) e' w = ofBasis e (χ (e'.det e) • w) :=
  ext_basis e (by rw [ofBasis_apply, ofBasis_apply_self])

end Line

section Support

variable {R : Type*} [CommSemiring R] {χ : MulChar K R} {W : Type*} [AddCommGroup W]
  [Module R W] [Fintype ι]

/-- A nonzero density vanishes exactly off the bases. -/
lemma apply_eq_zero_iff {ρ : Module.Density χ V W ι} (hρ : ρ ≠ 0) {b : ι → V} :
    ρ b = 0 ↔ ¬(LinearIndependent K b ∧ Submodule.span K (Set.range b) = ⊤) := by
  classical
  refine ⟨fun h0 hb ↦ hρ ?_, ρ.map_eq_zero_of_not_basis⟩
  set e := Basis.mk hb.1 hb.2.ge
  rw [eq_zero_iff_apply_basis_eq_zero e]
  exact (congrArg ρ (Basis.coe_mk hb.1 hb.2.ge)).trans h0

end Support

section Comap

variable {R : Type*} [CommSemiring R] {χ : MulChar K R} {W : Type*} [AddCommGroup W]
  [Module R W] {V' V'' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup V''] [Module K V'']
  [Fintype ι]

/-- **Pullback** along a linear map (Bourbaki, *Variétés* 10.4.2, fibrewise): when `V'` has a
basis indexed by `ι`, `comap f ρ` is `b ↦ ρ (f ∘ b)`. No orientation of `f` is needed for
densities; a non-injective `f` gives `0`. -/
@[simp]
lemma comap_apply [h : Nonempty (Basis ι K V')] (f : V' →ₗ[K] V)
    (ρ : Module.Density χ V W ι) (b : ι → V') : comap f ρ b = ρ (⇑f ∘ b) := by
  rw [comap, dite_eq_left h]
  rfl

lemma comap_of_isEmpty [IsEmpty (Basis ι K V')] (f : V' →ₗ[K] V)
    (ρ : Module.Density χ V W ι) : comap f ρ = 0 :=
  eq_zero_of_isEmpty _

@[simp]
lemma comap_zero (f : V' →ₗ[K] V) : comap f (0 : Module.Density χ V W ι) = 0 := by
  rcases isEmpty_or_nonempty (Basis ι K V') with h | h
  · exact comap_of_isEmpty f 0
  · exact ext fun b ↦ by rw [comap_apply, zero_apply, zero_apply]

lemma comap_add (f : V' →ₗ[K] V) (ρ σ : Module.Density χ V W ι) :
    comap f (ρ + σ) = comap f ρ + comap f σ := by
  rcases isEmpty_or_nonempty (Basis ι K V') with h | h
  · exact Subsingleton.elim _ _
  · exact ext fun b ↦ by rw [comap_apply, add_apply, add_apply, comap_apply, comap_apply]

lemma comap_smul (f : V' →ₗ[K] V) (c : R) (ρ : Module.Density χ V W ι) :
    comap f (c • ρ) = c • comap f ρ := by
  rcases isEmpty_or_nonempty (Basis ι K V') with h | h
  · exact Subsingleton.elim _ _
  · exact ext fun b ↦ by rw [comap_apply, smul_apply, smul_apply, comap_apply]

/-- The pullback along `f`, as a linear map. -/
def comapₗ (f : V' →ₗ[K] V) : Module.Density χ V W ι →ₗ[R] Module.Density χ V' W ι where
  toFun := comap f
  map_add' := comap_add f
  map_smul' := comap_smul f

@[simp]
lemma comapₗ_apply (f : V' →ₗ[K] V) (ρ : Module.Density χ V W ι) :
    comapₗ (R := R) f ρ = comap f ρ :=
  rfl

@[simp]
lemma comap_id (ρ : Module.Density χ V W ι) : comap LinearMap.id ρ = ρ := by
  rcases isEmpty_or_nonempty (Basis ι K V) with h | h
  · exact Subsingleton.elim _ _
  · exact ext fun b ↦ by rw [comap_apply]; rfl

/-- Pullbacks compose through an intermediate space with a basis indexed by `ι`. The hypothesis
is forced: through `ℝ ⊆ ℝ² → ℝ` the composite pulls back every density of `ℝ` to itself, while
the intermediate pullback to `ℝ²`, in degree one, is `0`. -/
lemma comap_comp [Nonempty (Basis ι K V')] (f : V' →ₗ[K] V) (f' : V'' →ₗ[K] V')
    (ρ : Module.Density χ V W ι) : comap (f ∘ₗ f') ρ = comap f' (comap f ρ) := by
  rcases isEmpty_or_nonempty (Basis ι K V'') with h'' | h''
  · exact Subsingleton.elim _ _
  · exact ext fun b ↦ by rw [comap_apply, comap_apply, comap_apply]; rfl

lemma comap_smulRight {R' : Type*} [CommRing R'] {χ' : MulChar K R'} {W' : Type*}
    [AddCommGroup W'] [Module R' W'] (f : V' →ₗ[K] V) (μ : Module.Density χ' V R' ι) (w : W') :
    comap f (μ.smulRight w) = (comap f μ).smulRight w := by
  rcases isEmpty_or_nonempty (Basis ι K V') with h | h
  · exact Subsingleton.elim _ _
  · exact ext fun b ↦ by rw [comap_apply, smulRight_apply, smulRight_apply, comap_apply]

end Comap

section Prod

variable {R : Type*} [CommSemiring R] {χ : MulChar K R} {W : Type*} [AddCommGroup W]
  [Module R W] {V' ι' : Type*} [AddCommGroup V'] [Module K V']

/-- With an infinite index type, or a factor without a basis indexed by its frames, the product
is `0`. -/
lemma prod_of_not (ρ : Module.Density χ V R ι) (σ : Module.Density χ V' W ι')
    (h : ¬(Finite ι ∧ Finite ι' ∧ Nonempty (Basis ι K V) ∧ Nonempty (Basis ι' K V'))) :
    prod ρ σ = 0 := by
  rw [prod, dite_eq_right h]

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The determinant of a product frame against a product basis is the product of the
determinants. -/
lemma _root_.Module.Basis.det_prod_sumElim (e : Basis ι K V) (e' : Basis ι' K V') (b : ι → V)
    (b' : ι' → V') :
    (e.prod e').det (Sum.elim (fun i ↦ (b i, 0)) fun j ↦ (0, b' j)) = e.det b * e'.det b' := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_fromBlocks_zero₂₁
    (e.toMatrix b) 0 (e'.toMatrix b')]
  congr 1
  ext (i | i) (j | j) <;> simp [Basis.toMatrix_apply, Basis.prod_repr_inl, Basis.prod_repr_inr]

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- A product basis reads the two bases on the two factors. -/
lemma _root_.Module.Basis.coe_prod_eq_sumElim (e : Basis ι K V) (e' : Basis ι' K V') :
    ⇑(e.prod e') = Sum.elim (fun i ↦ (e i, 0)) fun j ↦ (0, e' j) := by
  ext (i | j) <;> simp [Basis.prod_apply]

/-- **Products of densities** (Bourbaki, *Variétés* 10.2.6): on a product frame, the product
density is the product of the values, with a vector-valued second factor. -/
@[simp]
lemma prod_apply_sumElim (ρ : Module.Density χ V R ι) (σ : Module.Density χ V' W ι')
    (b : ι → V) (b' : ι' → V') :
    prod ρ σ (Sum.elim (fun i ↦ (b i, 0)) fun j ↦ (0, b' j)) = ρ b • σ b' := by
  by_cases h : Nonempty (Basis ι K V) ∧ Nonempty (Basis ι' K V')
  · have key : ofBasis (χ := χ) (h.1.some.prod h.2.some) (ρ h.1.some • σ h.2.some)
        (Sum.elim (fun i ↦ (b i, 0)) fun j ↦ (0, b' j)) = ρ b • σ b' := by
      rw [ofBasis_apply, Basis.det_prod_sumElim, ρ.apply_eq_det_smul h.1.some b,
        σ.apply_eq_det_smul h.2.some b', map_mul, smul_eq_mul, smul_smul, smul_smul]
      exact congrArg (· • σ h.2.some) (mul_right_comm _ _ _)
    rw [prod, dite_eq_left ⟨inferInstance, inferInstance, h⟩]
    convert key
  · rw [prod_of_not _ _ fun h' ↦ h ⟨h'.2.2.1, h'.2.2.2⟩, zero_apply]
    rcases not_and_or.1 h with h | h
    · have := not_nonempty_iff.1 h
      rw [ρ.apply_eq_zero_of_isEmpty, zero_smul]
    · have := not_nonempty_iff.1 h
      rw [σ.apply_eq_zero_of_isEmpty, smul_zero]

/-- The product does not depend on the bases that define it: against any bases `e` of `V` and `e'`
of `V'` it is `ofBasis (e.prod e') (ρ e • σ e')`. -/
lemma prod_eq_ofBasis (ρ : Module.Density χ V R ι) (σ : Module.Density χ V' W ι')
    (e : Basis ι K V) (e' : Basis ι' K V') :
    prod ρ σ = ofBasis (e.prod e') (ρ e • σ e') :=
  ext_basis (e.prod e') (by rw [ofBasis_apply_self, Basis.coe_prod_eq_sumElim, prod_apply_sumElim])

/-- The product density exists for every pair of densities. -/
lemma exists_prod (ρ : Module.Density χ V R ι) (σ : Module.Density χ V' W ι') :
    ∃ τ : Module.Density χ (V × V') W (ι ⊕ ι'),
      ∀ b b', τ (Sum.elim (fun i ↦ (b i, 0)) fun j ↦ (0, b' j)) = ρ b • σ b' :=
  ⟨prod ρ σ, prod_apply_sumElim ρ σ⟩

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- Without a basis of either factor indexed by its frames, the product is `0`. -/
lemma prod_of_not_nonempty (ρ : Module.Density χ V R ι) (σ : Module.Density χ V' W ι')
    (h : ¬(Nonempty (Basis ι K V) ∧ Nonempty (Basis ι' K V'))) : prod ρ σ = 0 :=
  prod_of_not ρ σ fun h' ↦ h ⟨h'.2.2.1, h'.2.2.2⟩

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
@[simp]
lemma prod_zero (ρ : Module.Density χ V R ι) : prod ρ (0 : Module.Density χ V' W ι') = 0 := by
  by_cases h : Finite ι ∧ Finite ι' ∧ Nonempty (Basis ι K V) ∧ Nonempty (Basis ι' K V')
  · obtain ⟨_, _, ⟨e⟩, ⟨e'⟩⟩ := h
    have := Fintype.ofFinite ι
    have := Fintype.ofFinite ι'
    classical
    rw [prod_eq_ofBasis _ _ e e', zero_apply, smul_zero, ofBasis_zero]
  · exact prod_of_not _ _ h

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
lemma prod_add (ρ : Module.Density χ V R ι) (σ₁ σ₂ : Module.Density χ V' W ι') :
    prod ρ (σ₁ + σ₂) = prod ρ σ₁ + prod ρ σ₂ := by
  by_cases h : Finite ι ∧ Finite ι' ∧ Nonempty (Basis ι K V) ∧ Nonempty (Basis ι' K V')
  · obtain ⟨_, _, ⟨e⟩, ⟨e'⟩⟩ := h
    have := Fintype.ofFinite ι
    have := Fintype.ofFinite ι'
    classical
    rw [prod_eq_ofBasis _ _ e e', prod_eq_ofBasis _ _ e e', prod_eq_ofBasis _ _ e e', add_apply,
      smul_add, ofBasis_add]
  · rw [prod_of_not _ _ h, prod_of_not _ _ h, prod_of_not _ _ h]
    exact (add_zero 0).symm

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
lemma prod_smul (c : R) (ρ : Module.Density χ V R ι) (σ : Module.Density χ V' W ι') :
    prod ρ (c • σ) = c • prod ρ σ := by
  by_cases h : Finite ι ∧ Finite ι' ∧ Nonempty (Basis ι K V) ∧ Nonempty (Basis ι' K V')
  · obtain ⟨_, _, ⟨e⟩, ⟨e'⟩⟩ := h
    have := Fintype.ofFinite ι
    have := Fintype.ofFinite ι'
    classical
    rw [prod_eq_ofBasis _ _ e e', prod_eq_ofBasis _ _ e e', smul_apply, smul_comm, ofBasis_smul]
  · rw [prod_of_not _ _ h, prod_of_not _ _ h]
    exact (smul_zero c).symm

end Prod

section RingProd

variable {R : Type*} [CommRing R] {χ : MulChar K R} {W : Type*} [AddCommGroup W]
  [Module R W] {V' ι' : Type*} [AddCommGroup V'] [Module K V']

@[simp]
lemma zero_prod (σ : Module.Density χ V' W ι') : prod (0 : Module.Density χ V R ι) σ = 0 := by
  by_cases h : Finite ι ∧ Finite ι' ∧ Nonempty (Basis ι K V) ∧ Nonempty (Basis ι' K V')
  · obtain ⟨_, _, ⟨e⟩, ⟨e'⟩⟩ := h
    have := Fintype.ofFinite ι
    have := Fintype.ofFinite ι'
    classical
    rw [prod_eq_ofBasis _ _ e e', zero_apply, zero_smul, ofBasis_zero]
  · exact prod_of_not _ _ h

lemma add_prod (ρ₁ ρ₂ : Module.Density χ V R ι) (σ : Module.Density χ V' W ι') :
    prod (ρ₁ + ρ₂) σ = prod ρ₁ σ + prod ρ₂ σ := by
  by_cases h : Finite ι ∧ Finite ι' ∧ Nonempty (Basis ι K V) ∧ Nonempty (Basis ι' K V')
  · obtain ⟨_, _, ⟨e⟩, ⟨e'⟩⟩ := h
    have := Fintype.ofFinite ι
    have := Fintype.ofFinite ι'
    classical
    rw [prod_eq_ofBasis _ _ e e', prod_eq_ofBasis _ _ e e', prod_eq_ofBasis _ _ e e', add_apply,
      add_smul, ofBasis_add]
  · rw [prod_of_not _ _ h, prod_of_not _ _ h, prod_of_not _ _ h]
    exact (add_zero 0).symm

lemma smul_prod (c : R) (ρ : Module.Density χ V R ι) (σ : Module.Density χ V' W ι') :
    prod (c • ρ) σ = c • prod ρ σ := by
  by_cases h : Finite ι ∧ Finite ι' ∧ Nonempty (Basis ι K V) ∧ Nonempty (Basis ι' K V')
  · obtain ⟨_, _, ⟨e⟩, ⟨e'⟩⟩ := h
    have := Fintype.ofFinite ι
    have := Fintype.ofFinite ι'
    classical
    rw [prod_eq_ofBasis _ _ e e', prod_eq_ofBasis _ _ e e', smul_apply, smul_assoc, ofBasis_smul]
  · rw [prod_of_not _ _ h, prod_of_not _ _ h]
    exact (smul_zero c).symm

end RingProd

section Ratio

variable {R : Type*} [Field R] {χ : MulChar K R}

/-- **The ratio does not depend on the frame**: it is `σ b / ρ b` on any frame where `ρ` does
not vanish. -/
lemma ratio_eq [Fintype ι] (σ ρ : Module.Density χ V R ι) {b : ι → V} (hb : ρ b ≠ 0) :
    σ.ratio ρ = σ b / ρ b := by
  classical
  obtain ⟨e, he⟩ := ρ.exists_basis_coe_eq_of_apply_ne_zero hb
  have key : ∀ c, ρ c ≠ 0 → σ c / ρ c = σ b / ρ b := by
    intro c hc
    have hd : χ (e.det c) ≠ 0 := by
      intro hd
      rw [ρ.apply_eq_det_smul e, hd, zero_smul] at hc
      exact hc rfl
    rw [σ.apply_eq_det_smul e c, ρ.apply_eq_det_smul e c, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ hd, he]
  have hex : ∃ b, ρ b ≠ 0 := ⟨b, hb⟩
  rw [ratio, dite_eq_left hex, key _ hex.choose_spec]

/-- **Every scalar density is a multiple of a nonzero one**: `σ = (σ / ρ) • ρ`. This is the ratio
that defines a divergence (Lang, XIII §3); beats Lang by asking neither positivity of `ρ` nor an
orientation. -/
lemma ratio_smul_self [Fintype ι] (σ ρ : Module.Density χ V R ι) (hρ : ρ ≠ 0) :
    σ.ratio ρ • ρ = σ := by
  classical
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  refine ext fun c ↦ ?_
  rw [smul_apply, ratio_eq σ ρ hb, smul_eq_mul]
  by_cases hc : ρ c = 0
  · rw [hc, mul_zero, σ.map_eq_zero_of_not_basis ((apply_eq_zero_iff (χ := χ) hρ).1 hc)]
  · rw [← ratio_eq σ ρ hb, ratio_eq σ ρ hc, div_mul_cancel₀ _ hc]

@[simp]
lemma ratio_zero_right (σ : Module.Density χ V R ι) : σ.ratio 0 = 0 :=
  dite_eq_right fun ⟨_, hb⟩ ↦ hb rfl

@[simp]
lemma ratio_zero_left (ρ : Module.Density χ V R ι) :
    (0 : Module.Density χ V R ι).ratio ρ = 0 := by
  unfold ratio
  split_ifs <;> simp

lemma ratio_self [Fintype ι] {ρ : Module.Density χ V R ι} (hρ : ρ ≠ 0) : ρ.ratio ρ = 1 := by
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  rw [ratio_eq ρ ρ hb, div_self hb]

lemma ratio_add_left [Fintype ι] (σ τ ρ : Module.Density χ V R ι) :
    (σ + τ).ratio ρ = σ.ratio ρ + τ.ratio ρ := by
  by_cases hρ : ρ = 0
  · rw [hρ, ratio_zero_right, ratio_zero_right, ratio_zero_right, add_zero]
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  rw [ratio_eq _ ρ hb, ratio_eq σ ρ hb, ratio_eq τ ρ hb, add_apply, add_div]

lemma ratio_smul_left [Fintype ι] (c : R) (σ ρ : Module.Density χ V R ι) :
    (c • σ).ratio ρ = c * σ.ratio ρ := by
  by_cases hρ : ρ = 0
  · rw [hρ, ratio_zero_right, ratio_zero_right, mul_zero]
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  rw [ratio_eq _ ρ hb, ratio_eq σ ρ hb, smul_apply, smul_eq_mul, mul_div_assoc]

lemma ratio_neg_left (σ ρ : Module.Density χ V R ι) : (-σ).ratio ρ = -σ.ratio ρ := by
  unfold ratio
  split_ifs <;> simp [neg_div]

lemma ratio_sub_left (σ τ ρ : Module.Density χ V R ι) :
    (σ - τ).ratio ρ = σ.ratio ρ - τ.ratio ρ := by
  unfold ratio
  split_ifs <;> simp [sub_div]

end Ratio

section Ordered

variable {K V W ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module K W] [Fintype ι]

/-- The `|det|` law on frames: a density of an ordered field is `|e.det b|` times its value on a
basis `e`. -/
lemma apply_eq_abs_det_smul [DecidableEq ι] (ρ : Module.AbsDensity K V W ι) (e : Basis ι K V)
    (b : ι → V) : ρ b = |e.det b| • ρ e := by
  rw [ρ.apply_eq_det_smul e b, MulChar.abs_apply]

omit [Fintype ι] in
/-- A density is unchanged by a linear endomorphism with `|det L| = 1`. -/
lemma map_comp_of_abs_det_eq_one (ρ : Module.AbsDensity K V W ι) {L : V →ₗ[K] V}
    (hL : |LinearMap.det L| = 1) (b : ι → V) : ρ (⇑L ∘ b) = ρ b :=
  ρ.map_comp_of_apply_det_eq_one (by rw [MulChar.abs_apply, hL]) b

/-- A frame sign is the sign of the determinant against a basis times the frame sign of that
basis. -/
lemma _root_.Orientation.frameSign_eq_sign_det_mul [DecidableEq ι] (o : Orientation K V ι)
    (e : Basis ι K V) (v : ι → V) :
    o.frameSign v = (SignType.sign (e.det v) : K) * o.frameSign e := by
  have hv : Module.Ray.someVector o v = Module.Ray.someVector o e * e.det v :=
    congrArg (fun f : V [⋀^ι]→ₗ[K] K ↦ f v) (AlternatingMap.eq_smul_basis_det e _)
  rw [Orientation.frameSign, Orientation.frameSign, hv, sign_mul, SignType.coe_mul, mul_comm]

@[simp]
lemma ofOrientation_apply [h : Nonempty (Basis ι K V)] (o : Orientation K V ι)
    (φ : V [⋀^ι]→ₗ[K] W) (b : ι → V) : ofOrientation o φ b = o.frameSign b • φ b := by
  rw [ofOrientation, dite_eq_left h]
  rfl

lemma ofOrientation_of_isEmpty [IsEmpty (Basis ι K V)] (o : Orientation K V ι)
    (φ : V [⋀^ι]→ₗ[K] W) : ofOrientation o φ = 0 :=
  eq_zero_of_isEmpty _

@[simp]
lemma ofOrientation_zero (o : Orientation K V ι) :
    ofOrientation o (0 : V [⋀^ι]→ₗ[K] W) = 0 := by
  rcases isEmpty_or_nonempty (Basis ι K V) with h | h
  · exact eq_zero_of_isEmpty _
  · exact ext fun b ↦ by rw [ofOrientation_apply, _root_.zero_apply, smul_zero, zero_apply]

variable [Nonempty (Basis ι K V)]

lemma ofOrientation_neg_left (o : Orientation K V ι) (φ : V [⋀^ι]→ₗ[K] W) :
    ofOrientation (-o) φ = -ofOrientation o φ :=
  ext fun b ↦ by rw [neg_apply, ofOrientation_apply, ofOrientation_apply,
    Orientation.frameSign_neg, neg_smul]

lemma ofOrientation_neg_right (o : Orientation K V ι) (φ : V [⋀^ι]→ₗ[K] W) :
    ofOrientation o (-φ) = -ofOrientation o φ :=
  ext fun b ↦ by rw [neg_apply, ofOrientation_apply, ofOrientation_apply,
    _root_.neg_apply, smul_neg]

lemma ofOrientation_add (o : Orientation K V ι) (φ ψ : V [⋀^ι]→ₗ[K] W) :
    ofOrientation o (φ + ψ) = ofOrientation o φ + ofOrientation o ψ :=
  ext fun b ↦ by rw [ofOrientation_apply, _root_.add_apply, smul_add, add_apply,
    ofOrientation_apply, ofOrientation_apply]

lemma ofOrientation_smul (o : Orientation K V ι) (c : K) (φ : V [⋀^ι]→ₗ[K] W) :
    ofOrientation o (c • φ) = c • ofOrientation o φ :=
  ext fun b ↦ by rw [ofOrientation_apply, _root_.smul_apply, smul_apply,
    ofOrientation_apply, smul_comm]

/-- Bourbaki's identification of twisted forms (*Variétés* 10.3.3): `(o, φ)` and `(-o, -φ)` give
the same density. -/
@[simp]
lemma ofOrientation_neg_neg (o : Orientation K V ι) (φ : V [⋀^ι]→ₗ[K] W) :
    ofOrientation (-o) (-φ) = ofOrientation o φ := by
  rw [ofOrientation_neg_left, ofOrientation_neg_right, neg_neg]

open Classical in
/-- **Top forms are densities** (Bourbaki, *Variétés* 10.3.3): against a fixed orientation,
`φ ↦ ofOrientation o φ` is a linear equivalence from top-degree alternating maps onto densities.
Its inverse reads a density on a basis. -/
def orientationEquiv (o : Orientation K V ι) :
    (V [⋀^ι]→ₗ[K] W) ≃ₗ[K] Module.AbsDensity K V W ι where
  toFun := ofOrientation o
  invFun ρ := (Classical.arbitrary (Basis ι K V)).det.smulRight
    (o.frameSign (Classical.arbitrary (Basis ι K V)) • ρ (Classical.arbitrary (Basis ι K V)))
  map_add' := ofOrientation_add o
  map_smul' := ofOrientation_smul o
  left_inv φ := by
    set e := Classical.arbitrary (Basis ι K V)
    dsimp only
    rw [ofOrientation_apply, smul_smul, o.frameSign_mul_frameSign_basis e, one_smul,
      ← φ.eq_smulRight_basis_det e]
  right_inv ρ := by
    set e := Classical.arbitrary (Basis ι K V)
    refine ext fun b ↦ ?_
    rw [ofOrientation_apply, AlternatingMap.smulRight_apply, smul_smul, smul_smul,
      o.frameSign_eq_sign_det_mul e b, ρ.apply_eq_det_smul e b, MulChar.abs_apply]
    congr 1
    linear_combination (SignType.sign (e.det b) * e.det b : K) *
      o.frameSign_mul_frameSign_basis e + sign_mul_self (e.det b)

@[simp]
lemma orientationEquiv_apply (o : Orientation K V ι) (φ : V [⋀^ι]→ₗ[K] W) :
    orientationEquiv o φ = ofOrientation o φ :=
  rfl

/-- Every density is `ofOrientation o φ`, for any orientation `o`. -/
lemma exists_ofOrientation_eq (o : Orientation K V ι) (ρ : Module.AbsDensity K V W ι) :
    ∃ φ : V [⋀^ι]→ₗ[K] W, ofOrientation o φ = ρ :=
  ⟨(orientationEquiv o).symm ρ, (orientationEquiv o).apply_symm_apply ρ⟩

lemma ofOrientation_injective (o : Orientation K V ι) :
    Function.Injective (ofOrientation (W := W) o) :=
  (orientationEquiv o).injective

/-- **A twisted form is a density** (Bourbaki, *Variétés* 10.3.3): for `η` odd in the orientation,
`ofTwisted η` is `ofOrientation o (η o)` for every orientation `o`. Oddness is forced: a constant
`η ≠ 0` gives opposite densities against opposite orientations. -/
lemma ofTwisted_eq (η : Orientation K V ι → V [⋀^ι]→ₗ[K] W) (hη : ∀ o, η (-o) = -η o)
    (o : Orientation K V ι) : ofTwisted η = ofOrientation o (η o) := by
  classical
  have h : Nonempty (Basis ι K V) := inferInstance
  have hη' : ∀ o', (2 : K)⁻¹ • (η o' - η (-o')) = η o' := fun o' ↦ by
    rw [hη, sub_neg_eq_add, ← two_smul K, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hcard : Fintype.card ι = finrank K V := (finrank_eq_card_basis h.some).symm
  have : FiniteDimensional K V := Module.Finite.of_basis h.some
  rw [ofTwisted, dite_eq_left h, one_add_one_eq_two, hη']
  rcases o.eq_or_eq_neg h.some.orientation hcard with ho | ho
  · rw [ho]
  · rw [ho, hη, ofOrientation_neg_neg]

lemma ofTwisted_apply (η : Orientation K V ι → V [⋀^ι]→ₗ[K] W) (hη : ∀ o, η (-o) = -η o)
    (o : Orientation K V ι) (b : ι → V) : ofTwisted η b = o.frameSign b • η o b := by
  rw [ofTwisted_eq η hη o, ofOrientation_apply]

@[simp]
lemma _root_.Orientation.toSignDensity_apply (o : Orientation K V ι) (b : ι → V) :
    o.toSignDensity b = o.frameSign b := by
  rw [Orientation.toSignDensity, dite_eq_left (inferInstance : Nonempty (Basis ι K V))]
  rfl

/-- **An orientation is a unit sign-density**: its sign-density is `± 1` on every basis. -/
lemma _root_.Orientation.toSignDensity_mul_self (o : Orientation K V ι) (e : Basis ι K V) :
    o.toSignDensity ⇑e * o.toSignDensity ⇑e = 1 := by
  rw [Orientation.toSignDensity_apply, o.frameSign_mul_frameSign_basis e]

@[simp]
lemma _root_.Orientation.toSignDensity_neg (o : Orientation K V ι) :
    (-o).toSignDensity = -o.toSignDensity :=
  ext fun b ↦ by rw [neg_apply, Orientation.toSignDensity_apply,
    Orientation.toSignDensity_apply, Orientation.frameSign_neg]

/-- Distinct orientations have distinct sign-densities. -/
lemma _root_.Orientation.toSignDensity_injective :
    Function.Injective (Orientation.toSignDensity (K := K) (V := V) (ι := ι)) := fun o o' h ↦ by
  let e := Classical.arbitrary (Basis ι K V)
  have hcard : Fintype.card ι = finrank K V := (finrank_eq_card_basis e).symm
  have : FiniteDimensional K V := Module.Finite.of_basis e
  rcases o.eq_or_eq_neg o' hcard with ho | ho
  · exact ho
  · have h1 := DFunLike.congr_fun h ⇑e
    rw [ho, Orientation.toSignDensity_neg, neg_apply, Orientation.toSignDensity_apply] at h1
    exact absurd (by linarith : o'.frameSign e = 0) (o'.frameSign_ne_zero e)

end Ordered

section Field

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype ι] [Nonempty (Basis ι K V)]

@[simp]
lemma _root_.AlternatingMap.toDensity_apply (φ : V [⋀^ι]→ₗ[K] W) (b : ι → V) :
    φ.toDensity b = φ b := by
  rw [AlternatingMap.toDensity, dite_eq_left (inferInstance : Nonempty (Basis ι K V))]
  rfl

open Classical in
/-- **Top forms are the `id`-densities**, in the degree of the rank. -/
def alternatingMapEquiv :
    (V [⋀^ι]→ₗ[K] W) ≃ₗ[K] Module.Density (MonoidWithZeroHom.id K).toMulChar V W ι where
  toFun := AlternatingMap.toDensity
  invFun ρ := (Classical.arbitrary (Basis ι K V)).det.smulRight
    (ρ (Classical.arbitrary (Basis ι K V)))
  map_add' φ ψ := ext fun b ↦ by rw [AlternatingMap.toDensity_apply, add_apply,
    AlternatingMap.toDensity_apply, AlternatingMap.toDensity_apply, _root_.add_apply]
  map_smul' c φ := ext fun b ↦ by rw [AlternatingMap.toDensity_apply, smul_apply,
    AlternatingMap.toDensity_apply, _root_.smul_apply, RingHom.id_apply]
  left_inv φ := by
    dsimp only
    rw [AlternatingMap.toDensity_apply, ← φ.eq_smulRight_basis_det]
  right_inv ρ := ext fun b ↦ by
    rw [AlternatingMap.toDensity_apply, AlternatingMap.smulRight_apply,
      ρ.apply_eq_det_smul (Classical.arbitrary (Basis ι K V)) b,
      MonoidWithZeroHom.toMulChar_apply, MonoidWithZeroHom.id_apply]

end Field

section Real

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]

/-- **The Gram law** (O'Neill 7.19; Lang X §1): the volume density of a bilinear form, of any
signature, is `b ↦ √|det (g (b i) (b j))|`. Degenerate forms give `0`
(`Module.Density.ofBilin_eq_zero_iff`). -/
@[simp]
lemma ofBilin_apply [h : Nonempty (Basis ι ℝ V)] (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : ι → V) :
    ofBilin g b = √|(Matrix.of fun i j ↦ g (b i) (b j)).det| := by
  rw [ofBilin, dite_eq_left h]
  rfl

/-- The volume density is `1` on the frames orthonormal for `g`, of any signature (O'Neill 7.19:
a volume element is `± 1` on orthonormal frames). -/
lemma ofBilin_apply_eq_one [Nonempty (Basis ι ℝ V)] (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {b : ι → V}
    (hb : ∀ i j, i ≠ j → g (b i) (b j) = 0) (hb' : ∀ i, |g (b i) (b i)| = 1) :
    ofBilin g b = 1 := by
  have hd : (Matrix.of fun i j ↦ g (b i) (b j)) = Matrix.diagonal fun i ↦ g (b i) (b i) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.of_apply, Matrix.diagonal_apply_eq]
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, hb i j hij]
  rw [ofBilin_apply, hd, Matrix.det_diagonal, Finset.abs_prod, Finset.prod_eq_one fun i _ ↦ hb' i,
    Real.sqrt_one]

/-- The volume density of a bilinear form vanishes exactly when the form is degenerate. -/
lemma ofBilin_eq_zero_iff [Nonempty (Basis ι ℝ V)] (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ofBilin (ι := ι) g = 0 ↔ ¬g.Nondegenerate := by
  set e := Classical.arbitrary (Basis ι ℝ V)
  have hG : (Matrix.of fun i j ↦ g (e i) (e j)) = LinearMap.BilinForm.toMatrix e g := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply]
  rw [eq_zero_iff_apply_basis_eq_zero e, ofBilin_apply, Real.sqrt_eq_zero (abs_nonneg _),
    abs_eq_zero, hG]
  exact ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (B := g) e).not.trans not_not).symm

lemma ofBilin_ne_zero_iff [Nonempty (Basis ι ℝ V)] (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ofBilin (ι := ι) g ≠ 0 ↔ g.Nondegenerate :=
  (ofBilin_eq_zero_iff g).not_left

/-- The volume density is natural: the density of the pulled-back form is the pulled-back
density. -/
lemma ofBilin_compl₁₂ {V' : Type*} [AddCommGroup V'] [Module ℝ V'] [Nonempty (Basis ι ℝ V)]
    (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : V' →ₗ[ℝ] V) :
    ofBilin (ι := ι) (g.compl₁₂ f f) = comap f (ofBilin g) := by
  rcases isEmpty_or_nonempty (Basis ι ℝ V') with h' | h'
  · exact Subsingleton.elim _ _
  · exact ext fun b ↦ by rw [comap_apply, ofBilin_apply, ofBilin_apply]; rfl

end Real

section Norm

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [SeminormedAddCommGroup W]
  [NormedSpace ℝ W]

@[simp]
lemma normDensity_apply (ρ : Module.AbsDensity ℝ V W ι) (b : ι → V) :
    ρ.normDensity b = ‖ρ b‖ :=
  rfl

@[simp]
lemma normDensity_zero : (0 : Module.AbsDensity ℝ V W ι).normDensity = 0 :=
  ext fun _ ↦ by rw [normDensity_apply, zero_apply, norm_zero, zero_apply]

@[simp]
lemma normDensity_neg (ρ : Module.AbsDensity ℝ V W ι) : (-ρ).normDensity = ρ.normDensity :=
  ext fun _ ↦ by rw [normDensity_apply, neg_apply, norm_neg, normDensity_apply]

lemma normDensity_smul (c : ℝ) (ρ : Module.AbsDensity ℝ V W ι) :
    (c • ρ).normDensity = |c| • ρ.normDensity :=
  ext fun _ ↦ by rw [normDensity_apply, smul_apply, norm_smul, Real.norm_eq_abs, smul_apply,
    normDensity_apply, smul_eq_mul]

@[simp]
lemma normDensity_normDensity (ρ : Module.AbsDensity ℝ V W ι) :
    ρ.normDensity.normDensity = ρ.normDensity :=
  ext fun _ ↦ by rw [normDensity_apply, normDensity_apply, Real.norm_eq_abs, abs_norm]

/-- The pointwise norm vanishes exactly where the density does. -/
@[simp]
lemma normDensity_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : Module.AbsDensity ℝ V W ι} : ρ.normDensity = 0 ↔ ρ = 0 :=
  ⟨fun h ↦ ext fun b ↦ norm_eq_zero.1 (DFunLike.congr_fun h b), fun h ↦ h ▸ normDensity_zero⟩

/-- The pointwise norm commutes with pullbacks. -/
lemma normDensity_comap {V' : Type*} [AddCommGroup V'] [Module ℝ V'] [Fintype ι]
    (f : V' →ₗ[ℝ] V) (ρ : Module.AbsDensity ℝ V W ι) :
    (comap f ρ).normDensity = comap f ρ.normDensity := by
  rcases isEmpty_or_nonempty (Basis ι ℝ V') with h | h
  · exact Subsingleton.elim _ _
  · exact ext fun b ↦ by rw [normDensity_apply, comap_apply, comap_apply, normDensity_apply]

lemma normDensity_ofBasis [Fintype ι] [DecidableEq ι] (e : Basis ι ℝ V) (w : W) :
    (ofBasis (χ := MulChar.abs ℝ) e w).normDensity = ofBasis e ‖w‖ :=
  ext fun _ ↦ by rw [normDensity_apply, ofBasis_apply, ofBasis_apply, norm_smul,
    MulChar.abs_apply, Real.norm_eq_abs, abs_abs, smul_eq_mul]

/-- The module of the density of a top-degree alternating map against an orientation is `‖φ b‖`
on every frame (Bourbaki, *Variétés* 10.1.6): it does not depend on the orientation. -/
@[simp↓]
lemma normDensity_ofOrientation_apply [Fintype ι] [h : Nonempty (Basis ι ℝ V)]
    (o : Orientation ℝ V ι) (φ : V [⋀^ι]→ₗ[ℝ] W) (b : ι → V) :
    (ofOrientation o φ).normDensity b = ‖φ b‖ := by
  classical
  rw [normDensity_apply, ofOrientation_apply, norm_smul]
  by_cases hb : LinearIndependent ℝ b ∧ Submodule.span ℝ (Set.range b) = ⊤
  · rw [Real.norm_eq_abs, o.abs_frameSign_of_linearIndependent hb.1 hb.2, one_mul]
  · rw [φ.eq_smulRight_basis_det h.some, AlternatingMap.smulRight_apply,
      not_not.1 (mt isUnit_iff_ne_zero.2 (mt h.some.is_basis_iff_det.2 hb)), zero_smul,
      norm_zero, mul_zero]

/-- The module of the density of a top-degree alternating map does not depend on the
orientation. -/
lemma normDensity_ofOrientation [Fintype ι] (o o' : Orientation ℝ V ι) (φ : V [⋀^ι]→ₗ[ℝ] W) :
    (ofOrientation o φ).normDensity = (ofOrientation o' φ).normDensity := by
  rcases isEmpty_or_nonempty (Basis ι ℝ V) with h | h
  · exact Subsingleton.elim _ _
  · exact ext fun b ↦ by rw [normDensity_ofOrientation_apply, normDensity_ofOrientation_apply]

end Norm

section Unit

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

@[simp]
lemma unit_zero : (0 : Module.AbsDensity ℝ V W ι).unit = 0 :=
  dite_eq_right fun ⟨_, hb⟩ ↦ hb rfl

/-- The direction of a nonzero density is a unit vector. -/
lemma norm_unit {ρ : Module.AbsDensity ℝ V W ι} (hρ : ρ ≠ 0) : ‖ρ.unit‖ = 1 := by
  rw [unit, dite_eq_left (exists_apply_ne_zero hρ)]
  exact norm_smul_inv_norm (exists_apply_ne_zero hρ).choose_spec

@[simp]
lemma unit_eq_zero_iff {ρ : Module.AbsDensity ℝ V W ι} : ρ.unit = 0 ↔ ρ = 0 :=
  ⟨fun h ↦ by_contra fun hρ ↦ one_ne_zero (by rw [← norm_unit hρ, h, norm_zero]),
    fun h ↦ h ▸ unit_zero⟩

variable [Fintype ι]

/-- On two frames where it does not vanish, a density has the same direction. -/
lemma inv_norm_smul_apply_eq (ρ : Module.AbsDensity ℝ V W ι) {b b' : ι → V} (hb : ρ b ≠ 0)
    (hb' : ρ b' ≠ 0) : ‖ρ b‖⁻¹ • ρ b = ‖ρ b'‖⁻¹ • ρ b' := by
  classical
  obtain ⟨e, -⟩ := ρ.exists_basis_coe_eq_of_apply_ne_zero hb
  have key : ∀ c, ρ c ≠ 0 → ‖ρ c‖⁻¹ • ρ c = ‖ρ e‖⁻¹ • ρ e := by
    intro c hc
    have hd : |e.det c| ≠ 0 := by
      intro hd
      rw [ρ.apply_eq_det_smul e, MulChar.abs_apply, hd, zero_smul] at hc
      exact hc rfl
    rw [ρ.apply_eq_det_smul e c, MulChar.abs_apply, norm_smul, Real.norm_eq_abs, abs_abs,
      smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hd, one_mul]
  rw [key b hb, key b' hb']

/-- **The direction does not depend on the frame**: it is `ρ b / ‖ρ b‖` on any frame where `ρ`
does not vanish. -/
lemma unit_eq (ρ : Module.AbsDensity ℝ V W ι) {b : ι → V} (hb : ρ b ≠ 0) :
    ρ.unit = ‖ρ b‖⁻¹ • ρ b := by
  have hex : ∃ b, ρ b ≠ 0 := ⟨b, hb⟩
  rw [unit, dite_eq_left hex]
  exact inv_norm_smul_apply_eq ρ hex.choose_spec hb

/-- **Polar decomposition** (Bourbaki, *Variétés* 10.4.3, pointwise): a vector-valued density is
its pointwise norm times its direction. -/
lemma unit_smul_normDensity (ρ : Module.AbsDensity ℝ V W ι) (b : ι → V) :
    ρ.normDensity b • ρ.unit = ρ b := by
  by_cases hb : ρ b = 0
  · rw [normDensity_apply, hb, norm_zero, zero_smul]
  · rw [unit_eq ρ hb, normDensity_apply, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hb),
      one_smul]

lemma unit_smul_of_pos (ρ : Module.AbsDensity ℝ V W ι) {c : ℝ} (hc : 0 < c) :
    (c • ρ).unit = ρ.unit := by
  by_cases hρ : ρ = 0
  · rw [hρ, smul_zero]
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  have hcb : (c • ρ) b ≠ 0 := by rw [smul_apply]; exact smul_ne_zero hc.ne' hb
  rw [unit_eq _ hcb, unit_eq ρ hb, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
    smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

@[simp]
lemma unit_neg (ρ : Module.AbsDensity ℝ V W ι) : (-ρ).unit = -ρ.unit := by
  by_cases hρ : ρ = 0
  · rw [hρ, neg_zero, unit_zero, neg_zero]
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  rw [unit_eq _ (by rwa [neg_apply, neg_ne_zero]), unit_eq ρ hb, neg_apply, norm_neg, smul_neg]

end Unit

section Topological

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [AddCommGroup W]
  [Module ℝ W]

/-- The `|det|` law for a continuous linear endomorphism. -/
lemma map_comp_continuousLinearMap (ρ : Module.AbsDensity ℝ V W ι) (L : V →L[ℝ] V)
    (b : ι → V) : ρ (⇑L ∘ b) = |L.det| • ρ b :=
  ρ.map_comp (L : V →ₗ[ℝ] V) b

end Topological

/-- In a space of dimension `n`, there is a basis indexed by `Fin n`. -/
instance nonempty_basis_fin_of_fact {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} [Fact (finrank K V = n)] : Nonempty (Basis (Fin n) K V) :=
  ⟨finBasisOfFinrankEq K V Fact.out⟩

end Module.Density

namespace Module.AbsDensity

variable {K V ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- Zero scales a scalar density to zero, with the pointwise scalar action. -/
@[simp]
lemma zero_smul (ρ : Module.AbsDensity K V K ι) : (0 : K) • ρ = 0 :=
  Density.ext fun b ↦ _root_.zero_smul K (ρ b)

/-- A scalar multiple of the zero scalar density is zero. -/
@[simp]
lemma smul_zero (a : K) : a • (0 : Module.AbsDensity K V K ι) = 0 :=
  Density.ext fun _ ↦ _root_.smul_zero a

/-- Addition of coefficients distributes over the pointwise action on scalar densities. -/
@[simp]
lemma add_smul (a b : K) (ρ : Module.AbsDensity K V K ι) :
    (a + b) • ρ = a • ρ + b • ρ :=
  Density.ext fun v ↦ _root_.add_smul a b (ρ v)

/-- Subtraction of coefficients distributes over the pointwise action on scalar densities. -/
@[simp]
lemma sub_smul (a b : K) (ρ : Module.AbsDensity K V K ι) :
    (a - b) • ρ = a • ρ - b • ρ :=
  Density.ext fun v ↦ _root_.sub_smul a b (ρ v)

end Module.AbsDensity

namespace MulChar

/-- `x ↦ |x| ^ s` on the nonzero reals, `0` at `0`: the character of the `s`-densities, the
half-densities at `s = 1 / 2` (`MulChar.absRpow_apply` for `s ≠ 0`). -/
noncomputable def absRpow (s : ℝ) : MulChar ℝ ℝ :=
  MulChar.ofUnitHom
    ({ toFun := fun u ↦ |(u : ℝ)| ^ s
       map_one' := by rw [Units.val_one, abs_one, Real.one_rpow]
       map_mul' := fun u v ↦ by
         rw [Units.val_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] } :
      ℝˣ →* ℝ).toHomUnits

lemma absRpow_apply_of_ne_zero (s : ℝ) {x : ℝ} (hx : x ≠ 0) : absRpow s x = |x| ^ s := by
  rw [← Units.val_mk0 hx, absRpow, MulChar.ofUnitHom_coe]
  rfl

@[simp]
lemma absRpow_apply {s : ℝ} (hs : s ≠ 0) (x : ℝ) : absRpow s x = |x| ^ s := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [MulChar.map_zero, abs_zero, Real.zero_rpow hs]
  · exact absRpow_apply_of_ne_zero s hx

/-- The `1`-densities are the densities. -/
lemma absRpow_one : absRpow 1 = MulChar.abs ℝ :=
  MulChar.ext' fun x ↦ by rw [absRpow_apply one_ne_zero, Real.rpow_one, abs_apply]

end MulChar
