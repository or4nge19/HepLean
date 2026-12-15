/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.NumberTheory.MulChar.Basic

/-!
# Densities on a module: definitions

Let `χ : MulChar K R` be a multiplicative character of a commutative ring `K`.

## i. Overview

A `W`-valued
*`χ`-density* on a `K`-module `V`, read on frames `b : ι → V`, is a function of frames that scales
by `χ (det L)` under every linear endomorphism `L` of `V` and vanishes off the bases
(`Module.Density χ V W ι`). The instances of `χ` are the densities of the literature:

* `χ = MulChar.abs ℝ`, `x ↦ |x|`: the densities of Bourbaki (*Variétés* 10.1.5, 10.3.3) and Lang
  (XI §4), the objects a manifold integrates (`Module.AbsDensity`);
* `χ = x ↦ |x| ^ s`, `s ≠ 0`: the `s`-densities, the half-densities of geometric quantization at
  `s = 1 / 2`;
* `χ` the modulus `mod_K` of a locally compact field: Bourbaki's densities over `K`, whose module
  is a positive measure (*Variétés* 10.1.5–10.1.6);
* `χ = MulChar.sign K`: the scalars twisted by the orientation; an orientation is a sign-density
  of value `± 1` on bases (`Orientation.toSignDensity`);
* `χ` the identity character of a field: the top-degree alternating maps
  (`AlternatingMap.toDensity`).

A density on frames indexed by `ι` is nonzero only if `V` has a basis indexed by `ι`: the second
law makes the type `0` in every other index type, so there is no junk index, and a density is
determined by its value on one basis (`Module.Density.apply_eq_det_smul`).

This file also holds the sign of a frame against an orientation, the characters above, and the
constructors of densities; their theory is in
`PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Density.Basic`.

* `Orientation.frameSign`: the sign, `1`, `-1` or `0`, of a frame against an orientation.
* `MonoidWithZeroHom.toMulChar`, `MulChar.abs`, `MulChar.sign`: multiplicative characters of a
  field.
* `Module.Density χ V W ι`: the `χ`-densities, a module.
* `Module.AbsDensity K V W ι`: the densities of an ordered field, `χ = MulChar.abs K`.
* `Module.Density.ofBasis`, `Module.Density.domDomCongr`, `Module.Density.comap`,
  `Module.Density.prod`, `Module.Density.ratio`: constructions for every `χ`.
* `Module.Density.ofOrientation`, `Module.Density.ofTwisted`, `Module.Density.ofBilin`,
  `Module.Density.normDensity`, `Module.Density.unit`: the densities of a top form against an
  orientation, of a twisted top form and of a bilinear form; the pointwise norm and the direction.
* `Orientation.toSignDensity`, `AlternatingMap.toDensity`: orientations and top forms as
  densities.

**Implementation notes**

The character is a `MulChar` rather than a `K →*₀ R`: it kills the non-units, which is exactly
what makes the two laws compatible over a commutative ring, and over a field it is the same datum
(`MonoidWithZeroHom.toMulChar`). The frame law is stated for every linear endomorphism, so a
density is a total function of frames; the second law makes the type `0` when no basis is indexed
by `ι` (`Module.Density.eq_zero_of_isEmpty`). Constructors from objects that do have junk indices
(`Orientation`, `AlternatingMap`, bilinear forms) are `0` there.

Every definition here imports Mathlib only, and the proofs inside definition values cite Mathlib
lemmas or lemmas of this file, by `rw` and term mode. The comparator copies the definition files
of the library into its challenge file in dependency order: this file,
`PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Orientation.Defs`, then
`PhyslibAlpha.Mathematics.ForMathlib.Manifold.DifferentialForm.Defs`.

## ii. Key results

* `Orientation.frameSign`
* `ofBilin`
* `normDensity`
* `unit`

## iii. Table of contents

- A. Densities on a module

## iv. References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1.5–10.1.6,
  10.2.6, 10.3.3, 10.4.2–10.4.4.
* S. Lang, *Differential and Riemannian Manifolds*, X §1 and XI §4.
-/

/-!
## A. Densities on a module
-/

@[expose] public section

noncomputable section

open Module

section FrameSign

variable {K E ι : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup E]
  [Module K E]

/-- The sign of a frame against an orientation: `1`, `-1`, or `0` on a degenerate frame. -/
def Orientation.frameSign (o : Orientation K E ι) (v : ι → E) : K :=
  (SignType.sign (Module.Ray.someVector o v) : K)

end FrameSign

section Alternating

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Fintype ι]

/-- A top-degree alternating map with values in any module is the determinant against a basis
times its value on that basis. `AlternatingMap.eq_smul_basis_det` is the scalar case. -/
lemma AlternatingMap.eq_smulRight_basis_det [DecidableEq ι] (e : Basis ι R M)
    (f : M [⋀^ι]→ₗ[R] N) : f = e.det.smulRight (f e) :=
  Basis.ext_alternating e fun i hi ↦ by
    have hσ : (fun j ↦ e (i j)) =
        ⇑e ∘ ⇑(Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)) := rfl
    rw [hσ, AlternatingMap.map_perm, AlternatingMap.smulRight_apply, AlternatingMap.map_perm,
      e.det_self, Units.smul_def, Units.smul_def, smul_one_smul]

/-- A top-degree alternating map with values in any module scales by `det L` under a linear
endomorphism `L`; the basis only witnesses that the degree is the rank. -/
lemma AlternatingMap.apply_comp_eq_det_smul (e : Basis ι R M) (f : M [⋀^ι]→ₗ[R] N)
    (L : M →ₗ[R] M) (v : ι → M) : f (⇑L ∘ v) = LinearMap.det L • f v := by
  classical
  rw [f.eq_smulRight_basis_det e, AlternatingMap.smulRight_apply, AlternatingMap.smulRight_apply,
    e.det_comp, mul_smul]

/-- The determinant of the endomorphism carrying a basis onto a frame is the determinant of the
frame against the basis. -/
lemma Module.Basis.det_constr [DecidableEq ι] (e : Basis ι R M) (v : ι → M) :
    LinearMap.det (e.constr R v) = e.det v := by
  rw [← mul_one (LinearMap.det _), ← e.det_self, ← e.det_comp]
  exact congrArg e.det (funext (e.constr_basis R v))

/-- The determinant against `e` of the image under `f` of a frame of the source factors through
any basis `e'` of the source. -/
lemma Module.Basis.det_comp_eq_mul [DecidableEq ι] {M' : Type*} [AddCommGroup M']
    [Module R M'] (e : Basis ι R M) (e' : Basis ι R M') (f : M' →ₗ[R] M) (v : ι → M') :
    e.det (⇑f ∘ v) = e.det (⇑f ∘ ⇑e') * e'.det v :=
  congrArg (fun φ : M' [⋀^ι]→ₗ[R] R ↦ φ v)
    (AlternatingMap.eq_smul_basis_det e' (e.det.compLinearMap f))

end Alternating

section MulChar

/-- A homomorphism of monoids with zero out of a commutative group with zero is a multiplicative
character: its only non-unit is `0`, which it sends to `0`. -/
def MonoidWithZeroHom.toMulChar {G₀ R : Type*} [CommGroupWithZero G₀] [CommMonoidWithZero R]
    (f : G₀ →*₀ R) : MulChar G₀ R where
  toMonoidHom := f
  map_nonunit' a ha := by
    rw [not_not.1 (mt isUnit_iff_ne_zero.2 ha)]
    exact f.map_zero

@[simp]
lemma MonoidWithZeroHom.toMulChar_apply {G₀ R : Type*} [CommGroupWithZero G₀]
    [CommMonoidWithZero R] (f : G₀ →*₀ R) (a : G₀) : f.toMulChar a = f a :=
  rfl

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The absolute value of an ordered field, as a multiplicative character. -/
def MulChar.abs : MulChar K K :=
  (absHom : K →*₀ K).toMulChar

/-- The sign of an ordered field, as a multiplicative character. -/
def MulChar.sign : MulChar K K :=
  (SignType.castHom.comp signHom : K →*₀ K).toMulChar

variable {K}

@[simp]
lemma MulChar.abs_apply (x : K) : MulChar.abs K x = |x| :=
  rfl

@[simp]
lemma MulChar.sign_apply (x : K) : MulChar.sign K x = (SignType.sign x : K) :=
  rfl

end MulChar

section Density

/-- A `W`-valued *`χ`-density* on the `K`-module `V`, read on frames `ι → V`: a function of
frames that scales by `χ (det L)` under every linear endomorphism `L` of `V`, and that vanishes on
the frames that are not bases. For `χ = |·|` these are the densities of Bourbaki (*Variétés*
10.1.5, 10.3.3) and Lang (XI §4). -/
structure Module.Density {K R : Type*} [CommRing K] [CommMonoidWithZero R] (χ : MulChar K R)
    (V W ι : Type*) [AddCommGroup V] [Module K V] [Zero W] [SMul R W] where
  /-- The value on a frame. -/
  toFun : (ι → V) → W
  /-- The value scales by `χ (det L)` under a linear endomorphism `L`. -/
  map_comp' : ∀ (L : V →ₗ[K] V) (b : ι → V), toFun (⇑L ∘ b) = χ (LinearMap.det L) • toFun b
  /-- The value vanishes off the bases. -/
  map_eq_zero_of_not_basis' : ∀ b : ι → V,
    ¬(LinearIndependent K b ∧ Submodule.span K (Set.range b) = ⊤) → toFun b = 0

namespace Module.Density

variable {K : Type*} [CommRing K] {V ι : Type*} [AddCommGroup V] [Module K V]

section Basic

variable {R : Type*} [CommMonoidWithZero R] {χ : MulChar K R} {W : Type*} [Zero W] [SMul R W]

instance instFunLike : FunLike (Module.Density χ V W ι) (ι → V) W where
  coe := toFun
  coe_injective ρ σ h := by
    cases ρ
    cases σ
    congr

/-- A density scales by `χ (det L)` under a linear endomorphism `L`. -/
lemma map_comp (ρ : Module.Density χ V W ι) (L : V →ₗ[K] V) (b : ι → V) :
    ρ (⇑L ∘ b) = χ (LinearMap.det L) • ρ b :=
  ρ.map_comp' L b

/-- A density vanishes on the frames that are not bases. -/
lemma map_eq_zero_of_not_basis (ρ : Module.Density χ V W ι) {b : ι → V}
    (hb : ¬(LinearIndependent K b ∧ Submodule.span K (Set.range b) = ⊤)) : ρ b = 0 :=
  ρ.map_eq_zero_of_not_basis' b hb

/-- **No junk index**: without a basis indexed by `ι`, every density vanishes. -/
lemma apply_eq_zero_of_isEmpty [IsEmpty (Basis ι K V)] (ρ : Module.Density χ V W ι)
    (b : ι → V) : ρ b = 0 :=
  ρ.map_eq_zero_of_not_basis fun h ↦ IsEmpty.false (Basis.mk h.1 h.2.ge)

/-- **The line law**: a density is determined by its value on one basis. -/
lemma apply_eq_det_smul [Fintype ι] [DecidableEq ι] (ρ : Module.Density χ V W ι)
    (e : Basis ι K V) (b : ι → V) : ρ b = χ (e.det b) • ρ e := by
  rw [← e.det_constr b, ← ρ.map_comp]
  exact congrArg ρ (funext (e.constr_basis K b)).symm

end Basic

section Group

variable {R : Type*} [CommSemiring R] {χ : MulChar K R} {W : Type*} [AddCommGroup W]
  [Module R W]

instance instZero : Zero (Module.Density χ V W ι) :=
  ⟨⟨fun _ ↦ 0, fun _ _ ↦ (smul_zero _).symm, fun _ _ ↦ rfl⟩⟩

instance instAdd : Add (Module.Density χ V W ι) :=
  ⟨fun ρ σ ↦ ⟨fun b ↦ ρ b + σ b, fun L b ↦ by rw [ρ.map_comp, σ.map_comp, smul_add],
    fun b hb ↦ by rw [ρ.map_eq_zero_of_not_basis hb, σ.map_eq_zero_of_not_basis hb, add_zero]⟩⟩

instance instNeg : Neg (Module.Density χ V W ι) :=
  ⟨fun ρ ↦ ⟨fun b ↦ -ρ b, fun L b ↦ by rw [ρ.map_comp, smul_neg],
    fun b hb ↦ by rw [ρ.map_eq_zero_of_not_basis hb, neg_zero]⟩⟩

instance instSub : Sub (Module.Density χ V W ι) :=
  ⟨fun ρ σ ↦ ⟨fun b ↦ ρ b - σ b, fun L b ↦ by rw [ρ.map_comp, σ.map_comp, smul_sub],
    fun b hb ↦ by rw [ρ.map_eq_zero_of_not_basis hb, σ.map_eq_zero_of_not_basis hb, sub_zero]⟩⟩

instance instSMul {S : Type*} [SMulZeroClass S W] [SMulCommClass S R W] :
    SMul S (Module.Density χ V W ι) :=
  ⟨fun c ρ ↦ ⟨fun b ↦ c • ρ b, fun L b ↦ by rw [ρ.map_comp, smul_comm],
    fun b hb ↦ by rw [ρ.map_eq_zero_of_not_basis hb, smul_zero]⟩⟩

instance instAddCommGroup : AddCommGroup (Module.Density χ V W ι) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {S : Type*} [Semiring S] [Module S W] [SMulCommClass S R W] :
    Module S (Module.Density χ V W ι) :=
  DFunLike.coe_injective.module S ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Without a basis indexed by `ι`, the only density is `0`. -/
lemma eq_zero_of_isEmpty [IsEmpty (Basis ι K V)] (ρ : Module.Density χ V W ι) : ρ = 0 :=
  DFunLike.coe_injective (funext ρ.apply_eq_zero_of_isEmpty)

/-- Reindexing the frames along an equivalence of index types. -/
def domDomCongr {ι' : Type*} (σ : ι ≃ ι') (ρ : Module.Density χ V W ι) :
    Module.Density χ V W ι' :=
  ⟨fun b ↦ ρ (b ∘ ⇑σ), fun L b ↦ ρ.map_comp L (b ∘ ⇑σ), fun b hb ↦
    ρ.map_eq_zero_of_not_basis fun h ↦ hb
      ⟨(linearIndependent_equiv σ).1 h.1, by rw [← h.2, Set.range_comp, σ.range_eq_univ,
        Set.image_univ]⟩⟩

variable [Fintype ι] [DecidableEq ι]

/-- The density `b ↦ χ (e.det b) • w`, the unique one with value `w` on the basis `e`. -/
def ofBasis (e : Basis ι K V) (w : W) : Module.Density χ V W ι :=
  ⟨fun b ↦ χ (e.det b) • w, fun L b ↦ by rw [e.det_comp, map_mul, mul_smul],
    fun _ hb ↦ by rw [χ.map_nonunit (mt e.is_basis_iff_det.2 hb), zero_smul]⟩

end Group

section Comap

variable {R : Type*} [CommSemiring R] {χ : MulChar K R} {W : Type*} [AddCommGroup W]
  [Module R W] {V' : Type*} [AddCommGroup V'] [Module K V']
  [Fintype ι]

open Classical in
/-- The **pullback** of a density along a linear map `f : V' →ₗ[K] V`: `b ↦ ρ (f ∘ b)` when `V'`
has a basis indexed by `ι` (`Module.Density.comap_apply`), `0` otherwise. It is linear in `ρ`
(`Module.Density.comapₗ`), and a non-injective `f` gives `0`. -/
def comap (f : V' →ₗ[K] V) (ρ : Module.Density χ V W ι) : Module.Density χ V' W ι :=
  if h : Nonempty (Basis ι K V') then
    ⟨fun b ↦ ρ (⇑f ∘ b), fun L b ↦ by
      rcases isEmpty_or_nonempty (Basis ι K V) with hV | hV
      · rw [ρ.apply_eq_zero_of_isEmpty, ρ.apply_eq_zero_of_isEmpty, smul_zero]
      · let e := hV.some
        rw [ρ.apply_eq_det_smul e (⇑f ∘ (⇑L ∘ b)), ρ.apply_eq_det_smul e (⇑f ∘ b),
          e.det_comp_eq_mul h.some f (⇑L ∘ b), e.det_comp_eq_mul h.some f b, h.some.det_comp,
          mul_left_comm, map_mul, mul_smul],
      fun b hb ↦ by
      rcases isEmpty_or_nonempty (Basis ι K V) with hV | hV
      · exact ρ.apply_eq_zero_of_isEmpty _
      · let e := hV.some
        rw [ρ.apply_eq_det_smul e (⇑f ∘ b), e.det_comp_eq_mul h.some f b,
          χ.map_nonunit fun hu ↦ mt h.some.is_basis_iff_det.2 hb (isUnit_of_mul_isUnit_right hu),
          zero_smul]⟩
  else 0

end Comap

section Prod

variable {R : Type*} [CommSemiring R] {χ : MulChar K R} {W : Type*} [AddCommGroup W]
  [Module R W] {V' ι' : Type*} [AddCommGroup V'] [Module K V']

open Classical in
/-- The **product** of a scalar density on `V` and a `W`-valued density on `V'` (Bourbaki,
*Variétés* 10.2.6): `ofBasis (e.prod e') (ρ e • σ e')` for bases `e` of `V` and `e'` of `V'`,
which does not depend on them (`Module.Density.prod_eq_ofBasis`), and `0` when `ι` or `ι'` is
infinite or `V` or `V'` has no basis indexed by its frames. On a product frame it is the product
of the values (`Module.Density.prod_apply_sumElim`). -/
def prod (ρ : Module.Density χ V R ι) (σ : Module.Density χ V' W ι') :
    Module.Density χ (V × V') W (ι ⊕ ι') :=
  if h : Finite ι ∧ Finite ι' ∧ Nonempty (Basis ι K V) ∧ Nonempty (Basis ι' K V') then
    letI := @Fintype.ofFinite ι h.1
    letI := @Fintype.ofFinite ι' h.2.1
    ofBasis (h.2.2.1.some.prod h.2.2.2.some) (ρ h.2.2.1.some • σ h.2.2.2.some)
  else 0

end Prod

section Ratio

variable {R : Type*} [Field R] {χ : MulChar K R}

open Classical in
/-- The ratio `σ / ρ` of two scalar densities: their quotient on a frame where `ρ` does not
vanish, `0` if `ρ = 0`. It does not depend on the frame (`Module.Density.ratio_eq`). -/
def ratio (σ ρ : Module.Density χ V R ι) : R :=
  if h : ∃ b, ρ b ≠ 0 then σ h.choose / ρ h.choose else 0

end Ratio

end Module.Density

/-- The densities of an ordered field `K`, `χ = |·|` (Bourbaki, *Variétés* 10.1.5, 10.3.3; Lang,
XI §4): for `K = ℝ`, the objects a manifold integrates. -/
abbrev Module.AbsDensity (K V W ι : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [Zero W] [SMul K W] :=
  Module.Density (MulChar.abs K) V W ι

namespace Module.Density

section Ordered

variable {K V W ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module K W] [Fintype ι]

/-- The sign of a frame scales by the sign of `det L`, in the degree of the rank. -/
lemma _root_.Orientation.frameSign_comp_eq [DecidableEq ι] (e : Basis ι K V)
    (o : Orientation K V ι) (L : V →ₗ[K] V) (b : ι → V) :
    o.frameSign (⇑L ∘ b) = (SignType.sign (LinearMap.det L) : K) * o.frameSign b := by
  rw [Orientation.frameSign, Orientation.frameSign,
    (Module.Ray.someVector o).apply_comp_eq_det_smul e L b, smul_eq_mul, sign_mul,
    SignType.coe_mul]

open Classical in
/-- The density of a top-degree alternating map against an orientation (Bourbaki, *Variétés*
10.3.3, `ξ ⊗ ω`): `b ↦ o.frameSign b • φ b` when the degree is the rank, `0` otherwise. -/
def ofOrientation (o : Orientation K V ι) (φ : V [⋀^ι]→ₗ[K] W) : Module.AbsDensity K V W ι :=
  if h : Nonempty (Basis ι K V) then
    ⟨fun b ↦ o.frameSign b • φ b, fun L b ↦ by
      rw [o.frameSign_comp_eq h.some, φ.apply_comp_eq_det_smul h.some, MulChar.abs_apply,
        smul_smul, smul_smul, mul_right_comm, sign_mul_self],
      fun b hb ↦ by
      rw [φ.eq_smulRight_basis_det h.some, AlternatingMap.smulRight_apply,
        not_not.1 (mt isUnit_iff_ne_zero.2 (mt h.some.is_basis_iff_det.2 hb)), zero_smul,
        smul_zero]⟩
  else 0

open Classical in
/-- The density of a *twisted* top form (Bourbaki, *Variétés* 10.3.3), a function `η` of the
orientation: the density of its odd part against any orientation, which does not depend on the
orientation. For odd `η` it is `ofOrientation o (η o)` for every `o`
(`Module.Density.ofTwisted_eq`). -/
def ofTwisted (η : Orientation K V ι → V [⋀^ι]→ₗ[K] W) : Module.AbsDensity K V W ι :=
  if h : Nonempty (Basis ι K V) then
    ofOrientation h.some.orientation
      ((1 + 1 : K)⁻¹ • (η h.some.orientation - η (-h.some.orientation)))
  else 0

open Classical in
/-- An orientation as a sign-density (`χ = MulChar.sign K`): its frame sign, `± 1` on the bases,
when the degree is the rank, `0` otherwise. -/
def _root_.Orientation.toSignDensity (o : Orientation K V ι) :
    Module.Density (MulChar.sign K) V K ι :=
  if h : Nonempty (Basis ι K V) then
    ⟨o.frameSign, fun L b ↦ by rw [o.frameSign_comp_eq h.some, MulChar.sign_apply, smul_eq_mul],
      fun b hb ↦ by
      rw [Orientation.frameSign, (Module.Ray.someVector o).eq_smulRight_basis_det h.some,
        AlternatingMap.smulRight_apply,
        not_not.1 (mt isUnit_iff_ne_zero.2 (mt h.some.is_basis_iff_det.2 hb)), zero_smul,
        sign_zero, SignType.coe_zero]⟩
  else 0

end Ordered

section Field

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype ι]

open Classical in
/-- A top-degree alternating map as an `id`-density, when the degree is the rank; `0` otherwise.
-/
def _root_.AlternatingMap.toDensity (φ : V [⋀^ι]→ₗ[K] W) :
    Module.Density (MonoidWithZeroHom.id K).toMulChar V W ι :=
  if h : Nonempty (Basis ι K V) then
    ⟨φ, fun L b ↦ φ.apply_comp_eq_det_smul h.some L b, fun b hb ↦ by
      rw [φ.eq_smulRight_basis_det h.some, AlternatingMap.smulRight_apply,
        not_not.1 (mt isUnit_iff_ne_zero.2 (mt h.some.is_basis_iff_det.2 hb)), zero_smul]⟩
  else 0

end Field

section Real

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

/-- The Gram determinant of a frame is the squared determinant of the frame against a basis times
the Gram determinant of the basis. -/
lemma det_gram_eq [DecidableEq ι] (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : Basis ι ℝ V) (b : ι → V) :
    (Matrix.of fun i j ↦ g (b i) (b j)).det =
      e.det b * (Matrix.of fun i j ↦ g (e i) (e j)).det * e.det b := by
  have hG : (Matrix.of fun i j ↦ g (b i) (b j)) =
      LinearMap.toMatrix₂ e e (g.compl₁₂ (e.constr ℝ b) (e.constr ℝ b)) := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, LinearMap.compl₁₂_apply, e.constr_basis, e.constr_basis,
      Matrix.of_apply]
  have hG₀ : (Matrix.of fun i j ↦ g (e i) (e j)) = LinearMap.toMatrix₂ e e g := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, Matrix.of_apply]
  rw [hG, hG₀, LinearMap.toMatrix₂_compl₁₂ e e, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix, e.det_constr]

open Classical in
/-- The **volume density** of a bilinear form, of any signature, degenerate forms included:
`b ↦ √|det (g (b i) (b j))|` when the degree is the rank (O'Neill 7.19, Lang X §1), `0`
otherwise. -/
def ofBilin [DecidableEq ι] (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Module.AbsDensity ℝ V ℝ ι :=
  if h : Nonempty (Basis ι ℝ V) then
    ⟨fun b ↦ √|(Matrix.of fun i j ↦ g (b i) (b j)).det|, fun L b ↦ by
      have hG : (Matrix.of fun i j ↦ g ((⇑L ∘ b) i) ((⇑L ∘ b) j)).det =
          LinearMap.det L * LinearMap.det L * (Matrix.of fun i j ↦ g (b i) (b j)).det := by
        rw [det_gram_eq g h.some, det_gram_eq g h.some b, h.some.det_comp]
        ring
      rw [hG, abs_mul, Real.sqrt_mul (abs_nonneg _), abs_mul,
        Real.sqrt_mul_self (abs_nonneg _), MulChar.abs_apply, smul_eq_mul],
      fun b hb ↦ by
      rw [det_gram_eq g h.some,
        not_not.1 (mt isUnit_iff_ne_zero.2 (mt h.some.is_basis_iff_det.2 hb)), zero_mul,
        zero_mul, abs_zero, Real.sqrt_zero]⟩
  else 0

variable {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- The pointwise norm `b ↦ ‖ρ b‖` of a vector-valued density: Bourbaki's module `|ω|`
(*Variétés* 10.1.6, 10.4.4). -/
def normDensity (ρ : Module.AbsDensity ℝ V W ι) : Module.AbsDensity ℝ V ℝ ι :=
  ⟨fun b ↦ ‖ρ b‖, fun L b ↦ by
    rw [ρ.map_comp, norm_smul, MulChar.abs_apply, Real.norm_eq_abs, abs_abs, smul_eq_mul],
    fun b hb ↦ by rw [ρ.map_eq_zero_of_not_basis hb, norm_zero]⟩

open Classical in
/-- The *direction* of a density: `ρ b / ‖ρ b‖` on a frame where `ρ` does not vanish, `0` if
`ρ = 0`. For a normed `W` (`NormedAddCommGroup`) it does not depend on the frame
(`Module.Density.unit_eq`), and `ρ b = ρ.normDensity b • ρ.unit` (Bourbaki's polar decomposition of
the vector measure, *Variétés* 10.4.3). -/
def unit (ρ : Module.AbsDensity ℝ V W ι) : W :=
  if h : ∃ b, ρ b ≠ 0 then ‖ρ h.choose‖⁻¹ • ρ h.choose else 0

end Real

end Module.Density

end Density
