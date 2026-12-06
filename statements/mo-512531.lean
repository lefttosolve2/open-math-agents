import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Properties of the numerical semigroup of very ample multiples of an ample divisor

Source: https://mathoverflow.net/questions/512531
Author: Tuong Le

Let `L` be an ample invertible sheaf (Cartier divisor) on a projective variety `X` over a field `k`,
and let `S` denote the set of positive integers `m` such that `L^{\otimes m}` is very ample over
`k`. Then `S ∪ {0}` is a numerical semigroup (contains `0`, is closed under addition, and has finite
complement in `ℕ`). Tuong Le asked which numerical semigroups arise in this way, whether they must
satisfy any additional constraint beyond being a numerical semigroup, and whether the answer depends
on the base field `k`. We formalize the exact characterization over every field `k`: a subset of `ℕ`
arises as `S ∪ {0}` for an ample invertible sheaf on an integral proper (hence projective) scheme
over `k` if and only if it is a numerical semigroup.
-/

namespace OMA.S_mo_512531

open AlgebraicGeometry CategoryTheory TopologicalSpace

/-- A subset `S ⊆ ℕ` is a numerical semigroup if it contains `0`, is closed under addition, and has
finite complement in `ℕ`. -/
def IsNumericalSemigroup (S : Set ℕ) : Prop :=
  0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ Sᶜ.Finite

/-- Standard total-degree grading on the polynomial ring `k[X_0, …, X_n]`. -/
noncomputable abbrev polyGrading (k : Type) [CommRing k] (n : ℕ) :
    ℕ → Submodule k (MvPolynomial (Fin (n + 1)) k) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

/-- Projective `n`-space `ℙ^n_k = Proj k[X_0, …, X_n]` over a commutative ring `k`. -/
noncomputable def projectiveSpace (k : Type) [CommRing k] (n : ℕ) : Scheme.{0} :=
  @Proj _ _ _ _ _ (polyGrading k n) MvPolynomial.gradedAlgebra

/-- Canonical structure morphism `ℙ^n_k ⟶ Spec k`. -/
noncomputable def projectiveSpaceToSpec (k : Type) [CommRing k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (.of k) :=
  let _ : GradedAlgebra (polyGrading k n) := MvPolynomial.gradedAlgebra
  Proj.toSpecZero (polyGrading k n) ≫
    Spec.map (CommRingCat.ofHom
      { toFun := fun r => ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C (Fin (n + 1)) r⟩
        map_one' := Subtype.ext MvPolynomial.C_1
        map_mul' := fun _ _ => Subtype.ext MvPolynomial.C_mul
        map_zero' := Subtype.ext MvPolynomial.C_0
        map_add' := fun _ _ => Subtype.ext MvPolynomial.C_add })

/-- Prime-complement submonoid in `k[X_0, …, X_n]` at a point `x ∈ ℙ^n_k`. -/
noncomputable abbrev serreSubmonoid (k : Type) [CommRing k] (n : ℕ)
    (x : projectiveSpace k n) : Submonoid (MvPolynomial (Fin (n + 1)) k) :=
  let _ : GradedAlgebra (polyGrading k n) := MvPolynomial.gradedAlgebra
  @Ideal.primeCompl _ _ x.asHomogeneousIdeal.toIdeal x.isPrime

/-- Stalk-wise homogeneous degree-`1` local-fraction predicate defining `𝒪_{ℙ^n_k}(1)` on an open
subset `U ⊆ ℙ^n_k`. -/
def IsSerreTwistOneSection (k : Type) [CommRing k] (n : ℕ)
    (U : (projectiveSpace k n).Opens)
    (s : ∀ x : U, Localization (serreSubmonoid k n x.1)) : Prop :=
  ∀ x : U, ∃ (V : (projectiveSpace k n).Opens) (_ : x.1 ∈ V) (hVU : V ≤ U)
    (d : ℕ) (r t : MvPolynomial (Fin (n + 1)) k)
    (ht : ∀ y : V, t ∈ serreSubmonoid k n y.1),
    r.IsHomogeneous (d + 1) ∧ t.IsHomogeneous d ∧
    ∀ y : V, s ⟨y.1, hVU y.2⟩ = Localization.mk r ⟨t, ht y⟩

/-- Additive subgroup of homogeneous degree-`1` local fractions over an open subset `U ⊆ ℙ^n_k`. -/
noncomputable def serreTwistOneAddSubgroup (k : Type) [CommRing k] (n : ℕ)
    (U : (projectiveSpace k n).Opens) :
    AddSubgroup (∀ x : U, Localization (serreSubmonoid k n x.1)) where
  carrier := {s | IsSerreTwistOneSection k n U s}
  zero_mem' x := ⟨U, x.2, le_rfl, 0, 0, 1,
    fun y => (serreSubmonoid k n y.1).one_mem,
    MvPolynomial.isHomogeneous_zero (Fin (n + 1)) k 1,
    MvPolynomial.isHomogeneous_one (Fin (n + 1)) k,
    fun _ => (Localization.mk_zero _).symm⟩
  add_mem' {_ _} ha hb x :=
    let ⟨V₁, hx₁, h₁, d₁, r₁, t₁, ht₁, hr₁, htd₁, he₁⟩ := ha x
    let ⟨V₂, hx₂, _, d₂, r₂, t₂, ht₂, hr₂, htd₂, he₂⟩ := hb x
    ⟨V₁ ⊓ V₂, ⟨hx₁, hx₂⟩, inf_le_left.trans h₁, d₁ + d₂,
      t₂ * r₁ + t₁ * r₂, t₁ * t₂,
      fun y => (serreSubmonoid k n y.1).mul_mem (ht₁ ⟨y.1, y.2.1⟩) (ht₂ ⟨y.1, y.2.2⟩),
      (add_assoc d₁ d₂ 1 ▸ (add_comm d₂ d₁ ▸ htd₂.mul hr₁ : (t₂ * r₁).IsHomogeneous
        (d₁ + d₂ + 1))).add (add_assoc d₁ d₂ 1 ▸ htd₁.mul hr₂),
      htd₁.mul htd₂,
      fun y =>
        let s₁ : serreSubmonoid k n y.1 := ⟨t₁, ht₁ ⟨y.1, y.2.1⟩⟩
        let s₂ : serreSubmonoid k n y.1 := ⟨t₂, ht₂ ⟨y.1, y.2.2⟩⟩
        ((congrArg₂ HAdd.hAdd (he₁ ⟨y.1, y.2.1⟩) (he₂ ⟨y.1, y.2.2⟩)).trans
          (Localization.add_mk r₁ s₁ r₂ s₂)).trans
          (congrArg (fun z => Localization.mk z (s₁ * s₂)) (add_comm _ _))⟩
  neg_mem' {_} ha x :=
    let ⟨V, hx, h, d, r, t, ht, hr, htd, he⟩ := ha x
    ⟨V, hx, h, d, -r, t, ht, hr.neg, htd,
      fun y => (congrArg Neg.neg (he y)).trans
        (Localization.neg_mk r (⟨t, ht y⟩ : serreSubmonoid k n y.1))⟩

/-- The presheaf of abelian groups of homogeneous degree-`1` local fractions on `ℙ^n_k`. -/
noncomputable def serreTwistOneAbPresheaf (k : Type) [CommRing k] (n : ℕ) :
    (projectiveSpace k n).Opensᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (serreTwistOneAddSubgroup k n U.unop)
  map {U V} i := AddCommGrpCat.ofHom
    { toFun := fun (s : serreTwistOneAddSubgroup k n U.unop) =>
        (⟨fun x => s.1 (i.unop x), fun x =>
          let ⟨W, hxW, _, d, r, t, ht, hr, htd, he⟩ :=
            (s.2 : IsSerreTwistOneSection k n U.unop s.1) (i.unop x)
          ⟨V.unop ⊓ W, ⟨x.2, hxW⟩, inf_le_left, d, r, t,
            fun y => ht ⟨y.1, y.2.2⟩, hr, htd, fun y => he ⟨y.1, y.2.2⟩⟩⟩ :
          serreTwistOneAddSubgroup k n V.unop)
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => Subtype.ext rfl)
  map_comp _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => Subtype.ext rfl)

/-- The presheaf of `𝒪_{ℙ^n_k}`-modules of homogeneous degree-`1` local fractions on `ℙ^n_k`. -/
noncomputable def serreTwistOnePresheaf (k : Type) [CommRing k] (n : ℕ) :
    (projectiveSpace k n).PresheafOfModules :=
  let _ : GradedAlgebra (polyGrading k n) := MvPolynomial.gradedAlgebra
  let _ (U : (projectiveSpace k n).Opensᵒᵖ) :
      Module ((projectiveSpace k n).ringCatSheaf.obj.obj U)
        ((serreTwistOneAbPresheaf k n).obj U) :=
    { smul := fun (c : Γ(projectiveSpace k n, U.unop))
          (a : serreTwistOneAddSubgroup k n U.unop) =>
        (⟨fun y => HomogeneousLocalization.val (c.1 y) * a.1 y, fun y =>
          Exists.elim (c.2 y) fun V₁ hV₁ => Exists.elim hV₁ fun hx₁ hV₁' =>
          Exists.elim hV₁' fun _ hi₁ => Exists.elim hi₁ fun d₁ hd₁ =>
          Exists.elim hd₁ fun r₁ hr₁' => Exists.elim hr₁' fun t₁ ht₁' =>
          Exists.elim ht₁' fun ht₁ he₁ => Exists.elim (a.2 y) fun V₂ hV₂ =>
          Exists.elim hV₂ fun hx₂ hV₂' => Exists.elim hV₂' fun h₂ hh₂ =>
          Exists.elim hh₂ fun d₂ hd₂ => Exists.elim hd₂ fun r₂ hr₂' =>
          Exists.elim hr₂' fun t₂ ht₂' => Exists.elim ht₂' fun ht₂ hrest =>
          ⟨V₁ ⊓ V₂, ⟨hx₁, hx₂⟩, inf_le_right.trans h₂, d₁ + d₂, r₁.1 * r₂, t₁.1 * t₂,
            fun z => (serreSubmonoid k n z.1).mul_mem (ht₁ ⟨z.1, z.2.1⟩) (ht₂ ⟨z.1, z.2.2⟩),
            add_assoc d₁ d₂ 1 ▸ r₁.2.mul hrest.1, t₁.2.mul hrest.2.1, fun z =>
              let s₁ : serreSubmonoid k n z.1 := ⟨t₁.1, ht₁ ⟨z.1, z.2.1⟩⟩
              let s₂ : serreSubmonoid k n z.1 := ⟨t₂, ht₂ ⟨z.1, z.2.2⟩⟩
              have hc : HomogeneousLocalization.val (c.1 ⟨z.1, h₂ z.2.2⟩) =
                  Localization.mk r₁.1 s₁ :=
                (congrArg HomogeneousLocalization.val (he₁ ⟨z.1, z.2.1⟩)).trans
                  (HomogeneousLocalization.val_mk _)
              (congrArg₂ HMul.hMul hc (hrest.2.2 ⟨z.1, z.2.2⟩)).trans
                (Localization.mk_mul r₁.1 r₂ s₁ s₂)⟩⟩ :
          serreTwistOneAddSubgroup k n U.unop)
      one_smul := fun _ => Subtype.ext (funext fun _ =>
        (congrArg (· * _) HomogeneousLocalization.val_one).trans (one_mul _))
      mul_smul := fun _ _ _ => Subtype.ext (funext fun _ =>
        (congrArg (· * _) (HomogeneousLocalization.val_mul _ _)).trans (mul_assoc _ _ _))
      smul_zero := fun _ => Subtype.ext (funext fun _ => mul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (funext fun _ => mul_add _ _ _)
      add_smul := fun _ _ _ => Subtype.ext (funext fun _ =>
        (congrArg (· * _) (HomogeneousLocalization.val_add _ _)).trans (add_mul _ _ _))
      zero_smul := fun _ => Subtype.ext (funext fun _ =>
        (congrArg (· * _) HomogeneousLocalization.val_zero).trans (zero_mul _)) }
  PresheafOfModules.ofPresheaf (serreTwistOneAbPresheaf k n) (fun _ _ _ _ _ => Subtype.ext rfl)

/-- The Serre twisting sheaf `𝒪_{ℙ^n_k}(1)` on `ℙ^n_k = Proj k[X_0, …, X_n]`. -/
noncomputable def serreTwistOne (k : Type) [CommRing k] (n : ℕ) :
    (projectiveSpace k n).Modules :=
  (PresheafOfModules.sheafification (𝟙 (projectiveSpace k n).ringCatSheaf.obj)).obj
    (serreTwistOnePresheaf k n)

/-- An `𝒪_X`-module `L` on a scheme `X` is invertible (locally free of rank `1`) if every point of
`X` has an open neighborhood `U` over which `L|_U` is isomorphic to `𝒪_U`. -/
def IsInvertibleSheaf {X : Scheme.{0}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj L ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- Tensor product `L ⊗_{𝒪_X} M` of two `𝒪_X`-modules on a scheme `X`. -/
noncomputable def tensorSheaf {X : Scheme.{0}} (L M : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.val M.val)

/-- The `m`-th tensor power `L^{\otimes m}` of an `𝒪_X`-module `L` (`L^{\otimes 0} = 𝒪_X`). -/
noncomputable def tensorPower {X : Scheme.{0}} (L : X.Modules) : ℕ → X.Modules
  | 0 => SheafOfModules.unit X.ringCatSheaf
  | m + 1 => tensorSheaf (tensorPower L m) L

/-- An `𝒪_X`-module `L` on a `k`-scheme `p : X ⟶ Spec k` is very ample over `k` if there exists a
closed immersion `ι : X ⟶ ℙ^n_k` over `Spec k` for some `n : ℕ` with `ι^* 𝒪_{ℙ^n_k}(1) ≅ L`. -/
def IsVeryAmpleOver (k : Type) [CommRing k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) (L : X.Modules) : Prop :=
  ∃ (n : ℕ) (ι : X ⟶ projectiveSpace k n),
    ι ≫ projectiveSpaceToSpec k n = p ∧ IsClosedImmersion ι ∧
    Nonempty ((Scheme.Modules.pullback ι).obj (serreTwistOne k n) ≅ L)

/-- An `𝒪_X`-module `L` on a proper `k`-scheme `p : X ⟶ Spec k` is ample over `k` if it is
invertible and some positive tensor power `L^{\otimes m}` is very ample over `k`. -/
def IsAmpleOver (k : Type) [CommRing k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) (L : X.Modules) : Prop :=
  IsInvertibleSheaf L ∧ ∃ m : ℕ, 0 < m ∧ IsVeryAmpleOver k p (tensorPower L m)

/-- The set `{0} ∪ {m ≥ 1 | L^{\otimes m} is very ample over k}` of very ample multiples of `L`
together with `0`. -/
def veryAmpleSemigroup (k : Type) [CommRing k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) (L : X.Modules) : Set ℕ :=
  {0} ∪ {m : ℕ | 0 < m ∧ IsVeryAmpleOver k p (tensorPower L m)}

/-- Over every field `k`, a subset `S ⊆ ℕ` arises as `{0} ∪ {m ≥ 1 | L^{\otimes m} is very ample}`
for an ample invertible sheaf `L` on an integral proper (hence projective) scheme `X` over `k` if
and only if `S` is a numerical semigroup. -/
theorem main :
    ∀ (k : Type) [Field k] (S : Set ℕ),
      (∃ (X : Scheme.{0}) (_ : IsIntegral X) (p : X ⟶ Spec (.of k))
          (_ : IsProper p) (L : X.Modules),
        IsAmpleOver k p L ∧ veryAmpleSemigroup k p L = S) ↔
        IsNumericalSemigroup S := by
  sorry

end OMA.S_mo_512531
