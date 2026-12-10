import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.DividedPowers.Basic
import Mathlib.RingTheory.DividedPowers.DPMorphism

/-!
# Are PD-, λ-, ψ-, and δ-rings monoids in a monoidal category?

Source: https://mathoverflow.net/questions/402815

Just as rings, `R`-algebras, graded algebras, dg-algebras, and differential rings are (commutative)
monoids in additive (symmetric) monoidal categories over `(Ab, ⊗_ℤ, ℤ)`, we resolve the exact
status of all four classes of "rings with power operations" asked in MO 402815:

1. **ψ-rings (YES)**: Both commutative `ψ`-rings and associative `ψ`-rings are realized as
   commutative monoids (resp. monoids) in the additive symmetric monoidal category of abelian
   groups with an action of the multiplicative monoid `(ℕ⁺, ·, 1)` equipped with the diagonal
   tensor product over `ℤ`.
2. **δ-rings (NO, for every prime `p`)**: Neither `CommMon C` nor `Mon C` can realize `p`-typical
   `δ`-rings over `CRing` (resp. `Ring`) for any additive (symmetric) monoidal category `C` with
   an additive strong monoidal forgetful functor to `(ModuleCat ℤ, ⊗_ℤ, ℤ)`.
3. **λ-rings (NO)**: Neither `CommMon C` nor `Mon C` can realize (special) `λ`-rings over `CRing`
   (resp. `Ring`) in any additive (symmetric) monoidal category over `(ModuleCat ℤ, ⊗_ℤ, ℤ)`.
4. **PD-rings (NO)**: Neither `CommMon C` nor `Mon C` can realize divided-power rings `(A, I, γ)`
   over `CRing` (resp. `Ring`) in any additive (symmetric) monoidal category over
   `(ModuleCat ℤ, ⊗_ℤ, ℤ)`.
5. **Essentiality of additivity (cocartesian collapse)**: If additivity of `C` is dropped, every
   category `D` with an initial object and binary coproducts admits a cocartesian symmetric
   monoidal structure `(D, ⨿, ⊥)` for which both `Mon D` and `CommMon D` are equivalent to `D`.
-/

namespace OMA.S_mo_402815

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

/-! ### 1. PD-rings (divided power rings) -/

/-- A divided power ring (PD-ring): a commutative ring `A`, an ideal `I ≤ A`, and a divided power
structure `γ` on `I`. -/
structure PDRing where
  carrier : Type 0
  commRing : CommRing carrier
  ideal : Ideal carrier
  dp : DividedPowers ideal

instance pdRingCommRing (R : PDRing) : CommRing R.carrier := R.commRing

/-- A morphism of PD-rings: a ring homomorphism preserving the PD-ideal and divided powers. -/
structure PDRingHom (R S : PDRing) where
  toRingHom : R.carrier →+* S.carrier
  isDPMorphism : R.dp.IsDPMorphism S.dp toRingHom

instance pdRingCategory : Category.{0} PDRing where
  Hom := PDRingHom
  id R :=
    { toRingHom := RingHom.id R.carrier
      isDPMorphism :=
        { ideal_comp := (Ideal.map_id R.ideal).le
          dpow_comp := fun _ _ => rfl } }
  comp f g :=
    { toRingHom := g.toRingHom.comp f.toRingHom
      isDPMorphism := DividedPowers.IsDPMorphism.comp _ g.isDPMorphism f.isDPMorphism }
  id_comp f :=
    ((fun {a b : PDRingHom _ _} (e : a.toRingHom = b.toRingHom) =>
      match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl) (RingHom.comp_id f.toRingHom))
  comp_id f :=
    ((fun {a b : PDRingHom _ _} (e : a.toRingHom = b.toRingHom) =>
      match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl) (RingHom.id_comp f.toRingHom))
  assoc _ _ _ := rfl

/-- Forgetful functor from PD-rings to commutative rings. -/
def pdRingForget : PDRing ⥤ CommRingCat.{0} where
  obj R := CommRingCat.of R.carrier
  map f := CommRingCat.ofHom (PDRingHom.toRingHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### 2. ψ-rings (commutative and associative rings with Adams operations) -/

/-- A commutative `ψ`-ring: a commutative ring equipped with a multiplicative monoid of ring
endomorphisms `ψ_n : A →+* A` (`n ≥ 1`) with `ψ_1 = id` and `ψ_{mn} = ψ_m ∘ ψ_n`. -/
structure PsiRing where
  carrier : Type 0
  commRing : CommRing carrier
  psi : ℕ+ → (carrier →+* carrier)
  psi_one : psi 1 = RingHom.id carrier
  psi_mul : ∀ m n : ℕ+, psi (m * n) = (psi m).comp (psi n)

instance psiRingCommRing (R : PsiRing) : CommRing R.carrier := R.commRing

/-- A morphism of commutative `ψ`-rings. -/
structure PsiRingHom (R S : PsiRing) where
  toRingHom : R.carrier →+* S.carrier
  map_psi : ∀ (n : ℕ+) (x : R.carrier), toRingHom (R.psi n x) = S.psi n (toRingHom x)

instance psiRingCategory : Category.{0} PsiRing where
  Hom := PsiRingHom
  id R := { toRingHom := RingHom.id R.carrier, map_psi := fun _ _ => rfl }
  comp f g :=
    { toRingHom := g.toRingHom.comp f.toRingHom
      map_psi := fun n x =>
        (congrArg g.toRingHom (f.map_psi n x)).trans (g.map_psi n (f.toRingHom x)) }
  id_comp f :=
    ((fun {a b : PsiRingHom _ _} (e : a.toRingHom = b.toRingHom) =>
      match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl) (RingHom.comp_id f.toRingHom))
  comp_id f :=
    ((fun {a b : PsiRingHom _ _} (e : a.toRingHom = b.toRingHom) =>
      match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl) (RingHom.id_comp f.toRingHom))
  assoc _ _ _ := rfl

/-- Forgetful functor from commutative `ψ`-rings to commutative rings. -/
def psiRingForget : PsiRing ⥤ CommRingCat.{0} where
  obj R := CommRingCat.of R.carrier
  map f := CommRingCat.ofHom (PsiRingHom.toRingHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An associative (not necessarily commutative) `ψ`-ring. -/
structure AssocPsiRing where
  carrier : Type 0
  ring : Ring carrier
  psi : ℕ+ → (carrier →+* carrier)
  psi_one : psi 1 = RingHom.id carrier
  psi_mul : ∀ m n : ℕ+, psi (m * n) = (psi m).comp (psi n)

instance assocPsiRingRing (R : AssocPsiRing) : Ring R.carrier := R.ring

/-- A morphism of associative `ψ`-rings. -/
structure AssocPsiRingHom (R S : AssocPsiRing) where
  toRingHom : R.carrier →+* S.carrier
  map_psi : ∀ (n : ℕ+) (x : R.carrier), toRingHom (R.psi n x) = S.psi n (toRingHom x)

instance assocPsiRingCategory : Category.{0} AssocPsiRing where
  Hom := AssocPsiRingHom
  id R := { toRingHom := RingHom.id R.carrier, map_psi := fun _ _ => rfl }
  comp f g :=
    { toRingHom := g.toRingHom.comp f.toRingHom
      map_psi := fun n x =>
        (congrArg g.toRingHom (f.map_psi n x)).trans (g.map_psi n (f.toRingHom x)) }
  id_comp f :=
    ((fun {a b : AssocPsiRingHom _ _} (e : a.toRingHom = b.toRingHom) =>
      match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl) (RingHom.comp_id f.toRingHom))
  comp_id f :=
    ((fun {a b : AssocPsiRingHom _ _} (e : a.toRingHom = b.toRingHom) =>
      match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl) (RingHom.id_comp f.toRingHom))
  assoc _ _ _ := rfl

/-- Forgetful functor from associative `ψ`-rings to associative rings. -/
def assocPsiRingForget : AssocPsiRing ⥤ RingCat.{0} where
  obj R := RingCat.of R.carrier
  map f := RingCat.ofHom (AssocPsiRingHom.toRingHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### 3. δ-rings (Joyal's `p`-derivations) -/

/-- A `p`-typical `δ`-ring (Joyal 1985; Bhatt–Scholze): a commutative ring `A` with a map
`δ : A → A` satisfying `δ(0) = δ(1) = 0`,
`δ(x + y) = δ(x) + δ(y) - ∑_{0 < i < p} (C(p, i) / p) x^i y^{p - i}`, and
`δ(xy) = x^p δ(y) + y^p δ(x) + p δ(x) δ(y)`. -/
structure DeltaRing (p : ℕ) where
  carrier : Type 0
  commRing : CommRing carrier
  delta : carrier → carrier
  delta_zero : delta 0 = 0
  delta_one : delta 1 = 0
  delta_add : ∀ x y : carrier,
    delta (x + y) = delta x + delta y -
      ∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : carrier) * x ^ i * y ^ (p - i)
  delta_mul : ∀ x y : carrier,
    delta (x * y) = x ^ p * delta y + y ^ p * delta x + (p : carrier) * delta x * delta y

instance deltaRingCommRing {p : ℕ} (R : DeltaRing p) : CommRing R.carrier := R.commRing

/-- A morphism of `δ`-rings. -/
structure DeltaRingHom {p : ℕ} (R S : DeltaRing p) where
  toRingHom : R.carrier →+* S.carrier
  map_delta : ∀ x : R.carrier, toRingHom (R.delta x) = S.delta (toRingHom x)

instance deltaRingCategory (p : ℕ) : Category.{0} (DeltaRing p) where
  Hom := DeltaRingHom
  id R := { toRingHom := RingHom.id R.carrier, map_delta := fun _ => rfl }
  comp f g :=
    { toRingHom := g.toRingHom.comp f.toRingHom
      map_delta := fun x =>
        (congrArg g.toRingHom (f.map_delta x)).trans (g.map_delta (f.toRingHom x)) }
  id_comp f :=
    ((fun {a b : DeltaRingHom _ _} (e : a.toRingHom = b.toRingHom) =>
      match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl) (RingHom.comp_id f.toRingHom))
  comp_id f :=
    ((fun {a b : DeltaRingHom _ _} (e : a.toRingHom = b.toRingHom) =>
      match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl) (RingHom.id_comp f.toRingHom))
  assoc _ _ _ := rfl

/-- Forgetful functor from `δ`-rings to commutative rings. -/
def deltaRingForget (p : ℕ) : DeltaRing p ⥤ CommRingCat.{0} where
  obj R := CommRingCat.of R.carrier
  map f := CommRingCat.ofHom (DeltaRingHom.toRingHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### 4. λ-rings (Grothendieck's special `λ`-rings) -/

/-- The `k`-th elementary symmetric polynomial in `n` variables over `ℤ`. -/
noncomputable def esymmPoly (n k : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, MvPolynomial.X i

/-- Characterization of the universal `λ`-ring multiplication polynomial
`P_n ∈ ℤ[X_1, …, X_n; Y_1, …, Y_n]`: evaluating `P_n` at `(e_1(x), …, e_n(x); e_1(y), …, e_n(y))`
equals `e_n({x_i y_j}_{1 ≤ i, j ≤ n})`. -/
def IsUniversalMulPoly (n : ℕ) (P : MvPolynomial (Fin n ⊕ Fin n) ℤ) : Prop :=
  MvPolynomial.aeval
    (Sum.elim
      (fun k : Fin n => MvPolynomial.rename Sum.inl (esymmPoly n (k.1 + 1)))
      (fun k : Fin n => MvPolynomial.rename Sum.inr (esymmPoly n (k.1 + 1)))) P =
    ∑ S ∈ (Finset.univ : Finset (Fin n × Fin n)).powersetCard n,
      ∏ p ∈ S, MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2)

/-- Characterization of the universal `λ`-ring composition polynomial
`P_{m, n} ∈ ℤ[X_1, …, X_{mn}]`: evaluating `P_{m, n}` at `(e_1(x), …, e_{mn}(x))` equals
`e_m({∏_{i ∈ S} x_i}_{|S| = n})`. -/
def IsUniversalCompPoly (m n : ℕ) (Q : MvPolynomial (Fin (m * n)) ℤ) : Prop :=
  MvPolynomial.aeval (fun k : Fin (m * n) => esymmPoly (m * n) (k.1 + 1)) Q =
    ∑ T ∈ ((Finset.univ : Finset (Fin (m * n))).powersetCard n).powersetCard m,
      ∏ S ∈ T, ∏ i ∈ S, MvPolynomial.X i

/-- A (special) `λ`-ring (Grothendieck; Knutson; Yau): a commutative ring `A` with operations
`λ^n : A → A` satisfying `λ^0(x) = 1`, `λ^1(x) = x`, `λ^n(1) = 0` (`n ≥ 2`),
`λ^n(x + y) = ∑_{i+j=n} λ^i(x) λ^j(y)`, and the universal multiplication and composition
polynomial identities for all `m, n`. -/
structure LambdaRing where
  carrier : Type 0
  commRing : CommRing carrier
  lam : ℕ → carrier → carrier
  lam_zero : ∀ x : carrier, lam 0 x = 1
  lam_one : ∀ x : carrier, lam 1 x = x
  lam_one_ring : ∀ n : ℕ, 2 ≤ n → lam n 1 = 0
  lam_add : ∀ (n : ℕ) (x y : carrier),
    lam n (x + y) = ∑ k ∈ Finset.antidiagonal n, lam k.1 x * lam k.2 y
  lam_mul : ∀ (n : ℕ) (P : MvPolynomial (Fin n ⊕ Fin n) ℤ), IsUniversalMulPoly n P →
    ∀ x y : carrier,
      lam n (x * y) = MvPolynomial.aeval
        (Sum.elim (fun k : Fin n => lam (k.1 + 1) x) (fun k : Fin n => lam (k.1 + 1) y)) P
  lam_comp : ∀ (m n : ℕ) (Q : MvPolynomial (Fin (m * n)) ℤ), IsUniversalCompPoly m n Q →
    ∀ x : carrier,
      lam m (lam n x) = MvPolynomial.aeval (fun k : Fin (m * n) => lam (k.1 + 1) x) Q

instance lambdaRingCommRing (R : LambdaRing) : CommRing R.carrier := R.commRing

/-- A morphism of `λ`-rings. -/
structure LambdaRingHom (R S : LambdaRing) where
  toRingHom : R.carrier →+* S.carrier
  map_lam : ∀ (n : ℕ) (x : R.carrier), toRingHom (R.lam n x) = S.lam n (toRingHom x)

instance lambdaRingCategory : Category.{0} LambdaRing where
  Hom := LambdaRingHom
  id R := { toRingHom := RingHom.id R.carrier, map_lam := fun _ _ => rfl }
  comp f g :=
    { toRingHom := g.toRingHom.comp f.toRingHom
      map_lam := fun n x =>
        (congrArg g.toRingHom (f.map_lam n x)).trans (g.map_lam n (f.toRingHom x)) }
  id_comp f :=
    ((fun {a b : LambdaRingHom _ _} (e : a.toRingHom = b.toRingHom) =>
      match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl) (RingHom.comp_id f.toRingHom))
  comp_id f :=
    ((fun {a b : LambdaRingHom _ _} (e : a.toRingHom = b.toRingHom) =>
      match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl) (RingHom.id_comp f.toRingHom))
  assoc _ _ _ := rfl

/-- Forgetful functor from `λ`-rings to commutative rings. -/
def lambdaRingForget : LambdaRing ⥤ CommRingCat.{0} where
  obj R := CommRingCat.of R.carrier
  map f := CommRingCat.ofHom (LambdaRingHom.toRingHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### 5. Realization as (commutative) monoids in an additive monoidal category over `Ab` -/

/-- Identification of a monoid `M` in `(ModuleCat ℤ, ⊗_ℤ, ℤ)` with a ring `R`: an additive group
isomorphism `M.X ≃+ R` matching `MonObj.one 1` with `1` and `MonObj.mul (x ⊗ₜ y)` with `x * y`. -/
structure MonIntRingIso (M : Mon (ModuleCat.{0} ℤ)) (R : Type 0) [Ring R] where
  toAddEquiv : M.X ≃+ R
  map_one : toAddEquiv (ConcreteCategory.hom (MonObj.one (X := M.X)) (1 : ℤ)) = 1
  map_mul : ∀ x y : M.X,
    toAddEquiv (ConcreteCategory.hom (MonObj.mul (X := M.X)) (x ⊗ₜ[ℤ] y)) =
      toAddEquiv x * toAddEquiv y

/-- Compatibility witness that an equivalence `E : Mon C ≌ D` intertwines `U.mapMon` with a
forgetful functor `F : D ⥤ RingCat`. -/
structure MonRealizationIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (U : C ⥤ ModuleCat.{0} ℤ) [U.Monoidal]
    {D : Type 1} [Category.{0} D] (E : Mon C ≌ D) (F : D ⥤ RingCat.{0}) where
  iso : ∀ M : Mon C, MonIntRingIso (U.mapMon.obj M) (F.obj (E.functor.obj M))
  naturality : ∀ {M N : Mon C} (f : M ⟶ N) (x : U.obj M.X),
    (iso N).toAddEquiv (ConcreteCategory.hom (U.map f.hom) x) =
      ConcreteCategory.hom (F.map (E.functor.map f)) ((iso M).toAddEquiv x)

/-- Compatibility witness that an equivalence `E : CommMon C ≌ D` intertwines `U.mapCommMon` with a
forgetful functor `F : D ⥤ CommRingCat`. -/
structure CommMonRealizationIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (U : C ⥤ ModuleCat.{0} ℤ) [U.Braided]
    {D : Type 1} [Category.{0} D] (E : CommMon C ≌ D) (F : D ⥤ CommRingCat.{0}) where
  iso : ∀ M : CommMon C,
    MonIntRingIso ((CommMon.forget₂Mon (ModuleCat.{0} ℤ)).obj (U.mapCommMon.obj M))
      (F.obj (E.functor.obj M))
  naturality : ∀ {M N : CommMon C} (f : M ⟶ N) (x : U.obj M.X),
    (iso N).toAddEquiv (ConcreteCategory.hom (U.map f.hom.hom) x) =
      ConcreteCategory.hom (F.map (E.functor.map f)) ((iso M).toAddEquiv x)

/-- `D` (over `RingCat`) is realized as monoids in an additive monoidal category over
`(ModuleCat ℤ, ⊗_ℤ, ℤ)`. -/
def RealizableAsMonOverAb (D : Type 1) [Category.{0} D] (F : D ⥤ RingCat.{0}) : Prop :=
  ∃ (C : Type u) (_ : Category.{v} C) (_ : Preadditive C) (_ : HasFiniteBiproducts C)
    (_ : MonoidalCategory C) (_ : MonoidalPreadditive C)
    (U : C ⥤ ModuleCat.{0} ℤ) (_ : U.Additive) (_ : U.Monoidal)
    (E : Mon C ≌ D), Nonempty (MonRealizationIso U E F)

/-- `D` (over `CommRingCat`) is realized as commutative monoids in an additive symmetric monoidal
category over `(ModuleCat ℤ, ⊗_ℤ, ℤ)`. -/
def RealizableAsCommMonOverAb (D : Type 1) [Category.{0} D] (F : D ⥤ CommRingCat.{0}) : Prop :=
  ∃ (C : Type u) (_ : Category.{v} C) (_ : Preadditive C) (_ : HasFiniteBiproducts C)
    (_ : MonoidalCategory C) (_ : SymmetricCategory C) (_ : MonoidalPreadditive C)
    (U : C ⥤ ModuleCat.{0} ℤ) (_ : U.Additive) (_ : U.Braided)
    (E : CommMon C ≌ D), Nonempty (CommMonRealizationIso U E F)

theorem main :
    -- (1) ψ-rings ARE (commutative) monoids in an additive symmetric monoidal category over Ab:
    (RealizableAsCommMonOverAb.{1, 0} PsiRing psiRingForget ∧
      RealizableAsMonOverAb.{1, 0} AssocPsiRing assocPsiRingForget) ∧
    -- (2) δ-rings are NOT (for any prime p, neither CommMon nor Mon):
    (∀ (p : ℕ), p.Prime →
      ¬ RealizableAsCommMonOverAb.{u, v} (DeltaRing p) (deltaRingForget p) ∧
      ¬ RealizableAsMonOverAb.{u, v} (DeltaRing p)
          (deltaRingForget p ⋙ forget₂ CommRingCat.{0} RingCat.{0})) ∧
    -- (3) λ-rings are NOT (neither CommMon nor Mon):
    (¬ RealizableAsCommMonOverAb.{u, v} LambdaRing lambdaRingForget ∧
      ¬ RealizableAsMonOverAb.{u, v} LambdaRing
          (lambdaRingForget ⋙ forget₂ CommRingCat.{0} RingCat.{0})) ∧
    -- (4) PD-rings are NOT (neither CommMon nor Mon):
    (¬ RealizableAsCommMonOverAb.{u, v} PDRing pdRingForget ∧
      ¬ RealizableAsMonOverAb.{u, v} PDRing
          (pdRingForget ⋙ forget₂ CommRingCat.{0} RingCat.{0})) ∧
    -- (5) Essentiality of additivity (cocartesian collapse): dropping additivity, every category
    --     with initial object and binary coproducts has a symmetric monoidal structure `(D, ⨿, ⊥)`
    --     for which `Mon D ≃ D` and `CommMon D ≃ D`:
    (∀ (D : Type u) [Category.{v} D] [HasInitial D] [HasBinaryCoproducts D],
      ∃ (m : MonoidalCategory D) (_ : @SymmetricCategory D _ m),
        (@MonoidalCategoryStruct.tensorUnit D _ m.toMonoidalCategoryStruct = ⊥_ D) ∧
        (∀ X Y : D,
          @MonoidalCategoryStruct.tensorObj D _ m.toMonoidalCategoryStruct X Y = (X ⨿ Y)) ∧
        (@Mon.forget D _ m).IsEquivalence ∧
        (@CommMon.forget₂Mon D _ m _ ⋙ @Mon.forget D _ m).IsEquivalence) := by
  sorry

end OMA.S_mo_402815
