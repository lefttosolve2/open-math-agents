import Mathlib

/-!
# Matrix stabilization of complex Banach algebras

Source: https://mathoverflow.net/questions/118931
Credit: @treybeathard-jpg

The source asks for a counterpart to stabilization by compact operators for
Banach algebras. The construction here uses absolutely summable countable
matrices with the matrix product. Its scalar matrix algebra plays the role of
the compact operators, and it acts on all complex Banach algebras, including
non-unital ones. We state the functor laws, the natural first-entry corner, and
the natural isometric multiplicative equivalence for repeated stabilization.
-/

namespace OMA.S_mo_118931

open scoped BigOperators ENNReal

/-- An object of the category of complex Banach algebras. -/
structure BanachAlgebra where
  Carrier : Type
  [ring : NonUnitalNormedRing Carrier]
  [space : NormedSpace ℂ Carrier]
  [complete : CompleteSpace Carrier]
  [tower : IsScalarTower ℂ Carrier Carrier]
  [comm : SMulCommClass ℂ Carrier Carrier]

instance (A : BanachAlgebra) : NonUnitalNormedRing A.Carrier := A.ring
instance (A : BanachAlgebra) : NormedSpace ℂ A.Carrier := A.space
instance (A : BanachAlgebra) : CompleteSpace A.Carrier := A.complete
instance (A : BanachAlgebra) : IsScalarTower ℂ A.Carrier A.Carrier := A.tower
instance (A : BanachAlgebra) : SMulCommClass ℂ A.Carrier A.Carrier := A.comm

/-- Bounded complex-linear multiplicative maps. -/
structure Hom (A B : BanachAlgebra) where
  linear : A.Carrier →L[ℂ] B.Carrier
  multiplicative : ∀ a b, linear (a * b) = linear a * linear b

def Hom.id (A : BanachAlgebra) : Hom A A :=
  ⟨ContinuousLinearMap.id ℂ A.Carrier, fun _ _ => rfl⟩

def Hom.comp {A B C : BanachAlgebra} (g : Hom B C) (f : Hom A B) : Hom A C where
  linear := g.linear.comp f.linear
  multiplicative a b := by
    change g.linear (f.linear (a * b)) = _
    rw [f.multiplicative, g.multiplicative]
    rfl

/-- The Banach space of absolutely summable entries on a countable matrix. -/
abbrev Matrix1 (A : BanachAlgebra) := lp (fun _ : ℕ × ℕ => A.Carrier) 1

/-- The matrix stabilization construction and its compatibility properties. -/
structure Stabilization where
  obj : BanachAlgebra → BanachAlgebra
  entries : ∀ A : BanachAlgebra, (obj A).Carrier ≃ₗᵢ[ℂ] Matrix1 A
  entry_product : ∀ (A : BanachAlgebra) (x y : (obj A).Carrier) (i j : ℕ),
    entries A (x * y) (i, j) = ∑' k, entries A x (i, k) * entries A y (k, j)
  finite_dense : ∀ A, Dense {x : (obj A).Carrier | (Function.support (entries A x)).Finite}
  map : ∀ {A B : BanachAlgebra}, Hom A B → Hom (obj A) (obj B)
  map_entry : ∀ {A B : BanachAlgebra} (f : Hom A B) (x : (obj A).Carrier) (p : ℕ × ℕ),
    entries B ((map f).linear x) p = f.linear (entries A x p)
  map_id : ∀ (A : BanachAlgebra) (x : (obj A).Carrier), (map (Hom.id A)).linear x = x
  map_comp : ∀ {A B C : BanachAlgebra} (g : Hom B C) (f : Hom A B) (x : (obj A).Carrier),
    (map (g.comp f)).linear x = (map g).linear ((map f).linear x)
  corner : ∀ A : BanachAlgebra, Hom A (obj A)
  corner_entry : ∀ (A : BanachAlgebra) (a : A.Carrier) (p : ℕ × ℕ),
    entries A ((corner A).linear a) p = if p = (0, 0) then a else 0
  corner_isometry : ∀ A, Isometry (corner A).linear
  corner_natural : ∀ {A B : BanachAlgebra} (f : Hom A B) (a : A.Carrier),
    (map f).linear ((corner A).linear a) = (corner B).linear (f.linear a)
  flatten : ∀ A : BanachAlgebra, (obj (obj A)).Carrier ≃ₗᵢ[ℂ] (obj A).Carrier
  flatten_entry : ∀ (A : BanachAlgebra) (x : (obj (obj A)).Carrier) (i j k l : ℕ),
    entries A (flatten A x) (Nat.pair i k, Nat.pair j l) =
      entries A (entries (obj A) x (i, j)) (k, l)
  flatten_mul : ∀ (A : BanachAlgebra) (x y : (obj (obj A)).Carrier),
    flatten A (x * y) = flatten A x * flatten A y
  flatten_natural : ∀ {A B : BanachAlgebra} (f : Hom A B) (x : (obj (obj A)).Carrier),
    (map f).linear (flatten A x) = flatten B ((map (map f)).linear x)

theorem main : Nonempty Stabilization := by
  sorry

end OMA.S_mo_118931

