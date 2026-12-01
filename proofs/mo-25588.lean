import OMAStatements.S_mo_25588

/-!
Take for `X = Y` the category with one object and one morphism, `F = G` the identity functor
(adjoint to itself) and `T` the identity monad. In this category any two parallel morphisms are
equal, hence any two natural transformations between endofunctors are equal. For a monad `T'`
its unit `η : 𝟭 ⟶ T'` is a morphism of monads from the identity monad (the two compatibility
equations hold because they are equalities of parallel morphisms), it satisfies `p ≫ η = q`, and
it is the only one.
-/

namespace MO25588

open CategoryTheory

/-- The category with one object and one morphism. -/
abbrev C : Cat.{0, 0} := Cat.of (Discrete PUnit.{1})

theorem hom_subsingleton (a b : C) : Subsingleton (a ⟶ b) :=
  Discrete.instSubsingletonDiscreteHom (α := PUnit.{1}) a b

end MO25588

open CategoryTheory MO25588 in
theorem OMA.solution : type_of% @OMA.S_mo_25588.main := by
  refine ⟨C, C, 𝟭 C, 𝟭 C, ⟨Adjunction.id⟩, Monad.id C, (Functor.leftUnitor (𝟭 C)).hom, ?_⟩
  intro T' q
  refine ⟨{ toNatTrans := T'.η
            app_η := fun X => (hom_subsingleton _ _).elim _ _
            app_μ := fun X => (hom_subsingleton _ _).elim _ _ }, ?_, ?_⟩
  · ext X
    exact (hom_subsingleton _ _).elim _ _
  · intro t _
    ext X
    exact (hom_subsingleton _ _).elim _ _
