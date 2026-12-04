import OMAStatements.S_mo_25588
import Mathlib

namespace OMA.P_mo_25588

open CategoryTheory

/-- The empty category, as an object of `Cat`. -/
abbrev E : Cat.{0,0} := Cat.of (Discrete PEmpty.{1})

/-- No object of the empty category exists. -/
def elimE {α : Sort*} (X : Discrete PEmpty.{1}) : α := PEmpty.elim X.as

/-- Any two natural transformations between functors out of the empty category agree. -/
theorem natTrans_eq {D : Type*} [Category D] {F G : Discrete PEmpty.{1} ⥤ D}
    (a b : F ⟶ G) : a = b :=
  NatTrans.ext (funext fun X => elimE X)

/-- The natural transformation out of the empty category. -/
def emptyTrans {D : Type*} [Category D] (F G : Discrete PEmpty.{1} ⥤ D) : F ⟶ G where
  app X := elimE X
  naturality X := elimE X

/-- The monad morphism between monads on the empty category. -/
def emptyHom (T T' : Monad (Discrete PEmpty.{1})) : MonadHom T T' where
  toNatTrans := emptyTrans _ _
  app_η X := elimE X
  app_μ X := elimE X

theorem monadHom_eq {T T' : Monad (Discrete PEmpty.{1})} (a b : MonadHom T T') : a = b :=
  MonadHom.ext (funext fun X => elimE X)

end OMA.P_mo_25588

open CategoryTheory OMA.P_mo_25588 in
theorem OMA.solution : type_of% @OMA.S_mo_25588.main := by
  refine ⟨E, E, 𝟭 _, 𝟭 _, ⟨Adjunction.id⟩, Monad.id (Discrete PEmpty.{1}),
    emptyTrans _ _, fun T' q => ⟨emptyHom _ T', natTrans_eq _ _, fun t _ => monadHom_eq _ _⟩⟩
