import OMAStatements.S_mo_106442

open OMA.S_mo_106442
open scoped BigOperators

open CategoryTheory MonoidalCategory

def transpositionBraid : (Fin 3 ⊗ Fin 3) ⟶ (Fin 3 ⊗ Fin 3) :=
  TypeCat.ofHom (fun p : Fin 3 × Fin 3 => (Equiv.swap 0 1 p.2, p.1))

lemma transpositionBraid_relation : BraidRelation transpositionBraid := by
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106442.main) := by
  intro h
  have htransport := h (Type) (Fin 3) transpositionBraid transpositionBraid_relation (Fin 3)
    (Iso.refl _) (Equiv.toIso (Equiv.swap 1 2 : Fin 3 ≃ Fin 3))
  have hp := congrArg (fun f : (Fin 3 ⊗ Fin 3) ⟶ (Fin 3 ⊗ Fin 3) =>
    (f (0, 0)).1) htransport
  change (1 : Fin 3) = 2 at hp
  exact (by decide : (1 : Fin 3) ≠ 2) hp
