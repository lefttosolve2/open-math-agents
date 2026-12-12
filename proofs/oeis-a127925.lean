import OMAStatements.S_oeis_a127925

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a127925.main) := fun h =>
  (h 2 (by decide)).1 ⟨Nat.prime_two,fun i hi e => by change i<1 at e; omega⟩
    ⟨1,by decide,by decide,by decide⟩
