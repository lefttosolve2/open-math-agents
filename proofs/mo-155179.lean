import OMAStatements.S_mo_155179

open OMA.S_mo_155179

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := by
  intro A _ _ e
  constructor
  · rintro ⟨m, assoc, add_right, add_left, left_id, right_id⟩
    let L (a : A) : A →+ A := AddMonoidHom.mk' (m a) (add_left a)
    let R (b : A) : A →+ A :=
      AddMonoidHom.mk' (fun a => m a b) (fun a c => add_right a c b)
    refine ⟨Set.range L, fun a => ⟨L a, ⟨a, rfl⟩, right_id a⟩, ?_⟩
    intro b
    refine ⟨R b, left_id b, ?_⟩
    rintro _ ⟨a, rfl⟩ x
    exact (assoc a x b).symm
  · rintro ⟨S, hL, hR⟩
    choose L memL atL using hL
    choose R atR commute using hR
    have swap (a b : A) : L a b = R b a := by
      simpa only [atL, atR] using (commute b (L a) (memL a) e)
    refine ⟨fun a b => L a b, ?_, ?_, fun a b c => (L a).map_add b c, ?_, atL⟩
    · intro a b c
      calc
        L (L a b) c = R c (L a b) := swap _ _
        _ = L a (R c b) := (commute c (L a) (memL a) b).symm
        _ = L a (L b c) := congrArg (L a) (swap b c).symm
    · intro a b c
      change L (a + b) c = L a c + L b c
      rw [swap (a+b) c, (R c).map_add, swap a c, swap b c]
    · intro a
      exact (swap e a).trans (atR a)
