import OMAStatements.S_mo_455320

open OMA.S_mo_455320

def WZ (X : Type) : Type := X × ZMod 2

instance : Monad WZ where
  pure x := (x, 0)
  bind p f := ((f p.1).1, p.2 + (f p.1).2)

instance : LawfulMonad WZ :=
  LawfulMonad.mk' WZ
    (id_map := fun x => by
      show (x.1, x.2 + 0) = x
      rw [add_zero]
      rfl)
    (pure_bind := fun x f => by
      show ((f x).1, 0 + (f x).2) = f x
      rw [zero_add]
      rfl)
    (bind_assoc := fun x f g => by
      show ((g (f x.1).1).1, x.2 + (f x.1).2 + (g (f x.1).1).2) =
        ((g (f x.1).1).1, x.2 + ((f x.1).2 + (g (f x.1).1).2))
      rw [add_assoc])

theorem OMA.solution : type_of% @OMA.S_mo_455320.main := by
  refine ⟨WZ, inferInstance, inferInstance, Unit, Unit, fun _ => ((), 1), ?_, ?_⟩
  · intro C S T h
    funext b
    have h1 := congrFun h ()
    have h2 : (S b).1 = (T b).1 ∧ 1 + (S b).2 = 1 + (T b).2 := by
      cases b
      exact Prod.mk.inj h1
    exact Prod.ext h2.1 (add_left_cancel h2.2)
  · intro h
    obtain ⟨a, ha⟩ := h ()
    have h3 : (1 : ZMod 2) = 0 := congrArg Prod.snd ha
    exact absurd h3 (by decide)
