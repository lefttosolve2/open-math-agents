import OMAStatements.S_mo_348763

open CategoryTheory Opposite

namespace OMA.Proof

abbrev objFun : (Bool × Bool)ᵒᵖ → Type
  | op (true, true) => Bool
  | _ => Unit

private def mapFun {x y : (Bool × Bool)ᵒᵖ} (_ : x ⟶ y) : objFun x → objFun y :=
  match x, y with
  | op (true, true), op (true, true) => id
  | op (true, true), op (false, true) => fun _ => ()
  | op (true, true), op (false, false) => fun _ => ()
  | op (true, true), op (true, false) => fun _ => ()
  | op (_, _), op (true, true) => fun _ => false
  | op (_, _), op (false, true) => fun _ => ()
  | op (_, _), op (false, false) => fun _ => ()
  | op (_, _), op (true, false) => fun _ => ()

def counterexampleZ : (Bool × Bool)ᵒᵖ ⥤ Type where
  obj := objFun
  map f := TypeCat.ofHom (mapFun f)
  map_id x := by
    rcases x with ⟨⟨a, b⟩⟩
    cases a <;> cases b <;> (ext u; try rfl)
  map_comp {x y z} f g := by
    rcases x with ⟨⟨ax, bx⟩⟩
    rcases y with ⟨⟨ay, by_⟩⟩
    rcases z with ⟨⟨az, bz⟩⟩
    have hf1 : ay ≤ ax := leOfHom f.unop.1
    have hf2 : by_ ≤ bx := leOfHom f.unop.2
    have hg1 : az ≤ ay := leOfHom g.unop.1
    have hg2 : bz ≤ by_ := leOfHom g.unop.2
    ext u
    cases az <;> cases bz
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · cases ay <;> cases by_ <;> cases ax <;> cases bx
      all_goals first | rfl | contradiction

end OMA.Proof

theorem OMA.solution : type_of% @OMA.S_mo_348763.main := by
  refine ⟨Bool, Bool, inferInstance, inferInstance, OMA.Proof.counterexampleZ, ?_⟩
  intro X Y ⟨e, hinj, hnat⟩
  have f01 : (false : Bool) ⟶ true := homOfLE (by decide)
  have h1 := hnat f01 (𝟙 true) (show OMA.Proof.counterexampleZ.obj (op (true, true)) from true)
  have h2 := hnat f01 (𝟙 true) (show OMA.Proof.counterexampleZ.obj (op (true, true)) from false)
  have h12 :
      (X.map f01.op (e true true true).1, Y.map (𝟙 true).op (e true true true).2) =
      (X.map f01.op (e true true false).1, Y.map (𝟙 true).op (e true true false).2) := by
    rw [← h1, ← h2]
    rfl
  have hy : (e true true true).2 = (e true true false).2 := by
    have := congrArg Prod.snd h12
    simp at this
    exact this
  have h3 := hnat (𝟙 true) f01 (show OMA.Proof.counterexampleZ.obj (op (true, true)) from true)
  have h4 := hnat (𝟙 true) f01 (show OMA.Proof.counterexampleZ.obj (op (true, true)) from false)
  have h34 :
      (X.map (𝟙 true).op (e true true true).1, Y.map f01.op (e true true true).2) =
      (X.map (𝟙 true).op (e true true false).1, Y.map f01.op (e true true false).2) := by
    rw [← h3, ← h4]
    rfl
  have hx : (e true true true).1 = (e true true false).1 := by
    have := congrArg Prod.fst h34
    simp at this
    exact this
  have heq : e true true true = e true true false := Prod.ext hx hy
  have htf : (true : Bool) = false := hinj true true heq
  cases htf
