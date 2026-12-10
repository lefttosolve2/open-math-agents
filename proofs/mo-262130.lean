import OMAStatements.S_mo_262130

open OMA.S_mo_262130

namespace OMA.P_mo_262130

theorem isoExt {E : CCC} {a b : E.Obj} (p q : Iso E a b)
    (hh : p.hom = q.hom) (hi : p.inv = q.inv) : p = q := by
  cases p
  cases q
  cases hh
  cases hi
  rfl

theorem liftId (E : CCC) (X : Type) (f : X → E.Obj) (t : CCCType X) :
    liftIso E (fun x => Iso.id E (f x)) t = Iso.id E (evalCCC E f t) := by
  induction t with
  | var x => rfl
  | one => rfl
  | prod s t hs ht =>
    apply isoExt
    · simp only [liftIso, hs, ht]
      simp only [Iso.id, evalCCC, E.prodMap_id] <;> rfl
    · simp only [liftIso, hs, ht]
      simp only [Iso.id, evalCCC, E.prodMap_id] <;> rfl
  | exp s t hs ht =>
    apply isoExt
    · simp only [liftIso, hs, ht]
      simp only [Iso.id, evalCCC, E.expMap_id] <;> rfl
    · simp only [liftIso, hs, ht]
      simp only [Iso.id, evalCCC, E.expMap_id] <;> rfl

theorem liftComp (E : CCC) (X : Type) (f g h : X → E.Obj)
    (α : ∀ x, Iso E (f x) (g x)) (β : ∀ x, Iso E (g x) (h x)) (t : CCCType X) :
    liftIso E (fun x => Iso.comp (α x) (β x)) t =
      Iso.comp (liftIso E α t) (liftIso E β t) := by
  induction t with
  | var x => rfl
  | one =>
    apply isoExt <;> change E.id E.one = E.comp (E.id E.one) (E.id E.one) <;> rw [E.id_comp]
  | prod s t hs ht =>
    apply isoExt
    · simp only [liftIso, hs, ht]
      simp only [Iso.comp, E.prodMap_comp] <;> rfl
    · simp only [liftIso, hs, ht]
      simp only [Iso.comp, E.prodMap_comp] <;> rfl
  | exp s t hs ht =>
    apply isoExt
    · simp only [liftIso, hs, ht]
      simp only [Iso.comp, E.expMap_comp] <;> rfl
    · simp only [liftIso, hs, ht]
      simp only [Iso.comp, E.expMap_comp] <;> rfl

theorem liftSymm (E : CCC) (X : Type) (f g : X → E.Obj)
    (α : ∀ x, Iso E (f x) (g x)) (t : CCCType X) :
    liftIso E (fun x => Iso.symm (α x)) t = Iso.symm (liftIso E α t) := by
  induction t with
  | var x => rfl
  | one => rfl
  | prod s t hs ht =>
    apply isoExt <;> simp only [liftIso, hs, ht] <;> rfl
  | exp s t hs ht =>
    apply isoExt <;> simp only [liftIso, hs, ht] <;> rfl

theorem posId (E : CCC) (X : Type) (f : X → E.Obj) (t : PosCCCType X) :
    liftPosHom E (fun x => E.id (f x)) t = E.id (evalPos E f t) := by
  induction t with
  | var x => rfl
  | one => rfl
  | prod s t hs ht => simp [liftPosHom, hs, ht, evalPos, E.prodMap_id]

theorem posComp (E : CCC) (X : Type) (f g h : X → E.Obj)
    (α : ∀ x, E.Hom (f x) (g x)) (β : ∀ x, E.Hom (g x) (h x)) (t : PosCCCType X) :
    liftPosHom E (fun x => E.comp (α x) (β x)) t =
      E.comp (liftPosHom E α t) (liftPosHom E β t) := by
  induction t with
  | var x => rfl
  | one =>
    change E.id E.one = E.comp (E.id E.one) (E.id E.one)
    rw [E.id_comp]
  | prod s t hs ht => simp [liftPosHom, hs, ht, E.prodMap_comp] <;> rfl

theorem obstruct (E : CCC) (a b c : E.Obj) (u : E.Hom a b)
    (hn : E.Hom (E.exp a c) (E.exp b c) → False) : ¬ HasFull2Lift E := by
  intro H
  let f : Bool → E.Obj := fun x => if x then a else c
  let g : Bool → E.Obj := fun x => if x then b else c
  have v : ∀ x, E.Hom (f x) (g x) := by
    intro x
    cases x
    · exact E.id c
    · exact u
  obtain ⟨L, _⟩ := H Bool f g v
  exact hn (L (CCCType.exp (CCCType.var true) (CCCType.var false)))

theorem boolNo : BoolCCC.Hom true false → False := by
  intro h
  rcases h.down with h | h <;> cases h

end OMA.P_mo_262130

open OMA.P_mo_262130

theorem OMA.solution : type_of% @OMA.S_mo_262130.main := by
  refine ⟨liftId, liftComp, liftSymm, posId, posComp, obstruct, ⟨boolNo, ?_⟩, ⟨boolNo, ?_⟩⟩
  · intro t
    exact ⟨liftPosHom BoolCCC (fun _ : Unit => boolArrow) t⟩
  · exact obstruct BoolCCC false true false boolArrow boolNo
