import OMAStatements.S_mo_132793

open OMA.S_mo_132793

private theorem contextual {α : Type*} {G : Grammar α} {x y : List α}
    (h : Relation.ReflTransGen (rewrite G) x y) (p q : List α) :
    Relation.ReflTransGen (rewrite G) (p ++ x ++ q) (p ++ y ++ q) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
      obtain ⟨l, r, p', q', hr, rfl, rfl⟩ := hs
      exact ih.tail ⟨l, r, p ++ p', q' ++ q, hr, by simp [List.append_assoc],
        by simp [List.append_assoc]⟩

theorem OMA.solution : type_of% @OMA.S_mo_132793.main := by
  intro α
  let generate (G : Grammar α) : ClosedLanguage α :=
    ⟨{xy | Relation.ReflTransGen (rewrite G) xy.1 xy.2},
      fun _ => .refl, fun _ _ _ h₁ h₂ => h₁.trans h₂, fun _ _ h => contextual h⟩
  refine ⟨generate, fun _ _ _ => Iff.rfl, ?_, ?_⟩
  · intro G L
    constructor
    · intro h xy hxy
      apply h
      exact Relation.ReflTransGen.single
        ⟨xy.1, xy.2, [], [], hxy, by simp, by simp⟩
    · rintro h ⟨x, y⟩ hxy
      change Relation.ReflTransGen (rewrite G) x y at hxy
      induction hxy with
      | refl => exact L.property.1 _
      | tail _ hstep ih =>
          obtain ⟨l, r, p, q, hr, rfl, rfl⟩ := hstep
          exact L.property.2.1 _ _ _ ih (L.property.2.2 l r (h hr) p q)
  · intro G S
    constructor
    · intro h rule hr L hL
      exact h hL rule hr
    · intro h L hL rule hr
      exact h hr L hL
