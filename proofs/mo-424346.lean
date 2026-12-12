import OMAStatements.S_mo_424346

open OMA.S_mo_424346

namespace OMA.P_mo_424346

theorem le_iff {C : Obj} (P Q : Pred C) :
    P ≤ Q ↔ (∀ c, P.a c → Q.a c) ∧ (∀ c, P.b c → Q.b c) := Iff.rfl

theorem pred_ext {C : Obj} {P Q : Pred C} (ha : P.a = Q.a) (hb : P.b = Q.b) : P = Q := by
  cases P
  cases Q
  cases ha
  cases hb
  rfl

theorem hom_ext {X Y : Obj} {f g : Hom X Y} (ha : f.a = g.a) (hb : f.b = g.b) : f = g := by
  cases f
  cases g
  cases ha
  cases hb
  rfl

end OMA.P_mo_424346

open OMA.P_mo_424346 in
theorem OMA.solution : type_of% @OMA.S_mo_424346.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C P Q R
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [le_iff]
      exact ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
    · rw [le_iff]
      exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
    · rw [le_iff, le_iff, le_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun c h => (h1 c h).1, fun c h => (h2 c h).1⟩,
          ⟨fun c h => (h1 c h).2, fun c h => (h2 c h).2⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨fun c h => ⟨h1 c h, h3 c h⟩, fun c h => ⟨h2 c h, h4 c h⟩⟩
    · rw [le_iff, le_iff, le_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun c h => h1 c (Or.inl h), fun c h => h2 c (Or.inl h)⟩,
          ⟨fun c h => h1 c (Or.inr h), fun c h => h2 c (Or.inr h)⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨fun c h => Or.elim h (h1 c) (h3 c), fun c h => Or.elim h (h2 c) (h4 c)⟩
    · rw [le_iff, le_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun c hr => ⟨fun hp => h1 c ⟨hr, hp⟩, fun hp => h2 _ ⟨R.closed c hr, hp⟩⟩,
          fun c hr hp => h2 c ⟨hr, hp⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun c h => (h1 c h.1).1 h.2, fun c h => h2 c h.1 h.2⟩
  · intro C X P Q
    constructor
    · rw [le_iff, le_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun z h => h1 z.1 ⟨z.2, h⟩, fun z h => h2 z.1 ⟨z.2, h⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun c ⟨x, h⟩ => h1 (c, x) h, fun c ⟨x, h⟩ => h2 (c, x) h⟩
    · rw [le_iff, le_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun c hq => ⟨fun x => h1 (c, x) hq, fun y => h2 (C.r c, y) (Q.closed c hq)⟩,
          fun c hq y => h2 (c, y) hq⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun z hq => (h1 z.1 hq).1 z.2, fun z hq => h2 z.1 hq z.2⟩
  · intro C D X g P
    constructor
    · rfl
    · refine pred_ext ?_ rfl
      funext c
      simp only [pull, univ, times, g.comm]
  · intro X P
    rw [le_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun x => h1 (x, x) rfl, fun x => h2 (x, x) rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · intro z hz
        obtain ⟨z1, z2⟩ := z
        dsimp only [diagonal] at hz
        subst hz
        exact h1 z1
      · intro z hz
        obtain ⟨z1, z2⟩ := z
        dsimp only [diagonal] at hz
        subst hz
        exact h2 z1
  · intro C X P
    refine ⟨⟨fun c => ⟨fun x => P.a (c, x), fun y => P.b (C.r c, y), fun x h => P.closed (c, x) h⟩,
      fun c y => P.b (c, y), fun c => rfl⟩, ?_, ?_⟩
    · exact pred_ext rfl rfl
    · intro g' hg'
      have ha := congrArg Pred.a hg'
      have hb := congrArg Pred.b hg'
      refine hom_ext ?_ ?_
      · funext c
        refine pred_ext ?_ ?_
        · funext x
          exact congrFun ha (c, x)
        · funext y
          rw [show (g'.a c).b = g'.b (C.r c) from g'.comm c]
          exact congrFun hb (C.r c, y)
      · funext c y
        exact congrFun hb (c, y)
  · intro X T
    constructor
    · refine ⟨Equiv.mk (fun g => g.b) (fun f => ⟨fun x => f (X.r x), f, fun _ => rfl⟩)
        ?_ (fun f => rfl), fun g => rfl⟩
      intro g
      refine hom_ext ?_ rfl
      funext x
      exact (g.comm x).symm
    · refine ⟨Equiv.mk (fun g => g.a) (fun f => ⟨f, fun t => X.r (f t), fun _ => rfl⟩)
        ?_ (fun f => rfl), fun g => rfl⟩
      intro g
      refine hom_ext rfl ?_
      funext t
      exact g.comm t
