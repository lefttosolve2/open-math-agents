import OMAStatements.S_mo_424346
import Mathlib

/-!
Every clause is an unfolding of the definitions. The order is pointwise implication on both
stages, so the propositional and quantifier adjunctions are checked componentwise. Substitution
for the universal quantifier uses the commuting square of the map. The power object classifies
a predicate by its fibres, and uniqueness follows from extensionality of predicates and maps.
The constant-arrow adjunctions are the obvious bijections, inverse by the commuting squares.
-/

open OMA.S_mo_424346 in
theorem OMA.solution : type_of% @OMA.S_mo_424346.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C P Q R
    refine ⟨And.intro (fun _ h => False.elim h) (fun _ h => False.elim h),
      And.intro (fun _ _ => trivial) (fun _ _ => trivial), ?_, ?_, ?_⟩
    · exact Iff.intro
        (fun h => And.intro
          (And.intro (fun c hc => And.left (And.left h c hc))
            (fun c hc => And.left (And.right h c hc)))
          (And.intro (fun c hc => And.right (And.left h c hc))
            (fun c hc => And.right (And.right h c hc))))
        (fun h => And.intro
          (fun c hc => And.intro (And.left (And.left h) c hc) (And.left (And.right h) c hc))
          (fun c hc => And.intro (And.right (And.left h) c hc) (And.right (And.right h) c hc)))
    · exact Iff.intro
        (fun h => And.intro
          (And.intro (fun c hc => And.left h c (Or.inl hc)) (fun c hc => And.right h c (Or.inl hc)))
          (And.intro (fun c hc => And.left h c (Or.inr hc)) (fun c hc => And.right h c (Or.inr hc))))
        (fun h => And.intro
          (fun c hc => Or.elim hc (And.left (And.left h) c) (And.left (And.right h) c))
          (fun c hc => Or.elim hc (And.right (And.left h) c) (And.right (And.right h) c)))
    · exact Iff.intro
        (fun h => And.intro
          (fun c hr => And.intro (fun hp => And.left h c (And.intro hr hp))
            (fun hp => And.right h (C.r c) (And.intro (R.closed c hr) hp)))
          (fun c hr hp => And.right h c (And.intro hr hp)))
        (fun h => And.intro
          (fun c hc => And.left (And.left h c (And.left hc)) (And.right hc))
          (fun c hc => And.right h c (And.left hc) (And.right hc)))
  · intro C X P Q
    exact ⟨Iff.intro
        (fun h => And.intro (fun z hz => And.left h z.1 (Exists.intro z.2 hz))
          (fun z hz => And.right h z.1 (Exists.intro z.2 hz)))
        (fun h => And.intro (fun c hc => Exists.elim hc (fun x hx => And.left h (c, x) hx))
          (fun c hc => Exists.elim hc (fun x hx => And.right h (c, x) hx))),
      Iff.intro
        (fun h => And.intro
          (fun c hq => And.intro (fun x => And.left h (c, x) hq)
            (fun y => And.right h (C.r c, y) (Q.closed c hq)))
          (fun c hq y => And.right h (c, y) hq))
        (fun h => And.intro (fun z hq => And.left (And.left h z.1 hq) z.2)
          (fun z hq => And.right h z.1 hq z.2))⟩
  · intro C D X g P
    have extC : ∀ (P₁ P₂ : Pred C), P₁.a = P₂.a → P₁.b = P₂.b → P₁ = P₂ := by
      intro P₁ P₂ h1 h2
      obtain ⟨a1, b1, c1⟩ := P₁
      obtain ⟨a2, b2, c2⟩ := P₂
      dsimp only at h1 h2
      subst h1 h2
      rfl
    refine ⟨rfl, extC _ _ (funext fun c => ?_) rfl⟩
    show ((∀ x, P.a (g.a c, x)) ∧ ∀ y, P.b (D.r (g.a c), y)) =
      ((∀ x, P.a (g.a c, x)) ∧ ∀ y, P.b (g.b (C.r c), y))
    rw [g.comm c]
  · intro X P
    refine Iff.intro (fun h => ⟨fun x => And.left h (x, x) rfl, fun x => And.right h (x, x) rfl⟩)
      (fun h => And.intro (fun z hz => ?_) (fun z hz => ?_))
    · obtain ⟨x, y⟩ := z
      have hz' : x = y := hz
      subst hz'
      exact h.1 x
    · obtain ⟨x, y⟩ := z
      have hz' : x = y := hz
      subst hz'
      exact h.2 x
  · intro C X P
    have extX : ∀ (P₁ P₂ : Pred X), P₁.a = P₂.a → P₁.b = P₂.b → P₁ = P₂ := by
      intro P₁ P₂ h1 h2
      obtain ⟨a1, b1, c1⟩ := P₁
      obtain ⟨a2, b2, c2⟩ := P₂
      dsimp only at h1 h2
      subst h1 h2
      rfl
    refine ExistsUnique.intro (Hom.mk (fun c => Pred.mk (fun x => P.a (c, x))
      (fun y => P.b (C.r c, y)) (fun x h => P.closed (c, x) h)) (fun c' y => P.b (c', y))
      (fun _ => rfl)) rfl ?_
    intro g' (hg' : pull (times g' X) (mem X) = P)
    subst hg'
    obtain ⟨a', b', comm'⟩ := g'
    exact Eq.mpr (Hom.mk.injEq _ _ _ _ _ _) ⟨funext fun c => extX _ _ rfl (comm' c), rfl⟩
  · intro X T
    refine ⟨⟨⟨fun g => g.b, fun f => Hom.mk (fun x => f (X.r x)) f (fun _ => rfl), ?_,
      fun _ => rfl⟩, fun _ => rfl⟩, ⟨⟨fun g => g.a, fun f => Hom.mk f (fun t => X.r (f t))
      (fun _ => rfl), ?_, fun _ => rfl⟩, fun _ => rfl⟩⟩
    · intro g
      obtain ⟨a, b, comm⟩ := g
      have hab : a = fun x => b (X.r x) := funext fun x => comm x
      subst hab
      rfl
    · intro g
      obtain ⟨a, b, comm⟩ := g
      have hba : b = fun t => X.r (a t) := funext fun t => (comm t).symm
      subst hba
      rfl
