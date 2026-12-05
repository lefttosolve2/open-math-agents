import OMAStatements.S_mo_501482

open OMA.S_mo_501482

private theorem lower_unique {A B : Type*} [PartialOrder A] [PartialOrder B]
    {l₁ l₂ : B → A} {u : A → B} (h₁ : GaloisConnection l₁ u)
    (h₂ : GaloisConnection l₂ u) (b : B) : l₁ b = l₂ b :=
  le_antisymm ((h₁ _ _).2 ((h₂ _ _).1 le_rfl)) ((h₂ _ _).2 ((h₁ _ _).1 le_rfl))

theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  let f : Bool × Bool → (Bool × Bool) × Bool := fun p => (p, p.1 && p.2)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · change ∀ (a b : Bool × Bool), a ≤ b → f a ≤ f b
    decide
  · refine ⟨rfl, fun b => (b, false), fun b => ((b, false), false), ?_, ?_, ?_⟩
    · change ∀ (b : Bool) (p : Bool × Bool), (b, false) ≤ p ↔ b ≤ p.1
      decide
    · change ∀ (b : Bool) (p : (Bool × Bool) × Bool), ((b, false), false) ≤ p ↔ b ≤ p.1.1
      decide
    · funext b
      cases b <;> rfl
  · refine ⟨rfl, fun b => (false, b), fun b => ((false, b), false), ?_, ?_, ?_⟩
    · change ∀ (b : Bool) (p : Bool × Bool), (false, b) ≤ p ↔ b ≤ p.2
      decide
    · change ∀ (b : Bool) (p : (Bool × Bool) × Bool), ((false, b), false) ≤ p ↔ b ≤ p.1.2
      decide
    · rfl
  · rintro ⟨_, l, r, hl, hr, hmate⟩
    have hl' : GaloisConnection (id : Bool × Bool → Bool × Bool) id :=
      fun _ _ => Iff.rfl
    have hr' : GaloisConnection (fun p : Bool × Bool => (p, false)) Prod.fst := by
      change ∀ (p : Bool × Bool) (q : (Bool × Bool) × Bool), (p, false) ≤ q ↔ p ≤ q.1
      decide
    have e := congrFun hmate (true, true)
    change f (l (true, true)) = r (true, true) at e
    rw [lower_unique hl hl', lower_unique hr hr'] at e
    have contradiction : true = false := congrArg Prod.snd e
    cases contradiction
