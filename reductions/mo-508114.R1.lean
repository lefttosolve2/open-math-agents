import OMAStatements.S_mo_508114

namespace OMA.R_mo_508114_R1

/-- Classification of the case in which both odd prime powers are squares. -/
def H1 : Prop := ∀ e u v : ℕ,
  IsPrimePow e → Even e → IsPrimePow u → Odd u → IsPrimePow v → Odd v →
  IsSquare u → IsSquare v →
  (e+u=v → (e,u,v) = (16,9,25) ∨ (e,u,v) = (32,49,81)) ∧ u+v ≠ e

/-- Infinitely many primitive triples remain after excluding the case of two odd squares. -/
def H2 : Prop :=
  {t : ℕ × ℕ × ℕ | IsPrimePow t.1 ∧ IsPrimePow t.2.1 ∧ IsPrimePow t.2.2 ∧
    t.1 + t.2.1 = t.2.2 ∧ Nat.gcd t.1 t.2.1 = 1 ∧
    ¬ ((Even t.1 ∧ Odd t.2.1 ∧ Odd t.2.2 ∧ IsSquare t.2.1 ∧ IsSquare t.2.2) ∨
      (Even t.2.1 ∧ Odd t.1 ∧ Odd t.2.2 ∧ IsSquare t.1 ∧ IsSquare t.2.2) ∨
      (Even t.2.2 ∧ Odd t.1 ∧ Odd t.2.1 ∧ IsSquare t.1 ∧ IsSquare t.2.1))}.Infinite

theorem square_exceptions (classify : H1) {x y z : ℕ}
    (hx : IsPrimePow x) (hy : IsPrimePow y) (hz : IsPrimePow z) (hs : x+y=z)
    (h : (Even x ∧ Odd y ∧ Odd z ∧ IsSquare y ∧ IsSquare z) ∨
      (Even y ∧ Odd x ∧ Odd z ∧ IsSquare x ∧ IsSquare z) ∨
      (Even z ∧ Odd x ∧ Odd y ∧ IsSquare x ∧ IsSquare y)) :
    (x,y,z) ∈ ({(16,9,25),(9,16,25),(32,49,81),(49,32,81)} : Set (ℕ × ℕ × ℕ)) := by
  rcases h with ⟨he, hu, hv, hsq, hsq'⟩ | ⟨he, hu, hv, hsq, hsq'⟩ | ⟨he, hu, hv, hsq, hsq'⟩
  · have hclass := (classify x y z hx he hy hu hz hv hsq hsq').1 hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hclass with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · have hclass := (classify y x z hy he hx hu hz hv hsq hsq').1 (by rwa [Nat.add_comm])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hclass with h | h
    · exact Or.inr (Or.inl (congrArg (fun t : ℕ × ℕ × ℕ => (t.2.1,t.1,t.2.2)) h))
    · exact Or.inr (Or.inr (Or.inr (congrArg (fun t : ℕ × ℕ × ℕ => (t.2.1,t.1,t.2.2)) h)))
  · exact False.elim ((classify z x y hz he hx hu hy hv hsq hsq').2 hs)

theorem remaining_iff (classify : H1) : H2 ↔
    {t : ℕ × ℕ × ℕ | IsPrimePow t.1 ∧ IsPrimePow t.2.1 ∧ IsPrimePow t.2.2 ∧
    t.1 + t.2.1 = t.2.2 ∧ Nat.gcd t.1 t.2.1 = 1}.Infinite := by
  constructor
  · intro h
    exact h.mono (fun t ht => ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1⟩)
  · intro h
    change ¬ Set.Finite _
    intro hf
    apply h
    have hfour : ({(16,9,25),(9,16,25),(32,49,81),(49,32,81)} : Set (ℕ × ℕ × ℕ)).Finite :=
      (((Set.finite_singleton ((49,32,81) : ℕ × ℕ × ℕ)).insert (32,49,81)).insert
        (9,16,25)).insert (16,9,25)
    refine (hf.union hfour).subset ?_
    rintro ⟨x,y,z⟩ ⟨hx,hy,hz,hs,hg⟩
    by_cases hsq : (Even x ∧ Odd y ∧ Odd z ∧ IsSquare y ∧ IsSquare z) ∨
      (Even y ∧ Odd x ∧ Odd z ∧ IsSquare x ∧ IsSquare z) ∨
      (Even z ∧ Odd x ∧ Odd y ∧ IsSquare x ∧ IsSquare y)
    · exact Or.inr (square_exceptions classify hx hy hz hs hsq)
    · exact Or.inl ⟨hx,hy,hz,hs,hg,hsq⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_508114.main := by
  intro h₁ h₂
  exact (remaining_iff h₁).mp h₂

end OMA.R_mo_508114_R1
