import OMAStatements.S_oeis_a249807

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a249807

private lemma nextSquares_nonempty (hF : hardyLittlewoodF) {total : ℕ} (ht : 0 < total) :
    (nextSquares total).Nonempty := by
  have h1 : (0 : ℤ) < 1 := by omega
  have h2 : Int.gcd (Int.gcd (1 : ℤ) 0 : ℤ) (total : ℤ) = 1 := by simp
  have h3 : ¬ (Even ((1 : ℤ) + 0) ∧ Even (total : ℤ)) := by
    rintro ⟨⟨k, hk⟩, _⟩
    omega
  have h4 : ¬ IsSquare ((0 : ℤ) ^ 2 - 4 * 1 * (total : ℤ)) := by
    rintro ⟨k, hk⟩
    have hk0 : 0 ≤ k * k := mul_self_nonneg k
    omega
  have hinf := (hF 1 0 (total : ℤ) h1 h2 h3 h4).1
  rcases hinf.nonempty with ⟨p, hp, m, hm, heq⟩
  refine ⟨m * m, Nat.mul_pos hm hm, ⟨m, rfl⟩, ?_⟩
  have hpeq : total + m * m = p := by
    have hz : ((total + m * m : ℕ) : ℤ) = (p : ℤ) := by
      push_cast
      have hsq : (m : ℤ) ^ 2 = (m : ℤ) * (m : ℤ) := sq (m : ℤ)
      linarith
    exact_mod_cast hz
  rw [hpeq]
  exact hp

private lemma state_pos (hF : hardyLittlewoodF) :
    ∀ n : ℕ, ∃ total s : ℕ, 0 < total ∧ state n = some (total, s)
  | 0 => ⟨1, 1, Nat.one_pos, rfl⟩
  | n + 1 => by
    rcases state_pos hF n with ⟨total, s, ht, hst⟩
    have hne : (nextSquares total).Nonempty := nextSquares_nonempty hF ht
    have hnt : ∃ s', nextTerm total = some s' := by
      unfold nextTerm
      exact ⟨_, dif_pos hne⟩
    rcases hnt with ⟨s', hs'⟩
    refine ⟨total + s', s', Nat.add_pos_left ht _, ?_⟩
    simp [state, hst, hs']

theorem OMA.solution : type_of% @OMA.S_oeis_a249807.main := by
  intro hF n
  rcases state_pos hF n with ⟨_, s, _, hst⟩
  exact ⟨s, by simp [a, hst]⟩
