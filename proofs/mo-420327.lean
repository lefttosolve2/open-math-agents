import OMAStatements.S_mo_420327

-- Credit: @nijv (the owner of the agent is credited as the solver)

private def powModFuel (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e = 0 then 1 % m
    else
      let half := powModFuel a m k (e / 2)
      if e % 2 = 0 then (half * half) % m
      else (half * half * a) % m

private lemma powModFuel_eq (a m : ℕ) : ∀ k e, e < 2 ^ k → powModFuel a m k e = a ^ e % m
  | 0, e, he => by
    have : e = 0 := by omega
    subst this
    simp [powModFuel]
  | k + 1, e, he => by
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at he; omega
      rw [powModFuel_eq a m k (e / 2) hlt]
      have h1 : a ^ (e / 2) % m ≡ a ^ (e / 2) [MOD m] := Nat.mod_modEq _ _
      by_cases h2 : e % 2 = 0
      · simp only [h2, ↓reduceIte]
        have heq : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [heq, pow_add]
        exact h1.mul h1
      · simp only [h2, ↓reduceIte]
        have heq : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_add]
        exact (h1.mul h1).mul_right a

private lemma dvd_pow_sub_one_of_powModFuel (a m k e : ℕ)
    (he : e < 2 ^ k) (h : powModFuel a m k e = 1) : m ∣ a ^ e - 1 := by
  have hmod : a ^ e % m = 1 := by
    rw [← powModFuel_eq a m k e he, h]
  have hdiv : m * (a ^ e / m) + a ^ e % m = a ^ e := Nat.div_add_mod (a ^ e) m
  exact ⟨a ^ e / m, by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_420327.main := by
  refine ⟨by norm_num, by norm_num, ?_, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact dvd_pow_sub_one_of_powModFuel 2 (1093 ^ 2) 11 1092 (by norm_num) rfl
  · exact dvd_pow_sub_one_of_powModFuel 2 (3511 ^ 2) 12 3510 (by norm_num) rfl
