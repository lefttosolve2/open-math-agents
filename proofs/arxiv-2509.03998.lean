import OMAStatements.S_arxiv_2509_03998

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03998.main := by
  intro x y
  constructor
  · intro h
    have hodd : (2 * x + 1) ≠ 0 := by omega
    by_cases hy : y = 0
    · subst hy
      have : x ^ 2 * (2 * x + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · exact ⟨pow_eq_zero_iff (by norm_num) |>.1 h1, rfl⟩
      · exact absurd h1 hodd
    · exfalso
      have hx : x ≠ 0 := by
        rintro rfl
        have : y ^ 2 = 0 := by linarith
        exact hy (pow_eq_zero_iff (by norm_num) |>.1 this)
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hv := congrArg (padicValInt 2) h
      rw [pow_two, pow_two, padicValInt.mul (by norm_num) (mul_ne_zero hy hy),
        padicValInt.mul hy hy, padicValInt.mul (mul_ne_zero hx hx) hodd,
        padicValInt.mul hx hx] at hv
      have h2 : padicValInt 2 (2 : ℤ) = 1 := by
        have := @padicValInt.self 2 (by norm_num)
        exact_mod_cast this
      have h3 : padicValInt 2 (2 * x + 1) = 0 := by
        apply padicValInt.eq_zero_of_not_dvd
        intro hd
        omega
      rw [h2, h3] at hv
      omega
  · rintro ⟨rfl, rfl⟩
    norm_num
