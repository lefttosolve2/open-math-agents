import OMAStatements.S_arxiv_2005_07736

open OMA.S_arxiv_2005_07736 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07736.main := by
  have h0 : ∀ n : ℕ, ∃ a b c : ℤ, 2 * a = 5 * n * (n + 1) ∧ 2 * b = 5 * n * (1 - n) ∧
      6 * c = 5 * n * (1 - n ^ 2) - 30 * n ∧
      M0 ^ n = !![1, (n : ℤ), 0, 0; 0, 1, 0, 0; 5 * n, a, 1, 0; b, c, -n, 1] := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, 0, 0, by simp, by simp, by simp, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      obtain ⟨a, b, c, ha, hb, hc, h⟩ := ih
      refine ⟨a + 5 * n + 5, b - 5 * n, b + c - 5 * n - 5, ?_, ?_, ?_, ?_⟩
      · push_cast; linarith
      · push_cast; linarith
      · push_cast; nlinarith
      · rw [pow_succ, h]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M0, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have h1 : ∀ n : ℕ, M1 ^ n = !![1, 0, 0, 0; 0, 1, 0, (n : ℤ); 0, 0, 1, 0; 0, 0, 0, 1] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M1, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp h2 h3
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, c, ha, hb, hc, h⟩ := h0 p
    have hcop : IsCoprime (p : ℤ) 6 := by
      rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by norm_num, Nat.isCoprime_iff_coprime]
      have h6 : p.Coprime 2 ∧ p.Coprime 3 := by
        constructor
        · exact (Nat.coprime_primes hp Nat.prime_two).2 h2
        · exact (Nat.coprime_primes hp Nat.prime_three).2 h3
      exact Nat.Coprime.mul_right h6.1 h6.2
    have key : ∀ x : ℤ, (p : ℤ) ∣ 6 * x → (p : ℤ) ∣ x := fun x hx => hcop.dvd_of_dvd_mul_left hx
    have da : (p : ℤ) ∣ a := key a ⟨5 * 3 * (p + 1), by linarith⟩
    have db : (p : ℤ) ∣ b := key b ⟨5 * 3 * (1 - p), by linarith⟩
    have dc : (p : ℤ) ∣ c := key c ⟨5 * (1 - p ^ 2) - 30, by linarith⟩
    rw [h]
    ext i j
    have ea := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).2 da
    have eb := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).2 db
    have ec := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).2 dc
    fin_cases i <;> fin_cases j <;> simp [ea, eb, ec]
  · decide +kernel
  · decide +kernel
  · intro p hp
    rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
