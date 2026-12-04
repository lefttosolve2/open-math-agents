import OMAReductions.R_oeis_a097977_R1

private lemma sqfree_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : Nat.Coprime a b) : Squarefree (a * b) :=
  Nat.squarefree_mul_iff.mpr ⟨hcop, ha, hb⟩

theorem OMA.solution : OMA.R_oeis_a097977_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · refine ⟨2, by norm_num, ?_, ?_⟩
    · exact (by norm_num : Nat.Prime 3).squarefree
    · rw [show (2 + 1 : ℕ) = 3 by norm_num, Nat.Prime.primeFactors (by norm_num)]
      simp
  · refine ⟨13, by norm_num, ?_, ?_⟩
    · rw [show (13 + 2 : ℕ) = 3 * 5 by norm_num]
      exact sqfree_mul_of_coprime (by norm_num : Nat.Prime 3).squarefree
        (by norm_num : Nat.Prime 5).squarefree (by decide)
    · rw [show (13 + 2 : ℕ) = 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
      decide
  · refine ⟨67, by norm_num, ?_, ?_⟩
    · rw [show (67 + 3 : ℕ) = 2 * (5 * 7) by norm_num]
      exact sqfree_mul_of_coprime (by norm_num : Nat.Prime 2).squarefree
        (sqfree_mul_of_coprime (by norm_num : Nat.Prime 5).squarefree
          (by norm_num : Nat.Prime 7).squarefree (by decide)) (by decide)
    · rw [show (67 + 3 : ℕ) = 2 * (5 * 7) by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
  · refine ⟨1151, by norm_num, ?_, ?_⟩
    · rw [show (1151 + 4 : ℕ) = 3 * (5 * (7 * 11)) by norm_num]
      exact sqfree_mul_of_coprime (by norm_num : Nat.Prime 3).squarefree
        (sqfree_mul_of_coprime (by norm_num : Nat.Prime 5).squarefree
          (sqfree_mul_of_coprime (by norm_num : Nat.Prime 7).squarefree
            (by norm_num : Nat.Prime 11).squarefree (by decide)) (by decide)) (by decide)
    · rw [show (1151 + 4 : ℕ) = 3 * (5 * (7 * 11)) by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
      decide
  · refine ⟨9277, by norm_num, ?_, ?_⟩
    · rw [show (9277 + 5 : ℕ) = 2 * (3 * (7 * (13 * 17))) by norm_num]
      exact sqfree_mul_of_coprime (by norm_num : Nat.Prime 2).squarefree
        (sqfree_mul_of_coprime (by norm_num : Nat.Prime 3).squarefree
          (sqfree_mul_of_coprime (by norm_num : Nat.Prime 7).squarefree
            (sqfree_mul_of_coprime (by norm_num : Nat.Prime 13).squarefree
              (by norm_num : Nat.Prime 17).squarefree (by decide)) (by decide)) (by decide)) (by decide)
    · rw [show (9277 + 5 : ℕ) = 2 * (3 * (7 * (13 * 17))) by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
  · refine ⟨1616609, by norm_num, ?_, ?_⟩
    · rw [show (1616609 + 6 : ℕ) = 5 * (7 * (11 * (13 * (17 * 19)))) by norm_num]
      exact sqfree_mul_of_coprime (by norm_num : Nat.Prime 5).squarefree
        (sqfree_mul_of_coprime (by norm_num : Nat.Prime 7).squarefree
          (sqfree_mul_of_coprime (by norm_num : Nat.Prime 11).squarefree
            (sqfree_mul_of_coprime (by norm_num : Nat.Prime 13).squarefree
              (sqfree_mul_of_coprime (by norm_num : Nat.Prime 17).squarefree
                (by norm_num : Nat.Prime 19).squarefree (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
    · rw [show (1616609 + 6 : ℕ) = 5 * (7 * (11 * (13 * (17 * 19)))) by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
      decide
