import OMAReductions.R_OeisA248123_conjecture_R1

-- Step OeisA248123.conjecture.R1.H1: hypothesis H1 of reduction OeisA248123.conjecture.R1
-- Credit: @dogaozden

theorem OMA.A248123.key (n m : ℕ) (hm : 0 < m) (hg : Nat.gcd m n = 1)
    (hd : (m * n) ∣ catalan (m + n)) : 0 < OeisA248123.a n := by
  unfold OeisA248123.a
  have hne : {m : ℕ | 0 < m ∧ Nat.gcd m n = 1 ∧ (m * n) ∣ catalan (m + n)}.Nonempty :=
    ⟨m, hm, hg, hd⟩
  exact (Nat.sInf_mem hne).1

theorem OMA.solution : OMA.R_OeisA248123_conjecture_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact OMA.A248123.key 1 1 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 2 3 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 3 2 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 4 21 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 5 9 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 6 11 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 7 11 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 8 77 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 9 5 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 10 13 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 11 6 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 12 85 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 13 10 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 14 5 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 15 1 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 16 77 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 17 11 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 18 5 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 19 11 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 20 1 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 21 4 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 22 7 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 23 13 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 24 29 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 25 18 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 26 7 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 27 14 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 28 1 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 29 15 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
  · exact OMA.A248123.key 30 11 (by norm_num) (by norm_num) (by rw [catalan_eq_centralBinom_div]; decide +kernel)
