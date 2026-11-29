import OMAReductions.R_oeis_a365416_R1_H2_R1

-- Step oeis-a365416.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a365416.R1.H2.R1
-- Credit: @josusanmartin
-- With b even, 2k + 1 is a square y^2 = p^a + 2; squares mod 4 rule out even a, and squares mod 8 force p = 7 mod 8 for odd a, so the hypotheses are contradictory.

lemma oma_sq8 (y : ℕ) : y ^ 2 % 8 = 0 ∨ y ^ 2 % 8 = 1 ∨ y ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt y (show 8 > 0 by norm_num)
  interval_cases y % 8 <;> simp

lemma oma_podd (p m : ℕ) (hp : p % 2 = 1) : p ^ (2 * m + 1) % 8 = p % 8 := by
  have h2 : p ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt p (show 8 > 0 by norm_num)
    have h' : p % 8 % 2 = 1 := by omega
    interval_cases hh : p % 8 <;> simp_all
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h2]
  simp

theorem OMA.solution : OMA.R_oeis_a365416_R1_H2_R1.H1 := by
  intro k p a q b hk hp hq ha hb h1 h2 hbe hor
  exfalso
  obtain ⟨m, hm⟩ := hbe
  have hy : q ^ b = (q ^ m) ^ 2 := by rw [← pow_mul, hm]; ring_nf
  have hyy : (q ^ m) ^ 2 = p ^ a + 2 := by omega
  rcases Nat.even_or_odd a with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hz : p ^ a = (p ^ n) ^ 2 := by rw [← pow_mul, hn]; ring_nf
    rw [hz] at hyy
    have h4 : ∀ y : ℕ, y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
      intro y
      rw [Nat.pow_mod]
      have h := Nat.mod_lt y (show 4 > 0 by norm_num)
      interval_cases y % 4 <;> simp
    have e1 := h4 (q ^ m)
    have e2 := h4 (p ^ n)
    omega
  · have h8 := oma_sq8 (q ^ m)
    rcases hp.eq_two_or_odd with h2p | hpo
    · subst h2p
      have : 2 ^ a = 8 * 2 ^ (a - 3) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
      omega
    · have hpa := oma_podd p n hpo
      rw [← hn] at hpa
      have hne : p % 8 ≠ 7 := by
        rcases hor with he | h
        · exfalso
          obtain ⟨t, ht⟩ := he
          omega
        · exact h
      omega
