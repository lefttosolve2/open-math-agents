import OMAReductions.R_oeis_a307792_R1_H2_R1

-- Step oeis-a307792.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a307792.R1.H2.R1

/-! n = 0 or 15 mod 20 gives 20 | n(n+1), so T = n(n+1)/2 ends in 0 and its digit product is 0 (or 1 when T = 0), never n > 0. -/

theorem OMA.a307792_H1_aux (n : ℕ) (h : n % 20 = 0 ∨ n % 20 = 15)
    (hp : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  have hx : n * (n + 1) % 20 = 0 := by
    rcases h with h | h
    · have h1 : (n + 1) % 20 = 1 := by omega
      rw [Nat.mul_mod, h, h1]
    · have h1 : (n + 1) % 20 = 16 := by omega
      rw [Nat.mul_mod, h, h1]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp at hp
  have hT : (n * (n + 1) / 2) % 10 = 0 := by
    generalize n * (n + 1) = x at hx
    omega
  have h2 : 2 ≤ n * (n + 1) := by nlinarith
  have hTpos : 0 < n * (n + 1) / 2 := by omega
  rw [Nat.digits_def' (by norm_num) hTpos, List.prod_cons, hT, zero_mul] at hp
  omega

theorem OMA.solution : OMA.R_oeis_a307792_R1_H2_R1.H1 := by
  intro i u v w n h hp
  exact (OMA.a307792_H1_aux n h hp).elim
