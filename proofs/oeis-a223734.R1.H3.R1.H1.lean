import OMAReductions.R_oeis_a223734_R1_H3_R1

-- Step oeis-a223734.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a223734.R1.H3.R1
-- Credit: @josusanmartin
-- Squares are 0, 1 or 4 mod 8 so no sum of three is 7 mod 8, and a sum of three squares divisible by 4 has all three even so no primitive representation exists; hence reps n is empty.

lemma oma_sq8 (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases (x % 8) <;> simp

lemma oma_sq4 (x : ℕ) : (x ^ 2 % 4 = 0 ∧ x % 2 = 0) ∨ (x ^ 2 % 4 = 1 ∧ x % 2 = 1) := by
  have e : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := Nat.pow_mod x 2 4
  have h : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h2 : x % 2 = x % 4 % 2 := (Nat.mod_mod_of_dvd x (by norm_num)).symm
  rw [e, h2]
  interval_cases (x % 4) <;> simp

theorem OMA.solution : OMA.R_oeis_a223734_R1_H3_R1.H1 := by
  rintro n - hc ⟨-, he⟩
  have hem : OMA.S_oeis_a223734.reps n = ∅ := by
    ext ⟨x, y, z⟩
    simp only [OMA.S_oeis_a223734.reps, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, -, hs, hg⟩
    rcases hc with h | h
    · have hx := oma_sq8 x
      have hy := oma_sq8 y
      have hz := oma_sq8 z
      omega
    · have hx := oma_sq4 x
      have hy := oma_sq4 y
      have hz := oma_sq4 z
      have h2 : 2 ∣ Nat.gcd x (Nat.gcd y z) :=
        Nat.dvd_gcd (by omega) (Nat.dvd_gcd (by omega) (by omega))
      rw [hg] at h2
      omega
  rw [hem, Set.encard_empty] at he
  norm_num at he
