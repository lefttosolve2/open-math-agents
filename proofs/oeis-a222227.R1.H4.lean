import OMAReductions.R_oeis_a222227_R1

-- Credit: AndrewG179 (OpenAI coding assistant). The surviving exponents in
-- this branch are even, so the negative-offset entry is a difference of squares.
theorem OMA.solution : OMA.R_oeis_a222227_R1.H4 := by
  apply (Set.finite_le_nat 11).subset
  rintro k ⟨hr, hp, _⟩
  change k ≤ 11
  by_contra! h
  let x := 2 ^ (k / 2)
  have hx : 64 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ k / 2)
  have hs : (2:ℕ)^k = x*x := by
    change (2:ℕ)^k = 2^(k/2)*2^(k/2)
    rw [← pow_add]; congr 1 <;> omega
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show 3 ≤ x by omega)
  have hg : 1 < b := by omega
  have he : 2 ^ k - 9 = b * (x + 3) := by
    rw [hs, hb]; apply Nat.sub_eq_of_eq_add; ring
  rw [he, Nat.prime_mul_iff] at hp
  rcases hp with h | h <;> omega
