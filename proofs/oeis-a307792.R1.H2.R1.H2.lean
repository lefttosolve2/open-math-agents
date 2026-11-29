import OMAReductions.R_oeis_a307792_R1_H2_R1

-- Step oeis-a307792.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a307792.R1.H2.R1

/-! For n mod 200 in {65,70,110,145,185,190}, T = n(n+1)/2 is 45, 85 or 5 mod 100, so its tens digit is 4, 8 or 0; the digit product is then 0 or divisible by 4, but n = 2^i * odd with i <= 1 is positive and not divisible by 4. -/

theorem OMA.solution : OMA.R_oeis_a307792_R1_H2_R1.H2 := by
  intro i u v w n hr hp
  have hn : n = 2 ^ i.val * (3 ^ u * 5 ^ (v + 1) * 7 ^ w) := by
    simp only [n]; ring
  clear_value n
  have hodd : (3 ^ u * 5 ^ (v + 1) * 7 ^ w) % 2 = 1 := by
    rw [← Nat.odd_iff]
    exact ((Odd.pow (by decide)).mul (Odd.pow (by decide))).mul (Odd.pow (by decide))
  have hi : i.val = 0 ∨ i.val = 1 := by omega
  have hn4 : n % 4 ≠ 0 := by
    rcases hi with h | h <;> rw [hn, h] <;> simp only [pow_zero, pow_one, one_mul] <;> omega
  have hpos : 0 < n := by rw [hn]; positivity
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have h2 : n * (n + 1) = 200 * ((n / 200) * (200 * (n / 200) + 2 * (n % 200) + 1))
      + (n % 200) * (n % 200 + 1) := by
    conv_lhs => rw [← Nat.div_add_mod n 200]
    ring
  have hge : 65 * 66 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have heven : n * (n + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self n)
  generalize hX : (n / 200) * (200 * (n / 200) + 2 * (n % 200) + 1) = X at h2
  generalize hP : n * (n + 1) = P at h2 hge heven hp
  generalize hm : P / 2 = m at hp
  have key : (m / 10) % 10 = 0 ∨ (m / 10) % 10 = 4 ∨ (m / 10) % 10 = 8 := by
    rcases hr with h | h | h | h | h | h <;> rw [h] at h2 <;> omega
  have hm10 : 0 < m / 10 := by omega
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) hm10,
    List.prod_cons, List.prod_cons] at hp
  rcases key with hd | hd | hd
  · rw [hd] at hp; simp at hp; omega
  · have h4 : 4 ∣ n := ⟨m % 10 * (Nat.digits 10 (m / 10 / 10)).prod, by rw [← hp, hd]; ring⟩
    omega
  · have h4 : 4 ∣ n := ⟨m % 10 * 2 * (Nat.digits 10 (m / 10 / 10)).prod, by rw [← hp, hd]; ring⟩
    omega
