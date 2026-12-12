import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R4.H2.R3.H2.R1.H2
-- Credit: @MacChan1203

/-- An odd prime has the same weight at 2 as its successor.
    Factor the successor before applying induction, so that the
    argument decreases from p to (p+1)/2. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1.H2 := by
  intro W hOne hMul hTwo hPrime t
  have w2 : W 2 2 = 1 := by simpa using hTwo 2
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t ≤ 1
    · exact small.trans (Nat.one_le_pow _ _ (by decide))
    by_cases hp : t.Prime
    · by_cases ht : t = 2
      · rw [ht, w2, pow_one]
      have ht3 : 3 ≤ t := by omega
      let u := (1 + t) / 2
      have ho := hp.eq_two_or_odd.resolve_left ht
      have hu : 0 < u := by unfold u; omega
      have hlt : u < t := by unfold u; omega
      have he : 1 + t = 2 * u := by unfold u; omega
      have hw : W 2 t = 1 + W 2 u := by
        rw [hPrime 2 t hp ht3, if_neg ht, zero_add, he, hMul 2 2 u (by decide) hu, w2]
      rw [hw, pow_add, pow_one]
      exact (show t ≤ 2 * u by omega).trans (Nat.mul_le_mul_left 2 (ih u hlt))
    · obtain ⟨a, b, ha, hb, hab⟩ :=
        (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ t)).mp hp
      have hpos : 0 < a * b := by omega
      have ha0 := Nat.pos_of_mul_pos_right hpos
      have hb0 := Nat.pos_of_mul_pos_left hpos
      rw [← hab, hMul 2 a b ha0 hb0, pow_add]
      exact Nat.mul_le_mul (ih a ha) (ih b hb)
