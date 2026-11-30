import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1.H1
  intro hH k hk
  obtain ⟨M, hM⟩ := hH (k + 1) (by omega)
  set m0 := max M (2 ^ k) with hm0
  refine ⟨m0 ^ (k + 1), fun x hx => ?_⟩
  have hm0pos : 1 ≤ m0 := le_trans Nat.one_le_two_pow (le_max_right _ _)
  have hm0x : m0 ≤ x := le_trans (Nat.le_self_pow (by omega) m0) hx
  set m := Nat.findGreatest (fun m => m ^ (k + 1) ≤ x) x with hmdef
  have hmge : m0 ≤ m := Nat.le_findGreatest (P := fun m => m ^ (k + 1) ≤ x) hm0x hx
  have hmP : m ^ (k + 1) ≤ x := Nat.findGreatest_spec (P := fun m => m ^ (k + 1) ≤ x) hm0x hx
  have hm1 : 1 ≤ m := le_trans hm0pos hmge
  have hmlt : x < (m + 1) ^ (k + 1) := by
    by_contra hcon
    push_neg at hcon
    by_cases hmx : m + 1 ≤ x
    · exact Nat.findGreatest_is_greatest (P := fun m => m ^ (k + 1) ≤ x) (Nat.lt_succ_self m) hmx hcon
    · push_neg at hmx
      have := Nat.le_self_pow (show k + 1 ≠ 0 by omega) (m + 1)
      omega
  have h2m : x < 2 ^ (k + 1) * m ^ (k + 1) := by
    calc x < (m + 1) ^ (k + 1) := hmlt
      _ ≤ (2 * m) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (k + 1) * m ^ (k + 1) := by rw [mul_pow]
  have hmpos : 0 < m := hm1
  set t := x / m + 1 with ht
  have htlo : m ^ k ≤ t := by
    have : m ^ k ≤ x / m := (Nat.le_div_iff_mul_le hmpos).mpr (by rw [← pow_succ]; exact hmP)
    omega
  have hthi : t ≤ 4 ^ (k + 1) * m ^ k := by
    have h1 : x / m < 2 ^ (k + 1) * m ^ k :=
      (Nat.div_lt_iff_lt_mul hmpos).mpr (by rw [mul_assoc, ← pow_succ]; exact h2m)
    have h2 : 2 ^ (k + 1) * m ^ k ≤ 4 ^ (k + 1) * m ^ k :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
    omega
  have hkk : k + 1 - 1 = k := by omega
  obtain ⟨d, hd1, hdm, hsq⟩ := hM m (le_trans (le_max_left _ _) hmge) t
    (by rw [hkk]; exact htlo) (by rw [hkk]; exact hthi)
  have e : t * m = x / m * m + m := by rw [ht, add_mul, one_mul]
  have hlt := Nat.lt_div_mul_add (a := x) hmpos
  have hle := Nat.div_mul_le_self x m
  refine ⟨t * m + d, by omega, ?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    exact hsq p hp (Nat.le_of_dvd (by omega) hdvd) hdvd
  · have hy : t * m + d - x ≤ 2 * m := by omega
    calc (t * m + d - x) ^ k ≤ (2 * m) ^ k := Nat.pow_le_pow_left hy k
      _ = 2 ^ k * m ^ k := by rw [mul_pow]
      _ ≤ m * m ^ k := Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) hmge)
      _ = m ^ (k + 1) := by rw [pow_succ, mul_comm]
      _ ≤ x := hmP
