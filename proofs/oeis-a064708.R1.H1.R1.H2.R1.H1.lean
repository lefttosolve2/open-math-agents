import OMAReductions.R_oeis_a064708_R1_H1_R1_H2_R1

-- Credit: @eltociear
-- If 3 ∣ y neither y^l ∓ 1 is divisible by 3. Otherwise 3^(a-1) divides (y²)^l - 1 = (y^l+1)(y^l-1); lifting the exponent (padicValNat.pow_sub_pow) gives v₃((y²)^l - 1) = v₃(y² - 1) + v₃(l) ≤ v₃(y² - 1) + 1, so 3^(a-2) ∣ (y+1)(y-1), and since 3 divides only one factor, 3^(a-2) ∣ y ∓ 1. Then y ≥ 3^(a-2) - 1 and y^l ≥ y² ≥ (3^(a-2) - 1)² > 6^a + 1 for a ≥ 13.

namespace EltQ_oeis_a064708_R1_H1_R1_H2_R1

theorem num_bound (m : ℕ) : 6 ^ (m + 13) + 1 < (3 ^ (m + 11) - 1) ^ 2 := by
  have h1 : 2 * 6 ^ (m + 13) ≤ 9 ^ (m + 11) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      have e1 : 6 ^ (m + 1 + 13) = 6 * 6 ^ (m + 13) := by ring
      have e2 : 9 ^ (m + 1 + 11) = 9 * 9 ^ (m + 11) := by ring
      rw [e1, e2]; omega
  have h2 : 9 ^ (m + 11) = (3 ^ (m + 11)) ^ 2 := by
    rw [← pow_mul, show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have h3 : 2 * 3 ^ (m + 11) + 2 ≤ 6 ^ (m + 13) := by
    have h5 : 3 ^ (m + 11) ≤ 6 ^ (m + 11) := Nat.pow_le_pow_left (by norm_num) _
    have h6 : 6 ^ (m + 13) = 36 * 6 ^ (m + 11) := by ring
    have h7 : 1 ≤ 6 ^ (m + 11) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h4 : 1 ≤ 3 ^ (m + 11) := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨s, hs⟩ : ∃ s, 3 ^ (m + 11) = s + 1 := ⟨3 ^ (m + 11) - 1, by omega⟩
  rw [hs] at h2 h3 ⊢
  simp only [Nat.add_sub_cancel]
  nlinarith

theorem keyL : ∀ a y l : ℕ, 13 ≤ a → 1 < y → l.Prime → y ^ l ≤ 6 ^ a + 1 →
    ¬ (3 ^ (a - 1) ∣ y ^ l - 1 ∨ 3 ^ (a - 1) ∣ y ^ l + 1) := by
  intro a y l ha hy hl hle hdvd
  have := Fact.mk Nat.prime_three
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 13 := ⟨a - 13, by omega⟩
  rw [show m + 13 - 1 = (m + 11) + 1 by omega] at hdvd
  have hl2 : 2 ≤ l := hl.two_le
  have hyl : y ^ 2 ≤ y ^ l := Nat.pow_le_pow_right (by omega) hl2
  have hy2 : 4 ≤ y ^ 2 := by nlinarith
  have h3 : ¬ 3 ∣ y := by
    intro h
    have h3l : 3 ∣ y ^ l := dvd_pow h hl.ne_zero
    have h3k : 3 ∣ 3 ^ (m + 11 + 1) := dvd_pow_self 3 (by omega)
    rcases hdvd with h' | h'
    · have := h3k.trans h'; omega
    · have := h3k.trans h'; omega
  have hsq2 : (y ^ 2) ^ l - 1 = (y ^ l + 1) * (y ^ l - 1) := by
    rw [show (y ^ 2) ^ l = (y ^ l) ^ 2 by ring]
    have := Nat.sq_sub_sq (y ^ l) 1
    simpa using this
  have hmul : 3 ^ (m + 11 + 1) ∣ (y ^ 2) ^ l - 1 := by
    rw [hsq2]
    rcases hdvd with h | h
    · exact Dvd.dvd.mul_left h _
    · exact Dvd.dvd.mul_right h _
  have hmod : y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hy2m : y ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]; rcases hmod with h | h <;> rw [h]
  have hval := padicValNat.pow_sub_pow (p := 3) (by decide) (x := y ^ 2) (y := 1)
    (by omega) (by omega) (fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)) hl.ne_zero
  rw [one_pow] at hval
  have hvl : padicValNat 3 l ≤ 1 := by
    by_cases h : l = 3
    · subst h; simp
    · rw [padicValNat.eq_zero_of_not_dvd]
      · omega
      · intro hd; exact h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp hd).symm
  have hne : (y ^ 2) ^ l - 1 ≠ 0 := by
    have : 4 ≤ (y ^ 2) ^ l := le_trans hy2 (Nat.le_self_pow hl.ne_zero _)
    omega
  have hk1 := (padicValNat_dvd_iff_le hne).mp hmul
  rw [hval] at hk1
  have hne2 : y ^ 2 - 1 ≠ 0 := by omega
  have hd2 : 3 ^ (m + 11) ∣ y ^ 2 - 1 := (padicValNat_dvd_iff_le hne2).mpr (by omega)
  have hsq : y ^ 2 - 1 = (y + 1) * (y - 1) := by
    have := Nat.sq_sub_sq y 1
    simpa using this
  rw [hsq] at hd2
  have hbig : 3 ^ (m + 11) ≤ y + 1 := by
    rcases hmod with h | h
    · have hc : Nat.Coprime (3 ^ (m + 11)) (y + 1) :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
      have hd' : 3 ^ (m + 11) ∣ y - 1 := hc.dvd_of_dvd_mul_left hd2
      have := Nat.le_of_dvd (by omega) hd'
      omega
    · have hc : Nat.Coprime (3 ^ (m + 11)) (y - 1) :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
      rw [mul_comm] at hd2
      have hd' : 3 ^ (m + 11) ∣ y + 1 := hc.dvd_of_dvd_mul_left hd2
      exact Nat.le_of_dvd (by omega) hd'
  have hnum := num_bound m
  have hy' : 3 ^ (m + 11) - 1 ≤ y := by omega
  have := Nat.pow_le_pow_left hy' 2
  omega

end EltQ_oeis_a064708_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1_H2_R1.H1 := EltQ_oeis_a064708_R1_H1_R1_H2_R1.keyL
