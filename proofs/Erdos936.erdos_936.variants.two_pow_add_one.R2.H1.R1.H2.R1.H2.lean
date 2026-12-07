import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1

-- Step Erdos936.erdos_936.variants.two_pow_add_one.R2.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos936.erdos_936.variants.two_pow_add_one.R2.H1.R1.H2.R1
-- Credit: @marsrat
-- H2 := ∀ (p t : ℕ), p.Prime → 5 ≤ p → t.Prime → 3 < t →     t ∣ 2 ^ (2 * p) - 2 ^ p + 1 → p < t

private lemma zmod7_pow3 : (2 : ZMod 7) ^ 3 = 1 := by decide

private lemma zmod7_r1 : (2 : ZMod 7) ^ (2 * 1) - (2 : ZMod 7) ^ 1 + 1 ≠ 0 := by decide

private lemma zmod7_r2 : (2 : ZMod 7) ^ (2 * 2) - (2 : ZMod 7) ^ 2 + 1 ≠ 0 := by decide

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1.H2 := by
  intro p t hp hp5 ht ht3 hdiv
  have : Fact t.Prime := ⟨ht⟩
  have ha0 : (2 : ZMod t) ≠ 0 := by
    intro h
    have hd : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).1 (by simpa using h)
    exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)
  have hle : 2 ^ p ≤ 2 ^ (2 * p) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hmul : (2 ^ p + 1) * (2 ^ (2 * p) - 2 ^ p + 1) = 2 ^ (3 * p) + 1 := by
    zify [hle]
    rw [show 2 * p = p * 2 by ring, show 3 * p = p * 3 by ring]
    simp only [pow_mul]
    ring
  have hd3p : t ∣ 2 ^ (3 * p) + 1 := by
    rw [← hmul]
    exact dvd_mul_of_dvd_right hdiv _
  have h3p : (2 : ZMod t) ^ (3 * p) = -1 := by
    have hz : ((2 ^ (3 * p) + 1 : ℕ) : ZMod t) = 0 :=
      (ZMod.natCast_eq_zero_iff _ t).2 hd3p
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h6p : (2 : ZMod t) ^ (6 * p) = 1 := by
    rw [show 6 * p = 3 * p * 2 by ring, pow_mul, h3p]
    norm_num
  have hord6p : orderOf (2 : ZMod t) ∣ 6 * p := orderOf_dvd_of_pow_eq_one h6p
  have hordt : orderOf (2 : ZMod t) ∣ t - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  have hndvd6 : ¬ orderOf (2 : ZMod t) ∣ 6 := by
    intro h6
    have hpow6 : (2 : ZMod t) ^ 6 = 1 := orderOf_dvd_iff_pow_eq_one.1 h6
    have hz63 : ((63 : ℕ) : ZMod t) = 0 := by
      have h64 : ((63 : ℕ) : ZMod t) + 1 = (2 : ZMod t) ^ 6 := by
        calc ((63 : ℕ) : ZMod t) + 1 = ((63 + 1 : ℕ) : ZMod t) := by rw [Nat.cast_add, Nat.cast_one]
          _ = ((2 ^ 6 : ℕ) : ZMod t) := by rw [show 63 + 1 = 2 ^ 6 by decide]
          _ = (2 : ZMod t) ^ 6 := by rw [Nat.cast_pow]; rfl
      rw [hpow6] at h64
      exact add_right_cancel (h64.trans (zero_add 1).symm)
    have ht63 : t ∣ 63 := (ZMod.natCast_eq_zero_iff 63 t).1 hz63
    have ht7 : t = 7 := by
      have ht63' : t ∣ 3 ^ 2 * 7 := by simpa using ht63
      rcases ht.dvd_mul.1 ht63' with h9 | h7
      · have ht3' : t ∣ 3 := ht.dvd_of_dvd_pow h9
        exact absurd (Nat.le_of_dvd (by decide) ht3') (by omega)
      · exact (Nat.dvd_prime (by decide : Nat.Prime 7)).1 h7 |>.resolve_left ht.ne_one
    subst ht7
    have hz7 : (2 : ZMod 7) ^ (2 * p) - (2 : ZMod 7) ^ p + 1 = 0 := by
      have hz := (ZMod.natCast_eq_zero_iff _ 7).2 hdiv
      rw [Nat.cast_add, Nat.cast_sub hle] at hz
      push_cast at hz
      exact hz
    have h2p : (2 : ZMod 7) ^ p = (2 : ZMod 7) ^ (p % 3) := by
      conv_lhs =>
        rw [← Nat.div_add_mod p 3, pow_add, pow_mul, zmod7_pow3, one_pow, one_mul]
    have h22p : (2 : ZMod 7) ^ (2 * p) = (2 : ZMod 7) ^ (2 * (p % 3)) := by
      rw [mul_comm 2 p, pow_mul, h2p, ← pow_mul, mul_comm]
    rw [h22p, h2p] at hz7
    have hndvd3 : ¬ 3 ∣ p := by
      intro h3p'
      rcases hp.eq_one_or_self_of_dvd 3 h3p' with h | h <;> omega
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod with hr | hr
    · rw [hr] at hz7
      exact zmod7_r1 hz7
    · rw [hr] at hz7
      exact zmod7_r2 hz7
  have hpdvd : p ∣ orderOf (2 : ZMod t) := by
    by_contra hnp
    have hcop : Nat.Coprime (orderOf (2 : ZMod t)) p :=
      (hp.coprime_iff_not_dvd.2 hnp).symm
    exact hndvd6 (hcop.dvd_of_dvd_mul_right hord6p)
  have hpt : p ∣ t - 1 := dvd_trans hpdvd hordt
  have hle_sub : p ≤ t - 1 := Nat.le_of_dvd (by omega) hpt
  omega

