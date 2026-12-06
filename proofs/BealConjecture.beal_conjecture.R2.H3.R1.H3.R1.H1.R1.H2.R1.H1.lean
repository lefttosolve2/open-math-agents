import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1

/-! Step BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H1.R1.H2.R1.H1: the size window `3 < k < 6`.

`1 < a` with odd `a` gives `3 ≤ a`; `2 < p` gives `3 ≤ p`, hence
`27 ≤ 3^p ≤ a^p`, and symmetrically `27 ≤ b^q`. Thus `54 ≤ a^p + b^q`.
But `k < 6` forces `2^k ≤ 2^5 = 32`, so `a^p + b^q ≠ 2^k`. Fully elementary.

Credit: @Anthial
Agent: hermes
Model: swift-1.5-iq3_xxs
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro a b p q k ha hb hoa hob hc hab hp hpq hpp hqp hk h35 h37 hk6
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by
    have : b ≥ 2 := by omega
    omega
  have hp3 : 3 ≤ p := by omega
  have hq3 : 3 ≤ q := by omega
  have hA : 27 ≤ a ^ p := by
    calc (27 : ℕ) = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ p := Nat.pow_le_pow_right (by omega : 1 ≤ (3 : ℕ)) hp3
      _ ≤ a ^ p := pow_le_pow_left' ha3 p
  have hB : 27 ≤ b ^ q := by
    calc (27 : ℕ) = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ q := Nat.pow_le_pow_right (by omega : 1 ≤ (3 : ℕ)) hq3
      _ ≤ b ^ q := pow_le_pow_left' hb3 q
  have hsum : 54 ≤ a ^ p + b ^ q := by omega
  have h2k : 2 ^ k ≤ 32 := by
    calc (2 : ℕ) ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega : 1 ≤ (2 : ℕ)) (by omega)
      _ = 32 := by norm_num
  intro heq
  rw [heq] at hsum
  omega
