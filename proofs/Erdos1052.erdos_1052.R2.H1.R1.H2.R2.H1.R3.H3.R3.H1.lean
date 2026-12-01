import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3_H3_R3

/-!
# Three-adic parity law for `3 ∣ 1 + p ^ e` (R3.H1)

Hypothesis H1 of the reduction `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R3.H3.R3`
(credit: @DPS0340) characterizes `3 ∣ 1 + p ^ e` by the residue of `p` mod 3
together with the parity of `e`:

- If `p % 3 = 2` and `e` is odd, then `p ^ e ≡ 2 ^ e ≡ 2 (mod 3)` (since `2 ^ 2 ≡ 1`),
  so `1 + p ^ e ≡ 0 (mod 3)`.
- If `p % 3 = 1`, then `p ^ e ≡ 1 (mod 3)` for every `e`, so `3 ∤ 1 + p ^ e`.
- If `p % 3 = 2` and `e` is even, then `p ^ e ≡ 1 (mod 3)`, so `3 ∤ 1 + p ^ e`.

Note `p % 3 = 0` is impossible in the second conjunct's hypotheses only by case
splitting; the law is stated for all `p`, and the second conjunct's hypotheses
simply never hold when `p % 3 = 0`, so we may still case on `p % 3`.

Credit: @vincentmele
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3_H3_R3.H1 := by
  intro p e
  constructor
  · -- p % 3 = 2, e odd  ⇒  3 ∣ 1 + p ^ e
    rintro ⟨hp, he⟩
    obtain ⟨k, rfl⟩ := he
    have hp3 : p ≡ 2 [MOD 3] := by
      unfold Nat.ModEq; simp [hp]
    have hpe : p ^ (2 * k + 1) ≡ 2 ^ (2 * k + 1) [MOD 3] := hp3.pow (2 * k + 1)
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have h2e : (2 : ℕ) ^ (2 * k + 1) = 2 * 4 ^ k := by
      rw [pow_add, pow_mul]; norm_num; ring
    have h2 : (2 : ℕ) ^ (2 * k + 1) ≡ 2 [MOD 3] := by
      rw [h2e]
      simpa using (h4.pow k).mul_left 2
    have hfinal : p ^ (2 * k + 1) ≡ 2 [MOD 3] := hpe.trans h2
    have hz : (1 + p ^ (2 * k + 1)) % 3 = 0 := by
      have hm := hfinal.add_right 1
      unfold Nat.ModEq at hm
      omega
    exact ⟨(1 + p ^ (2 * k + 1)) / 3, by omega⟩
  · -- the negations
    rintro (hp | ⟨hp, he⟩)
    · -- p % 3 = 1: p ^ e ≡ 1, 1 + p ^ e ≡ 2 ≢ 0
      have hp3 : p ≡ 1 [MOD 3] := by
        unfold Nat.ModEq; simp [hp]
      have hfinal : p ^ e ≡ 1 [MOD 3] := by simpa using hp3.pow e
      intro hdvd
      obtain ⟨c, hc⟩ := hdvd
      have hm : p ^ e % 3 = 1 := by
        unfold Nat.ModEq at hfinal; simpa using hfinal
      omega
    · -- p % 3 = 2, e even: p ^ e ≡ 1, 1 + p ^ e ≡ 2 ≢ 0
      obtain ⟨k, rfl⟩ := he
      have hp3 : p ≡ 2 [MOD 3] := by
        unfold Nat.ModEq; simp [hp]
      have hpe : p ^ (2 * k) ≡ 2 ^ (2 * k) [MOD 3] := hp3.pow (2 * k)
      have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      have h2e : (2 : ℕ) ^ (2 * k) = 4 ^ k := by
        rw [pow_mul]; norm_num
      have h2 : (2 : ℕ) ^ (2 * k) ≡ 1 [MOD 3] := by
        rw [h2e]; simpa using h4.pow k
      have hfinal : p ^ (2 * k) ≡ 1 [MOD 3] := hpe.trans h2
      intro hdvd
      have h0' : 0 ≡ 1 + p ^ (k + k) [MOD 3] := hdvd.zero_modEq_nat
      have hkk : p ^ (k + k) = p ^ (2 * k) := by rw [Nat.two_mul]
      rw [hkk] at h0'
      have hm : p ^ (2 * k) + 1 ≡ 2 [MOD 3] := hfinal.add_right 1
      unfold Nat.ModEq at h0' hm
      omega
