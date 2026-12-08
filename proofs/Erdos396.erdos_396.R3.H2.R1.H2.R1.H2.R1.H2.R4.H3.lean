import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R4

/-!
Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2.R4.H3. By Kummer's theorem in the digit-sum form
`sub_one_mul_padicValNat_choose_eq_sub_sum_digits'`,
`(p - 1) * v_p(C(n + n, n)) = s_p(n) + s_p(n) - s_p(n + n)`, which is positive by hypothesis, so
`v_p(C(n + n, n)) ≥ 1`. The carry form `padicValNat_choose'` with the bound `b = 2 n + 1`
(valid because `log p (n + n) ≤ n + n`) writes this valuation as the number of
`j ∈ [1, 2 n + 1)` with `p ^ j ≤ n % p ^ j + n % p ^ j = 2 (n % p ^ j)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R4.H3 := by
  intro p n hp hlt
  have := Fact.mk hp
  have hlog : Nat.log p (n + n) < 2 * n + 1 := by
    have := Nat.log_le_self p (n + n)
    omega
  have hcard := padicValNat_choose' (p := p) (n := n) (k := n) hlog
  have hdig := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (n := n) (k := n)
  have h2n : 2 * n = n + n := by ring
  rw [h2n] at hlt
  have hpos : 0 < padicValNat p (Nat.choose (n + n) n) := by
    rcases Nat.eq_zero_or_pos (padicValNat p (Nat.choose (n + n) n)) with h | h
    · rw [h, mul_zero] at hdig
      omega
    · exact h
  rw [hcard] at hpos
  have hfilt : ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)) =
      ((Finset.Ico 1 (2 * n + 1)).filter fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    apply Finset.filter_congr
    intro j _
    rw [two_mul]
  rw [hfilt]
  omega
