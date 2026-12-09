import OMAStatements.S_mo_217654

open OMA.S_mo_217654

private lemma binary_bound {n p : ℕ}
    (hp : p < 2 ^ (n + 2))
    (hzero : digit 2 n p = 0)
    (hzero_succ : digit 2 (n + 1) p = 0) :
    p < 2 ^ n := by
  have hpow_pos : 0 < 2 ^ n := pow_pos (by norm_num) n
  have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by
    rw [pow_add]
    ring
  have hdiv : p / 2 ^ (n + 1) = (p / 2 ^ n) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have hdiv_bound : p / 2 ^ n < 4 := by
    apply (Nat.div_lt_iff_lt_mul hpow_pos).2
    nlinarith [hp]
  change p / 2 ^ n % 2 = 0 at hzero
  change p / 2 ^ (n + 1) % 2 = 0 at hzero_succ
  rw [hdiv] at hzero_succ
  have hdiv_zero : p / 2 ^ n = 0 := by
    have hmod1 :
        2 * (p / 2 ^ n / 2) + p / 2 ^ n % 2 = p / 2 ^ n :=
      Nat.div_add_mod (p / 2 ^ n) 2
    have hmod2 :
        2 * (p / 2 ^ n / 2 / 2) + p / 2 ^ n / 2 % 2 =
          p / 2 ^ n / 2 :=
      Nat.div_add_mod (p / 2 ^ n / 2) 2
    omega
  apply Nat.lt_of_not_ge
  intro hp_ge
  have hpositive : 0 < p / 2 ^ n := Nat.div_pos hp_ge hpow_pos
  omega

theorem OMA.solution : type_of% @OMA.S_mo_217654.main := by
  intro n hn
  let N : ℕ := 2 ^ (n + 2)
  let k : ℕ := Nat.log 3 (N - 1)
  change 0 < k ∧ 3 ^ k < N ∧
    ((Finset.range N).filter (fun p => Nat.Prime p ∧ digit 2 n p = 0 ∧
      digit 2 (n + 1) p = 0 ∧ digit 3 k p = 1)).card = 0
  have ha : 2 ≤ 2 ^ n := by
    cases n with
    | zero => omega
    | succ m =>
      rw [pow_succ]
      have hm : 0 < 2 ^ m := pow_pos (by norm_num) m
      nlinarith
  have hN : N = 4 * 2 ^ n := by
    change 2 ^ (n + 2) = 4 * 2 ^ n
    rw [pow_add]
    ring
  have hNminus : 3 ≤ N - 1 := by
    rw [hN]
    omega
  have hNminus_ne : N - 1 ≠ 0 := by
    omega
  have hkpos : 0 < k := by
    exact Nat.log_pos (by norm_num) hNminus
  have hkN : 3 ^ k < N := by
    have hlow : 3 ^ k ≤ N - 1 := by
      exact Nat.pow_log_le_self 3 hNminus_ne
    omega
  have hupp : N - 1 < 3 ^ (k + 1) := by
    exact Nat.lt_pow_succ_log_self (by norm_num) (N - 1)
  have hab : 2 ^ n < 3 ^ k := by
    rw [pow_succ, hN] at hupp
    omega
  refine ⟨hkpos, hkN, ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hcond
  have hpN : p < N := Finset.mem_range.mp hp
  have hp_binary : p < 2 ^ n := by
    apply binary_bound
    · exact hpN
    · exact hcond.2.1
    · exact hcond.2.2.1
  have hp3 : p < 3 ^ k := hp_binary.trans hab
  have hzero : digit 3 k p = 0 := by
    simp only [digit, Nat.div_eq_of_lt hp3, Nat.zero_mod]
  have hone : digit 3 k p = 1 := hcond.2.2.2
  omega
