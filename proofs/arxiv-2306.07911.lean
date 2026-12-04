import OMAStatements.S_arxiv_2306_07911

namespace OMA.P_arxiv_2306_07911

open OMA.S_arxiv_2306_07911 Nat

theorem solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  -- Helper identity: (n + 1)! * catalan n = (2 * n - 1)‼ * 2 ^ n for all n ≥ 0!
  -- Wait: check n = 0: 1! * catalan 0 = 1, (0 - 1)‼ * 2^0 = 0‼ * 1 = 1!
  -- Check n = 1: 2! * catalan 1 = 2, 1‼ * 2^1 = 2!
  -- Check n = 2: 3! * catalan 2 = 6 * 2 = 12, 3‼ * 2^2 = 3 * 4 = 12!
  -- Check n = 3: 4! * catalan 3 = 24 * 5 = 120, 5‼ * 2^3 = 15 * 8 = 120!
  have hcat_id : ∀ n : ℕ, (n + 1)! * catalan n = (2 * n - 1)‼ * 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      -- Use catalan (n + 1) * (n + 2) = (2 * (2 * n + 1)) * catalan n!
      have hrec : (n + 2) * catalan (n + 1) = (4 * n + 2) * catalan n := by
        have h1 := catalan_eq_centralBinom_div (n + 1)
        have h2 := catalan_eq_centralBinom_div n
        have hd1 : (n + 2) ∣ centralBinom (n + 1) := Nat.succ_dvd_centralBinom (n + 1)
        have hd2 : (n + 1) ∣ centralBinom n := Nat.succ_dvd_centralBinom n
        have hcb : (n + 1) * centralBinom (n + 1) = (4 * n + 2) * centralBinom n := by
          have := Nat.succ_mul_centralBinom_succ n
          linarith
        have hmul1 : (n + 2) * catalan (n + 1) = centralBinom (n + 1) := by
          rw [h1]; exact Nat.mul_div_cancel' hd1
        have hmul2 : (n + 1) * catalan n = centralBinom n := by
          rw [h2]; exact Nat.mul_div_cancel' hd2
        have h3 : (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * ((4 * n + 2) * catalan n) := by
          rw [hmul1, hcb, ← hmul2]; ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h3
      have hstep : (n + 2)! * catalan (n + 1) = (4 * n + 2) * ((n + 1)! * catalan n) := by
        rw [Nat.factorial_succ (n + 1)]
        calc (n + 2) * (n + 1)! * catalan (n + 1)
            = (n + 1)! * ((n + 2) * catalan (n + 1)) := by ring
          _ = (n + 1)! * ((4 * n + 2) * catalan n) := by rw [hrec]
          _ = (4 * n + 2) * ((n + 1)! * catalan n) := by ring
      rw [hstep, ih]
      cases n with
      | zero => simp [Nat.doubleFactorial]
      | succ m =>
        have h1 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
        rw [h1, Nat.doubleFactorial_add_two, pow_succ]
        have h2 : 2 * (m + 1) - 1 + 2 = 2 * m + 3 := by omega
        rw [h2]
        ring
  intro k m hkm
  unfold attachmentCount
  split_ifs with hk0
  · subst hk0
    have hm_pos : 0 < m := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, mul_zero, zero_add, Nat.factorial_zero,
      Nat.zero_sub, catalan_zero, mul_one, Nat.div_one]
    have h1 : 2 * (r + 1) - 3 = 2 * r - 1 := by omega
    rw [h1, hcat_id r]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    -- Denominator is (2*k)! * catalan (2*k - 1) = (4*k - 3)‼ * 2^(2*k - 1) > 0!
    have hden : (2 * k)! * catalan (2 * k - 1) = (4 * k - 3)‼ * 2 ^ (2 * k - 1) := by
      have h1 : 2 * k = (2 * k - 1) + 1 := by omega
      have h2 : 2 * (2 * k - 1) - 1 = 4 * k - 3 := by omega
      rw [← h2]
      conv_lhs => rw [h1]
      exact hcat_id (2 * k - 1)
    have hden_pos : 0 < (2 * k)! * catalan (2 * k - 1) := by
      rw [hden]
      exact mul_pos (Nat.doubleFactorial_pos _) (pow_pos (by decide) _)
    -- Prove numerator = attachmentCount k m * denominator by induction on m!
    have hnum : (4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1) =
        (∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)) * ((4 * k - 3)‼ * 2 ^ (2 * k - 1)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ]
        have h1 : 4 * k + 2 * (m + 1) - 3 = (4 * k + 2 * m - 3) + 2 := by omega
        have h2 : 2 * k + (m + 1) - 1 = (2 * k + m - 1) + 1 := by omega
        have h3 : (4 * k + 2 * m - 3) + 2 = 4 * k - 1 + 2 * m := by omega
        rw [h1, Nat.doubleFactorial_add_two, h3, h2, pow_succ]
        calc (4 * k - 1 + 2 * m) * (4 * k + 2 * m - 3)‼ * (2 ^ (2 * k + m - 1) * 2)
            = 2 * (4 * k - 1 + 2 * m) * ((4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1)) := by ring
          _ = 2 * (4 * k - 1 + 2 * m) *
              ((∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)) * ((4 * k - 3)‼ * 2 ^ (2 * k - 1))) := by
              rw [ih (by omega)]
          _ = (∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)) * (2 * (4 * k - 1 + 2 * m)) *
              ((4 * k - 3)‼ * 2 ^ (2 * k - 1)) := by ring
    have hden_pos' : 0 < (4 * k - 3)‼ * 2 ^ (2 * k - 1) :=
      mul_pos (Nat.doubleFactorial_pos _) (pow_pos (by decide) _)
    rw [hden, hnum, Nat.mul_div_cancel _ hden_pos']

end OMA.P_arxiv_2306_07911

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main :=
  OMA.P_arxiv_2306_07911.solution
