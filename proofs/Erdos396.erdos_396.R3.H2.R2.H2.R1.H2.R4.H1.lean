import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H1
-- Credit: @Lexovian

private lemma carry_term_eq (n m : ℕ) (hm : 0 < m) :
    (2 * n) / m - 2 * (n / m) = if m ≤ 2 * (n % m) then 1 else 0 := by
  set q := n / m
  set r := n % m
  have hn : m * q + r = n := Nat.div_add_mod n m
  have hr : r < m := Nat.mod_lt n hm
  split_ifs with hcarry
  · set s := 2 * r - m
    have hs_add : s + m = 2 * r := by omega
    have hs_lt : s < m := by omega
    have h2n : 2 * n = s + m * (2 * q + 1) := by
      calc 2 * n = 2 * (m * q + r) := by rw [hn]
        _ = 2 * r + m * (2 * q) := by ring
        _ = (s + m) + m * (2 * q) := by rw [hs_add]
        _ = s + m * (2 * q + 1) := by ring
    have hdiv2 : (2 * n) / m = 2 * q + 1 := by
      rw [h2n, Nat.add_mul_div_left s (2 * q + 1) hm, Nat.div_eq_of_lt hs_lt, zero_add]
    omega
  · have h2r_lt : 2 * r < m := by omega
    have h2n : 2 * n = 2 * r + m * (2 * q) := by
      calc 2 * n = 2 * (m * q + r) := by rw [hn]
        _ = 2 * r + m * (2 * q) := by ring
    have hdiv2 : (2 * n) / m = 2 * q := by
      rw [h2n, Nat.add_mul_div_left (2 * r) (2 * q) hm, Nat.div_eq_of_lt h2r_lt, zero_add]
    omega

private lemma card_filter_eq_sum_ite (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (S.filter P).card = ∑ j ∈ S, (if P j then 1 else 0) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.filter_insert, Finset.sum_insert ha, ← ih]
    split_ifs with hP
    · have hna : a ∉ s.filter P := by simp [ha]
      simp [hna]
      omega
    · omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4.H1 := by
  intro n p hp
  let S := Finset.Icc 1 (Nat.log p (2 * n))
  have hterm : ∀ j ∈ S, (2 * n) / p ^ j - 2 * (n / p ^ j) =
      if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
    intro j _
    exact carry_term_eq n (p ^ j) (pow_pos hp.pos j)
  change (S.filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card =
    ∑ j ∈ S, ((2 * n) / p ^ j - 2 * (n / p ^ j))
  rw [Finset.sum_congr rfl hterm, ← card_filter_eq_sum_ite]
