import OMAReductions.R_oeis_a091666_R1

open Filter

namespace A091

lemma sq_le_pow (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have e : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    rw [pow_succ 2]
    omega

lemma count_ge (n : ℕ) (h : 4 ≤ n) : n ≤ Nat.count Nat.Prime (2 * n ^ 2 + 1) := by
  by_contra hc
  rw [not_le] at hc
  set m := n ^ 2 with hm
  have hm4 : 4 ≤ m := by nlinarith
  have h1 := Nat.four_pow_lt_mul_centralBinom m hm4
  set S := (Finset.range (2 * m + 1)).filter Nat.Prime with hS
  have hcard : S.card ≤ n := by
    rw [hS, ← Nat.count_eq_card_filter_range]
    omega
  have h2 : m.centralBinom ≤ (2 * m) ^ n := by
    have e : (∏ p ∈ Finset.range (2 * m + 1), p ^ m.centralBinom.factorization p) = m.centralBinom :=
      Nat.prod_pow_factorization_centralBinom m
    have e2 : (∏ p ∈ S, p ^ m.centralBinom.factorization p) =
        ∏ p ∈ Finset.range (2 * m + 1), p ^ m.centralBinom.factorization p := by
      rw [hS]
      refine Finset.prod_filter_of_ne (fun p _ hp => ?_)
      by_contra hnp
      apply hp
      rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
    rw [← e, ← e2]
    calc (∏ p ∈ S, p ^ m.centralBinom.factorization p) ≤ ∏ _p ∈ S, 2 * m := by
          refine Finset.prod_le_prod' (fun p _ => ?_)
          exact Nat.pow_factorization_choose_le (by omega)
      _ = (2 * m) ^ S.card := by rw [Finset.prod_const]
      _ ≤ (2 * m) ^ n := Nat.pow_le_pow_right (by omega) hcard
  have h3 : m * (2 * m) ^ n ≤ 4 ^ m := by
    have a : m ^ (n + 1) ≤ 2 ^ (n * (n + 1)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (sq_le_pow n h) _
    have b : m * (2 * m) ^ n = 2 ^ n * m ^ (n + 1) := by
      rw [mul_pow, pow_succ]
      ring
    have c : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
      rw [pow_mul]
      norm_num
    rw [b, c]
    calc 2 ^ n * m ^ (n + 1) ≤ 2 ^ n * 2 ^ (n * (n + 1)) := Nat.mul_le_mul_left _ a
      _ = 2 ^ (n + n * (n + 1)) := by rw [pow_add]
      _ ≤ 2 ^ (2 * m) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          rw [hm]
          nlinarith
  have h4 := Nat.mul_le_mul_left m h2
  omega

end A091

theorem OMA.solution : OMA.R_oeis_a091666_R1.H2 := by
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hc := A091.count_ge n hn
  have hlt : Nat.nth Nat.Prime (n - 1) < 2 * n ^ 2 + 1 :=
    Nat.nth_lt_of_lt_count (by omega)
  have hle : OMA.S_oeis_a091666.primeAt n ≤ 2 * n ^ 2 := by
    unfold OMA.S_oeis_a091666.primeAt
    omega
  have hpos : 0 < OMA.S_oeis_a091666.primeAt n := by
    unfold OMA.S_oeis_a091666.primeAt
    have := Nat.add_two_le_nth_prime (n - 1)
    omega
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.log (OMA.S_oeis_a091666.primeAt n) ≤ Real.log (2 * (n : ℝ) ^ 2) := by
    refine Real.log_le_log (by exact_mod_cast hpos) ?_
    exact_mod_cast hle
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
  push_cast at h1
  linarith
