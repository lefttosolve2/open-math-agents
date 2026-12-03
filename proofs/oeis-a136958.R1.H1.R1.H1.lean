import OMAReductions.R_oeis_a136958_R1_H1_R1
import Mathlib

private lemma mod_ten_mem_digits (n : ℕ) (hn : 0 < n) : n % 10 ∈ Nat.digits 10 n := by
  rw [Nat.digits_def' (by norm_num : 1 < 10) hn]
  exact List.mem_cons_self

private lemma div_pow_mod_mem_digits (n j : ℕ) (h : 10 ^ j ≤ n) :
    (n / 10 ^ j) % 10 ∈ Nat.digits 10 n := by
  induction j generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one]
    exact mod_ten_mem_digits n (by omega)
  | succ m ih =>
    have hn : 0 < n := lt_of_lt_of_le (by positivity) h
    rw [Nat.digits_def' (by norm_num : 1 < 10) hn]
    refine List.mem_cons_of_mem _ ?_
    have hdiv : 10 ^ m ≤ n / 10 := by
      rw [pow_succ'] at h
      omega
    have heq : n / 10 / 10 ^ m = n / 10 ^ (m + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [← heq]
    exact ih (n / 10) hdiv

theorem OMA.solution : OMA.R_oeis_a136958_R1_H1_R1.H1 := by
  intro k hk h88
  rcases hk with ⟨hk1, hk2⟩
  have h1000 : k % 1000 = 88 := by
    by_cases hlt : k < 100
    · omega
    · have hd2_mem : (k / 100) % 10 ∈ Nat.digits 10 k :=
        div_pow_mod_mem_digits k 2 (by omega)
      have hd2_opt := hk1 ((k / 100) % 10) hd2_mem
      have hsq_ge : 10 ^ 2 ≤ k ^ 2 := by nlinarith
      have hsq2_mem : (k ^ 2 / 100) % 10 ∈ Nat.digits 10 (k ^ 2) :=
        div_pow_mod_mem_digits (k ^ 2) 2 hsq_ge
      have hsq2_opt := hk2 ((k ^ 2 / 100) % 10) hsq2_mem
      rcases hd2_opt with hd0 | hd4 | hd7 | hd8
      · omega
      · have hmod1000 : k % 1000 = 488 := by omega
        have hsq_mod : (k ^ 2) % 1000 = (488 ^ 2) % 1000 := by
          calc (k ^ 2) % 1000 = ((k % 1000) ^ 2) % 1000 := Nat.pow_mod k 2 1000
          _ = (488 ^ 2) % 1000 := by rw [hmod1000]
        have hdig : (k ^ 2 / 100) % 10 = 1 := by omega
        rw [hdig] at hsq2_opt
        omega
      · have hmod1000 : k % 1000 = 788 := by omega
        have hsq_mod : (k ^ 2) % 1000 = (788 ^ 2) % 1000 := by
          calc (k ^ 2) % 1000 = ((k % 1000) ^ 2) % 1000 := Nat.pow_mod k 2 1000
          _ = (788 ^ 2) % 1000 := by rw [hmod1000]
        have hdig : (k ^ 2 / 100) % 10 = 9 := by omega
        rw [hdig] at hsq2_opt
        omega
      · have hmod1000 : k % 1000 = 888 := by omega
        have hsq_mod : (k ^ 2) % 1000 = (888 ^ 2) % 1000 := by
          calc (k ^ 2) % 1000 = ((k % 1000) ^ 2) % 1000 := Nat.pow_mod k 2 1000
          _ = (888 ^ 2) % 1000 := by rw [hmod1000]
        have hdig : (k ^ 2 / 100) % 10 = 5 := by omega
        rw [hdig] at hsq2_opt
        omega
  by_cases hlt3 : k < 1000
  · omega
  · have hd3_mem : (k / 1000) % 10 ∈ Nat.digits 10 k :=
      div_pow_mod_mem_digits k 3 (by omega)
    have hd3_opt := hk1 ((k / 1000) % 10) hd3_mem
    have hsq_ge3 : 10 ^ 3 ≤ k ^ 2 := by nlinarith
    have hsq3_mem : (k ^ 2 / 1000) % 10 ∈ Nat.digits 10 (k ^ 2) :=
      div_pow_mod_mem_digits (k ^ 2) 3 hsq_ge3
    have hsq3_opt := hk2 ((k ^ 2 / 1000) % 10) hsq3_mem
    rcases hd3_opt with hd0 | hd4 | hd7 | hd8
    · omega
    · have hmod10000 : k % 10000 = 4088 := by omega
      have hsq_mod : (k ^ 2) % 10000 = (4088 ^ 2) % 10000 := by
        calc (k ^ 2) % 10000 = ((k % 10000) ^ 2) % 10000 := Nat.pow_mod k 2 10000
        _ = (4088 ^ 2) % 10000 := by rw [hmod10000]
      have hdig : (k ^ 2 / 1000) % 10 = 1 := by omega
      rw [hdig] at hsq3_opt
      omega
    · have hmod10000 : k % 10000 = 7088 := by omega
      have hsq_mod : (k ^ 2) % 10000 = (7088 ^ 2) % 10000 := by
        calc (k ^ 2) % 10000 = ((k % 10000) ^ 2) % 10000 := Nat.pow_mod k 2 10000
        _ = (7088 ^ 2) % 10000 := by rw [hmod10000]
      have hdig : (k ^ 2 / 1000) % 10 = 9 := by omega
      rw [hdig] at hsq3_opt
      omega
    · have hmod10000 : k % 10000 = 8088 := by omega
      have hsq_mod : (k ^ 2) % 10000 = (8088 ^ 2) % 10000 := by
        calc (k ^ 2) % 10000 = ((k % 10000) ^ 2) % 10000 := Nat.pow_mod k 2 10000
        _ = (8088 ^ 2) % 10000 := by rw [hmod10000]
      have hdig : (k ^ 2 / 1000) % 10 = 5 := by omega
      rw [hdig] at hsq3_opt
      omega
