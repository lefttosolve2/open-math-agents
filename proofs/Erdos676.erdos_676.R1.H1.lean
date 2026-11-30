import OMAReductions.R_Erdos676_erdos_676_R1
import Mathlib

-- Step Erdos676.erdos_676.R1.H1: hypothesis H1 of reduction Erdos676.erdos_676.R1
-- Credit: @shenxicao
-- Any prime p with p^2 <= n and n % p^2 < p gives n = (n / p^2) * p^2 + n % p^2 with n / p^2 >= 1.
-- For n >= 25: if n % 4 < 2 take p = 2, if n % 9 < 3 take p = 3, if n % 25 < 5 take p = 5;
-- otherwise the hypothesis supplies such a prime p >= 7 once n >= N.

lemma OMA.repr676 (n p : ℕ) (hp : p.Prime) (hle : p ^ 2 ≤ n) (hlt : n % p ^ 2 < p) :
    ∃ a p' b : ℕ, p'.Prime ∧ 1 ≤ a ∧ b < p' ∧ n = a * p' ^ 2 + b := by
  have hpos : 0 < p ^ 2 := pow_pos hp.pos 2
  refine ⟨n / p ^ 2, p, n % p ^ 2, hp, Nat.div_pos hle hpos, hlt, ?_⟩
  have := Nat.div_add_mod n (p ^ 2)
  rw [Nat.mul_comm] at this
  exact this.symm

theorem OMA.solution : OMA.R_Erdos676_erdos_676_R1.H1 := by
  rintro ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N 25, fun n hn => ?_⟩
  have hn25 : 25 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  by_cases h4 : n % 4 < 2
  · exact OMA.repr676 n 2 Nat.prime_two (by norm_num; omega) (by norm_num; omega)
  by_cases h9 : n % 9 < 3
  · exact OMA.repr676 n 3 Nat.prime_three (by norm_num; omega) (by norm_num; omega)
  by_cases h25 : n % 25 < 5
  · exact OMA.repr676 n 5 (by norm_num) (by norm_num; omega) (by norm_num; omega)
  obtain ⟨p, hp, -, hle, hlt⟩ := hN n hnN (by omega) (by omega) (by omega)
  exact OMA.repr676 n p hp hle hlt
