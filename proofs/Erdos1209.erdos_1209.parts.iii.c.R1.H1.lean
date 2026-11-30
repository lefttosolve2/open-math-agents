import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_c_R1
import Mathlib

-- Step Erdos1209.erdos_1209.parts.iii.c.R1.H1: hypothesis H1 of reduction Erdos1209.erdos_1209.parts.iii.c.R1
-- Credit: @shenxicao
-- For k >= 2, 2^(2^k) is 0 mod 2, 1 mod 3 and 1 mod 5, so with n odd, n % 3 != 2, n % 5 != 4 the number
-- m = n + 2^(2^k) has no prime factor 2, 3 or 5. If m were composite its least prime factor q would
-- satisfy q^2 <= m, contradicting the hypothesis for q >= 7. Arbitrarily large such k give infinitely many.

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1.H1 := by
  rintro ⟨n, h2, h3, h5, hK⟩
  refine ⟨n, Set.infinite_of_forall_exists_gt fun a => ?_⟩
  obtain ⟨k, hk, hp⟩ := hK (a + 1)
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hka : a + 1 ≤ k := le_trans (le_max_left _ _) hk
  refine ⟨k, ?_, by omega⟩
  show (n + 2 ^ (2 ^ k)).Prime
  have hX2 : 2 ^ (2 ^ k) % 2 = 0 := by
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by positivity))
  have hX3 : 2 ^ (2 ^ k) % 3 = 1 := by
    have : 2 ^ (2 ^ k) = 4 ^ (2 ^ (k - 1)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
      congr 2; omega
    rw [this, Nat.pow_mod]; norm_num
  have hX5 : 2 ^ (2 ^ k) % 5 = 1 := by
    have : 2 ^ (2 ^ k) = 16 ^ (2 ^ (k - 2)) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_add]
      congr 2; omega
    rw [this, Nat.pow_mod]; norm_num
  have hXge : 16 ≤ 2 ^ (2 ^ k) := by
    calc 16 = 2 ^ (2 ^ 2) := by norm_num
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk2)
  set m := n + 2 ^ (2 ^ k) with hm
  by_contra hnp
  have hm1 : m ≠ 1 := by omega
  have hq := Nat.minFac_prime hm1
  have hqd := Nat.minFac_dvd m
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  set q := m.minFac
  rcases Nat.lt_or_ge q 7 with hlt | hge
  · interval_cases q
    all_goals first
      | (have := Nat.mod_eq_zero_of_dvd hqd; omega)
      | (norm_num at hq)
  · exact hp q hq hge hsq hqd
