import OMAStatements.S_mo_434018
import Mathlib

-- (1) floor(N/n) counts the multiples of n up to N; swapping sums gives the sum over m <= N of
-- (mu * zeta) m = [m = 1]. (2) N * sum mu(n)/n = 1 + sum mu(n) * frac(N/n); the n = 1 term of
-- the remainder vanishes and the others are below 1 in absolute value, so |N * S| <= N.

open Finset ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  have part1 : ∑ n ∈ Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
    have hcount : ∀ n ∈ Icc 1 N, ((N / n : ℕ) : ℤ) = ∑ m ∈ Icc 1 N, if n ∣ m then (1 : ℤ) else 0 := by
      intro n _
      have h1 : Icc 1 N = Ioc 0 N := by ext x; simp only [mem_Icc, mem_Ioc]; omega
      rw [sum_boole, h1, Nat.Ioc_filter_dvd_card_eq_div]
    rw [sum_congr rfl (fun n hn => by rw [hcount n hn, mul_sum])]
    rw [sum_comm]
    have hin : ∀ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (moebius n : ℤ) * (if n ∣ m then (1 : ℤ) else 0)
        = if m = 1 then 1 else 0 := by
      intro m hm
      rw [mem_Icc] at hm
      have h2 : ∑ n ∈ Icc 1 N, (moebius n : ℤ) * (if n ∣ m then (1 : ℤ) else 0)
          = ∑ n ∈ m.divisors, (moebius n : ℤ) := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext n
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
        · rintro ⟨h, _⟩
          have := Nat.le_of_dvd (by omega) h
          exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), by omega⟩, h⟩
      rw [h2, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
    rw [sum_congr rfl hin, sum_ite_eq']
    simp [hN]
  refine ⟨part1, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set S : ℝ := ∑ n ∈ Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ) with hS
  have hsplit : ∀ n ∈ Icc 1 N, (N : ℝ) * (((moebius n : ℤ) : ℝ) / (n : ℝ))
      = ((moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) + ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n) := by
    intro n hn
    rw [mem_Icc] at hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h1 : (N : ℝ) = (n : ℝ) * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N n).symm
    field_simp
    rw [h1]; ring
  have hmain : (N : ℝ) * S = 1 + ∑ n ∈ Icc 1 N, ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n) := by
    rw [hS, mul_sum, sum_congr rfl hsplit, sum_add_distrib]
    congr 1
    have := congrArg (fun z : ℤ => (z : ℝ)) part1
    push_cast at this
    exact this
  have hbound : |∑ n ∈ Icc 1 N, ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n)| ≤ (N : ℝ) - 1 := by
    have hterm : ∀ n ∈ Icc 1 N, |((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n)|
        ≤ 1 - (if n = 1 then (1 : ℝ) else 0) := by
      intro n hn
      rw [mem_Icc] at hn
      by_cases h1 : n = 1
      · subst h1; simp [Nat.mod_one]
      · rw [if_neg h1, sub_zero, abs_mul]
        have hmu : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
          have := abs_moebius_le_one (n := n)
          exact_mod_cast this
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hfrac : |((N % n : ℕ) : ℝ) / n| ≤ 1 := by
          rw [abs_of_nonneg (by positivity), div_le_one hn0]
          exact_mod_cast (Nat.mod_lt N (by omega)).le
        calc |((moebius n : ℤ) : ℝ)| * |((N % n : ℕ) : ℝ) / n| ≤ 1 * 1 :=
              mul_le_mul hmu hfrac (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    calc |∑ n ∈ Icc 1 N, ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n)|
        ≤ ∑ n ∈ Icc 1 N, |((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc 1 N, (1 - (if n = 1 then (1 : ℝ) else 0)) := sum_le_sum hterm
      _ = (N : ℝ) - 1 := by
          rw [sum_sub_distrib, sum_const, Nat.card_Icc, sum_ite_eq']
          simp [hN]
  have h3 : |(N : ℝ) * S| ≤ N := by
    rw [hmain]
    calc |1 + ∑ n ∈ Icc 1 N, ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n)|
        ≤ |(1 : ℝ)| + |∑ n ∈ Icc 1 N, ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n)| := abs_add_le _ _
      _ ≤ 1 + ((N : ℝ) - 1) := by rw [abs_one]; linarith
      _ = N := by ring
  rw [abs_mul, abs_of_pos hNpos] at h3
  exact le_of_mul_le_mul_left (by linarith) hNpos
