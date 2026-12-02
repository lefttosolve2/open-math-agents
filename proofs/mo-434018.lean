import OMAStatements.S_mo_434018
import Mathlib

open ArithmeticFunction

theorem OMA.one434018 (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
  simp only [ArithmeticFunction.one_apply]
  rw [Finset.sum_ite_eq']
  simp [hN]

theorem OMA.first434018 (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (moebius : ArithmeticFunction ℤ) N
  rw [ArithmeticFunction.moebius_mul_coe_zeta, OMA.one434018 N hN] at h
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI]
  exact h.symm

theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  refine ⟨OMA.first434018 N hN, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ) := ⟨_, rfl⟩
  rw [← hS]
  -- N * S = 1 + E
  have hsplit : (N : ℝ) * S = 1 + ∑ n ∈ Finset.Icc 1 N,
      ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ)) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) (OMA.first434018 N hN)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
      exact h
    rw [← h1, hS, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hdm : (N : ℝ) = (n : ℝ) * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N n).symm
    rw [hdm]
    first | (field_simp; ring) | field_simp
  have hE : |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ))|
      ≤ (N : ℝ) - 1 := by
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        |((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ))| ≤ (if n = 1 then (0 : ℝ) else 1) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      by_cases h1 : n = 1
      · rw [if_pos h1, h1]
        simp [Nat.mod_one]
      · rw [if_neg h1, abs_mul]
        have hmu : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := n)
          exact_mod_cast this
        have hfr : |((N % n : ℕ) : ℝ) / (n : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (by positivity), div_le_one hnpos]
          exact_mod_cast (Nat.mod_lt N (by omega)).le
        calc |((moebius n : ℤ) : ℝ)| * |((N % n : ℕ) : ℝ) / (n : ℝ)| ≤ 1 * 1 :=
              mul_le_mul hmu hfr (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hsumg : ∑ n ∈ Finset.Icc 1 N, (if n = 1 then (0 : ℝ) else 1) = (N : ℝ) - 1 := by
      have h2 : ∀ n ∈ Finset.Icc 1 N, (if n = 1 then (0 : ℝ) else 1)
          = 1 - (if n = 1 then (1 : ℝ) else 0) := by
        intro n _
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp [hN]
    calc |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ))|
        ≤ ∑ n ∈ Finset.Icc 1 N, |((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (if n = 1 then (0 : ℝ) else 1) := Finset.sum_le_sum hterm
      _ = (N : ℝ) - 1 := hsumg
  have hNS : |(N : ℝ) * S| ≤ N := by
    rw [hsplit]
    calc |1 + ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ))|
        ≤ |(1 : ℝ)| + |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ))| :=
          abs_add_le _ _
      _ ≤ 1 + ((N : ℝ) - 1) := by
          rw [abs_one]
          linarith
      _ = N := by ring
  rw [abs_mul, abs_of_pos hNpos] at hNS
  have : (N : ℝ) * |S| ≤ N * 1 := by linarith
  exact le_of_mul_le_mul_left this hNpos
