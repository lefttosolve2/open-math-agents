import OMAStatements.S_mo_434018
import Mathlib.Data.Nat.Factorization.Basic

-- Problem: ∑ μ(n) ⌊N/n⌋ = 1 and |∑ μ(n)/n| ≤ 1 (MathOverflow 434018)
-- Upstream: formal-conjectures statements/mo-434018.lean (declaration OMA.S_mo_434018.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- (a) ⌊N/n⌋ counts the multiples of n up to N; swapping the sums leaves ∑_{m ≤ N} ∑_{d ∣ m} μ(d).
-- (b) N ∑ μ(n)/n = 1 + ∑ μ(n) (N mod n)/n, and the last sum has N - 1 nonzero terms of size < 1.

namespace OMA.P434018

open ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem Icc_eq (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem divsum (N m : ℕ) (hm : m ∈ Finset.Ioc 0 N) :
    ∑ n ∈ Finset.Ioc 0 N with n ∣ m, (moebius n : ℤ) = if m = 1 then 1 else 0 := by
  have hm' := Finset.mem_Ioc.1 hm
  have e : {n ∈ Finset.Ioc 0 N | n ∣ m} = m.divisors := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hm'.2⟩, h⟩
  rw [e, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

theorem partA (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
  rw [Icc_eq]
  have step : ∀ n, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) =
      ∑ m ∈ Finset.Ioc 0 N, if n ∣ m then (moebius n : ℤ) else 0 := by
    intro n
    rw [← Nat.Ioc_filter_dvd_card_eq_div, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  simp only [step]
  rw [Finset.sum_comm]
  have : ∀ m ∈ Finset.Ioc 0 N, (∑ n ∈ Finset.Ioc 0 N, if n ∣ m then (moebius n : ℤ) else 0) =
      if m = 1 then 1 else 0 := by
    intro m hm
    rw [← Finset.sum_filter]
    exact divsum N m hm
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  simp only [Finset.mem_Ioc]
  rw [if_pos ⟨by norm_num, hN⟩]

theorem split (N n : ℕ) (hn : 0 < n) :
    (N : ℝ) / n = ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) / n := by
  have h := Nat.div_add_mod N n
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h' : (n : ℝ) * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) = N := by exact_mod_cast h
  rw [div_eq_iff hn', add_mul, div_mul_cancel₀ _ hn']
  linarith [mul_comm ((N / n : ℕ) : ℝ) (n : ℝ)]

theorem term_le (N n : ℕ) (hn : 0 < n) :
    |((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n)| ≤ 1 := by
  rw [abs_mul]
  have h1 : |((moebius n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hr : ((N % n : ℕ) : ℝ) < n := by exact_mod_cast Nat.mod_lt N hn
  have h2 : |((N % n : ℕ) : ℝ) / n| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 hr.le
  calc |((moebius n : ℤ) : ℝ)| * |((N % n : ℕ) : ℝ) / n| ≤ 1 * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem partB (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 := by
  have hA : (∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ)) = 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) (partA N hN)
    push_cast at this
    exact this
  have hmul : (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ) =
      1 + ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * (((N % n : ℕ) : ℝ) / n) := by
    rw [Finset.mul_sum, ← hA, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : 0 < n := (Finset.mem_Icc.1 hn).1
    rw [mul_div_assoc', mul_comm (N : ℝ), mul_div_assoc, split N n hn0]
    ring
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hR : |∑ n ∈ Finset.Icc 1 (M + 1), ((moebius n : ℤ) : ℝ) * ((((M + 1) % n : ℕ) : ℝ) / n)| ≤
      M := by
    rw [Finset.sum_Icc_succ_top (by omega), Nat.mod_self]
    simp only [Nat.cast_zero, zero_div, mul_zero, add_zero]
    calc _ ≤ ∑ n ∈ Finset.Icc 1 M, |((moebius n : ℤ) : ℝ) * ((((M + 1) % n : ℕ) : ℝ) / n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) :=
          Finset.sum_le_sum fun n hn => term_le _ n (Finset.mem_Icc.1 hn).1
      _ = M := by simp
  have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have h3 : |((M + 1 : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 (M + 1), ((moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
      ((M + 1 : ℕ) : ℝ) := by
    rw [hmul]
    calc _ ≤ |(1 : ℝ)| + |∑ n ∈ Finset.Icc 1 (M + 1),
          ((moebius n : ℤ) : ℝ) * ((((M + 1) % n : ℕ) : ℝ) / n)| := abs_add_le _ _
      _ ≤ 1 + M := by rw [abs_one]; linarith
      _ = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [abs_mul, abs_of_pos hpos] at h3
  have := (mul_le_mul_iff_right₀ hpos).1 (by linarith : ((M + 1 : ℕ) : ℝ) * _ ≤ _ * 1)
  exact this

end OMA.P434018

theorem OMA.solution : type_of% @OMA.S_mo_434018.main :=
  fun N hN => ⟨OMA.P434018.partA N hN, OMA.P434018.partB N hN⟩
