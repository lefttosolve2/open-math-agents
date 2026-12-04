import OMAStatements.S_mo_434018
import Mathlib

namespace OMA.X_mo_434018

open ArithmeticFunction Finset

private theorem floorSum (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, moebius n * ((N / n : ℕ) : ℤ) = 1 := by
  have hI : Icc 1 N = Ioc 0 N := by
    ext d
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hI, ← sum_Ioc_mul_zeta_eq_sum, moebius_mul_coe_zeta]
  simp [ArithmeticFunction.one_apply, hN]

end OMA.X_mo_434018

open ArithmeticFunction Finset OMA.X_mo_434018

theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  refine ⟨floorSum N hN, ?_⟩
  have hcast : ∑ n ∈ Icc 1 N, (moebius n : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
    have hv := congrArg (fun z : ℤ => (z : ℝ)) (floorSum N hN)
    push_cast at hv
    exact hv
  have hfrac (n : ℕ) (hn : 0 < n) :
      (N : ℝ) * ((moebius n : ℝ) / n) =
        (moebius n : ℝ) * ((N / n : ℕ) : ℝ) + (moebius n : ℝ) * ((N % n : ℕ) : ℝ) / n := by
    have hs : ((N % n : ℕ) : ℝ) + (n : ℝ) * ((N / n : ℕ) : ℝ) = N := by
      exact_mod_cast Nat.mod_add_div N n
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination -(moebius n : ℝ) * hs
  have hmul : (N : ℝ) * (∑ n ∈ Icc 1 N, (moebius n : ℝ) / n) =
      1 + ∑ n ∈ Icc 1 N, (moebius n : ℝ) * ((N % n : ℕ) : ℝ) / n := by
    rw [mul_sum, ← hcast, ← sum_add_distrib]
    exact sum_congr rfl fun n hn => hfrac n (by have := (mem_Icc.mp hn).1; omega)
  have hbound : ∑ n ∈ Icc 1 N, |(moebius n : ℝ) * ((N % n : ℕ) : ℝ) / n| ≤
      ∑ n ∈ Icc 1 N, if n ≠ 1 then (1 : ℝ) else 0 := by
    apply sum_le_sum
    intro n hn
    split_ifs with heq
    · have hp : 0 < n := by have := (mem_Icc.mp hn).1; omega
      have hn' : (0 : ℝ) < n := by exact_mod_cast hp
      have hm : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
      have hrem : ((N % n : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.mod_lt N hp).le
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (N % n)), abs_of_pos hn', div_le_one hn']
      exact (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans (by simpa using hrem)
    · have he : n = 1 := by simpa using heq
      simp [he, Nat.mod_one]
  have hc : (∑ n ∈ Icc 1 N, if n ≠ 1 then (1 : ℝ) else 0) = (N : ℝ) - 1 := by
    have heq : (Icc 1 N).filter (fun n => n ≠ 1) = Icc 2 N := by
      ext n
      simp only [mem_filter, mem_Icc]
      omega
    rw [← sum_filter]
    simp [heq, Nat.card_Icc, Nat.cast_sub hN]
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [mul_one]
  calc
    _ = |1 + ∑ n ∈ Icc 1 N, (moebius n : ℝ) * ((N % n : ℕ) : ℝ) / n| := by
      rw [← hmul, abs_mul, abs_of_pos hpos]
    _ ≤ 1 + |∑ n ∈ Icc 1 N, (moebius n : ℝ) * ((N % n : ℕ) : ℝ) / n| := by
      simpa using (abs_add_le (1 : ℝ) (∑ n ∈ Icc 1 N, (moebius n : ℝ) * ((N % n : ℕ) : ℝ) / n))
    _ ≤ 1 + ∑ n ∈ Icc 1 N, if n ≠ 1 then (1 : ℝ) else 0 := by
      gcongr
      exact (abs_sum_le_sum_abs _ _).trans hbound
    _ = N := by rw [hc]; ring
