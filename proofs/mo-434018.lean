import OMAStatements.S_mo_434018
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Basic

open Finset ArithmeticFunction

private lemma weighted (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Icc 1 N, moebius d * (↑(N / d) : ℤ) = 1 := by
  classical
  have count (d : ℕ) : moebius d * (↑(N / d) : ℤ) =
      ∑ j ∈ range N, if d ∣ j+1 then moebius d else 0 := by
    rw [← Nat.card_multiples, ← Finset.sum_filter]
    simp [mul_comm]
  simp_rw [count]
  rw [Finset.sum_comm]
  have inner (j : ℕ) (hj : j ∈ range N) :
      (∑ d ∈ Icc 1 N, if d ∣ j+1 then moebius d else 0) =
        if j = 0 then 1 else 0 := by
    rw [← Finset.sum_filter]
    have eqs : (Icc 1 N).filter (fun d => d ∣ j+1) = (j+1).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2, by omega⟩
      · rintro ⟨hd, _⟩
        have := Nat.le_of_dvd (Nat.succ_pos j) hd
        have := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos j)
        have := Finset.mem_range.mp hj
        exact ⟨⟨by omega, by omega⟩, hd⟩
    rw [eqs, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    simp
  rw [Finset.sum_congr rfl inner]
  simp [show 0 < N by omega]

theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  refine ⟨weighted N hN, ?_⟩
  classical
  let err (d : ℕ) : ℝ := (moebius d : ℝ) * ((N % d : ℕ) : ℝ) / d
  have hsum : ∑ d ∈ Icc 1 N, (moebius d : ℝ) * (↑(N / d) : ℝ) = 1 := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] using congrArg (fun z : ℤ => (z : ℝ)) (weighted N hN)
  have decomp : (∑ d ∈ Icc 1 N, (moebius d : ℝ) / d) * N =
      1 + ∑ d ∈ Icc 1 N, err d := by
    rw [← hsum, ← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hdiv : (↑(N % d) : ℝ) + d * (↑(N / d) : ℝ) = N := by
      exact_mod_cast Nat.mod_add_div N d
    dsimp [err, Nat.mod_one]
    field_simp
    linear_combination (moebius d : ℝ) * hdiv.symm
  have bound (d : ℕ) (hd : d ∈ Icc 1 N) :
      |err d| ≤ if d = 1 then (0 : ℝ) else 1 := by
    split_ifs with h
    · subst d
      simp [err, Nat.mod_one]
    · have hp := (Finset.mem_Icc.mp hd).1
      have hpos : 0 < (d : ℝ) := by exact_mod_cast hp
      have hmu : |(moebius d : ℝ)| ≤ 1 := by
        have hm : |moebius d| ≤ 1 := by rw [abs_moebius]; split <;> decide
        exact_mod_cast hm
      have hr : (↑(N % d) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hp).le
      dsimp only [err]
      rw [abs_div, abs_mul, abs_of_nonneg (show 0 ≤ ((N % d : ℕ) : ℝ) from Nat.cast_nonneg _), abs_of_pos hpos]
      apply (div_le_iff₀ hpos).2
      simpa using (mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg (N % d))).trans (by simpa using hr)
  have budget : (∑ d ∈ Icc 1 N, if d = 1 then (0 : ℝ) else 1) = (N : ℝ) - 1 := by
    have term (d : ℕ) : (if d = 1 then (0 : ℝ) else 1) = 1 - (if d = 1 then 1 else 0) := by
      split <;> norm_num
    simp_rw [term]
    simp [Finset.sum_sub_distrib, hN]
  have hb := (Finset.abs_sum_le_sum_abs err (Icc 1 N)).trans (Finset.sum_le_sum bound)
  rw [budget] at hb
  have hh := abs_add_le (1 : ℝ) (∑ d ∈ Icc 1 N, err d)
  rw [← decomp, abs_mul, abs_of_nonneg (show 0 ≤ (N : ℝ) from Nat.cast_nonneg N), abs_one] at hh
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  exact (le_of_mul_le_mul_right (show |∑ d ∈ Icc 1 N, (moebius d : ℝ) / d| * N ≤ 1 * N by linarith) hpos)
