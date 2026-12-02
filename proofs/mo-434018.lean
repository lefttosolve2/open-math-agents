import OMAStatements.S_mo_434018
import Mathlib

namespace MO434018

open ArithmeticFunction

theorem partA (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have h1 : ∑ n ∈ Finset.Icc 1 (N + 1), (moebius n : ℤ) * (((N + 1) / n : ℕ) : ℤ)
        = ∑ n ∈ Finset.Icc 1 (N + 1), (moebius n : ℤ) * ((N / n : ℕ) : ℤ)
          + ∑ n ∈ Finset.Icc 1 (N + 1), (if n ∣ N + 1 then (moebius n : ℤ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    have h2 : ∑ n ∈ Finset.Icc 1 (N + 1), (if n ∣ N + 1 then (moebius n : ℤ) else 0) = 0 := by
      rw [← Finset.sum_filter]
      have hset : (Finset.Icc 1 (N + 1)).filter (fun n => n ∣ N + 1) = (N + 1).divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, h3⟩
          exact ⟨h3, by omega⟩
        · rintro ⟨h3, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos h3 (by omega), Nat.le_of_dvd (by omega) h3⟩, h3⟩
      rw [hset, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne (by omega)]
    rw [h1, h2, add_zero, Finset.sum_Icc_succ_top (by omega), ih,
      Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp

theorem partB (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hA : (∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ)) = 1 := by
    have h' : ((∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) : ℤ) : ℝ)
        = ((1 : ℤ) : ℝ) := by rw [partA N hN]
    push_cast at h'
    exact h'
  have hE : (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ) - 1
      = ∑ n ∈ Finset.Icc 1 N,
          ((moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) := by
    rw [← hA, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hbound : |∑ n ∈ Finset.Icc 1 N,
      ((moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤ (N : ℝ) - 1 := by
    calc |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Icc 1 N,
            |((moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((1 : ℝ) - (if n = 1 then 1 else 0)) := by
          apply Finset.sum_le_sum
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
          have hf0 : 0 ≤ (N : ℝ) / n - ((N / n : ℕ) : ℝ) := sub_nonneg.mpr Nat.cast_div_le
          have hf1 : (N : ℝ) / n - ((N / n : ℕ) : ℝ) ≤ 1 := by
            have h3 := Nat.lt_mul_div_succ N (by omega : 0 < n)
            have h4 : (N : ℝ) < n * (((N / n : ℕ) : ℝ) + 1) := by exact_mod_cast h3
            have h5 : (N : ℝ) / n < ((N / n : ℕ) : ℝ) + 1 := by
              rw [div_lt_iff₀ hnpos]
              linarith
            linarith
          have hmu : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
            have h6 := abs_moebius_le_one (n := n)
            have h7 : ((|moebius n| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h6
            rwa [Int.cast_abs] at h7
          rw [abs_mul, abs_of_nonneg hf0]
          by_cases h1 : n = 1
          · rw [if_pos h1, h1]
            simp
          · rw [if_neg h1, sub_zero]
            calc |((moebius n : ℤ) : ℝ)| * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) ≤ 1 * 1 :=
                  mul_le_mul hmu hf1 hf0 zero_le_one
              _ = 1 := one_mul 1
      _ = (N : ℝ) - 1 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Finset.sum_ite_eq',
            if_pos (Finset.mem_Icc.mpr ⟨le_refl 1, hN⟩)]
          simp
  rw [← hE] at hbound
  have h8 := abs_le.mp hbound
  have h9 : (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ)) ≤ N * 1 := by
    linarith [h8.2]
  have h10 : (N : ℝ) * (-1) ≤ N * (∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ)) := by
    linarith [h8.1]
  exact abs_le.mpr ⟨le_of_mul_le_mul_left h10 hNpos, le_of_mul_le_mul_left h9 hNpos⟩

end MO434018

theorem OMA.solution : type_of% @OMA.S_mo_434018.main := fun N hN => ⟨MO434018.partA N hN, MO434018.partB N hN⟩
