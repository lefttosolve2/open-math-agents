import OMAStatements.S_mo_434018
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  have hdiv : ∀ m : ℕ, ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) = if m = 1 then 1 else 0 := by
    intro m
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hcount : ∀ n, ((Finset.Icc 1 N).filter (fun m => n ∣ m)).card = N / n := by
    intro n; rw [hI]; exact Nat.Ioc_filter_dvd_card_eq_div N n
  have key : ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
    calc ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℤ) * ((N / n : ℕ) : ℤ)
        = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            if n ∣ m then (ArithmeticFunction.moebius n : ℤ) else 0 := by
          apply Finset.sum_congr rfl; intro n _
          rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul, mul_comm]
      _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            if n ∣ m then (ArithmeticFunction.moebius n : ℤ) else 0 := Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc 1 N, if m = 1 then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl; intro m hm
          rw [Finset.mem_Icc] at hm
          rw [← Finset.sum_filter, ← hdiv m]
          congr 1
          ext d
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨_, _⟩, h3⟩; exact ⟨h3, by omega⟩
          · rintro ⟨h3, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos h3 (by omega), (Nat.le_of_dvd (by omega) h3).trans hm.2⟩, h3⟩
      _ = 1 := by rw [Finset.sum_ite_eq', if_pos (by simp; omega)]
  refine ⟨key, ?_⟩
  have hcast : ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) key
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] at this
    exact this
  have hfrac : ∀ n ∈ Finset.Icc 1 N,
      |((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤
        if n = 1 then 0 else 1 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    split_ifs with h1
    · subst h1; simp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlo : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
      have h' : N < N / n * n + n := Nat.lt_div_mul_add (by omega)
      have h'' : (N : ℝ) < ((N / n : ℕ) : ℝ) * n + n := by exact_mod_cast h'
      have hhi : (N : ℝ) / n < ((N / n : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hn0]; linarith
      have hmu : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      rw [abs_mul]
      calc |((ArithmeticFunction.moebius n : ℤ) : ℝ)| * |(N : ℝ) / n - ((N / n : ℕ) : ℝ)|
          ≤ 1 * 1 := by
            apply mul_le_mul hmu _ (abs_nonneg _) zero_le_one
            rw [abs_le]; constructor <;> linarith
        _ = 1 := one_mul 1
  have hR : |∑ n ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤ (N : ℝ) - 1 := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 N,
          |((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (if n = 1 then (0 : ℝ) else 1) := Finset.sum_le_sum hfrac
      _ = (N : ℝ) - 1 := by
          rw [show (∑ n ∈ Finset.Icc 1 N, (if n = 1 then (0 : ℝ) else 1)) =
              ∑ n ∈ Finset.Icc 1 N, ((1 : ℝ) - if n = 1 then 1 else 0) from
            Finset.sum_congr rfl (fun n _ => by split_ifs <;> norm_num)]
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (by simp; omega), Finset.sum_const,
            Nat.card_Icc, nsmul_eq_mul, mul_one]
          simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsplit : (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) =
      1 + ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, ← hcast, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _; ring
  have hb : |(N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ N := by
    rw [hsplit]
    have := abs_le.mp hR
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hNpos] at hb
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact hb) hNpos
