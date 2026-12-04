import OMAStatements.S_mo_434018
import Mathlib

/-- The divisor sum of the Moebius function is the indicator of `1`. -/
theorem OMA.aux_divsum (m : ℕ) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

/-- Part (a): `∑_{n ≤ N} μ(n) ⌊N/n⌋ = 1`, by induction on `N`. -/
theorem OMA.aux_A (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hstep : ∀ n ∈ Finset.Icc 1 (N + 1),
        (ArithmeticFunction.moebius n : ℤ) * (((N + 1) / n : ℕ) : ℤ)
          = (ArithmeticFunction.moebius n : ℤ) * ((N / n : ℕ) : ℤ)
            + (if n ∣ N + 1 then (ArithmeticFunction.moebius n : ℤ) else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> simp [mul_add]
    have hfil : (Finset.Icc 1 (N + 1)).filter (fun n => n ∣ N + 1) = (N + 1).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩
        exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, h⟩
    have h1 : ∑ n ∈ Finset.Icc 1 (N + 1),
        (ArithmeticFunction.moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.div_eq_of_lt (Nat.lt_succ_self N)]
      simp
    have h2 : ∑ n ∈ Finset.Icc 1 (N + 1),
        (if n ∣ N + 1 then (ArithmeticFunction.moebius n : ℤ) else 0) = 0 := by
      rw [← Finset.sum_filter, hfil, OMA.aux_divsum]
      simp
      omega
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, h1, h2]
    simp

/-- The fractional defect `N/n - ⌊N/n⌋` lies in `[0, 1]` and vanishes for `n = 1`. -/
theorem OMA.aux_frac (N n : ℕ) (hn : 1 ≤ n) :
    0 ≤ (N : ℝ) / n - ((N / n : ℕ) : ℝ) ∧
      (N : ℝ) / n - ((N / n : ℕ) : ℝ) ≤ 1 - (if n = 1 then (1 : ℝ) else 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (N : ℝ) = n * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod N n).symm
  have h2 : (N : ℝ) / n - ((N / n : ℕ) : ℝ) = ((N % n : ℕ) : ℝ) / n := by
    rw [eq_div_iff hn'.ne', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linear_combination h1
  rw [h2]
  constructor
  · positivity
  · split_ifs with h
    · subst h
      simp [Nat.mod_one]
    · rw [sub_zero, div_le_one hn']
      exact_mod_cast (Nat.mod_lt N hn).le

/-- Part (b) from part (a). -/
theorem OMA.aux_B (N : ℕ) (hN : 1 ≤ N)
    (hA : ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1) :
    |∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hA' : ∑ n ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hA
    push_cast at h
    exact h
  have hdiff : (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) - 1
      = ∑ n ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, ← hA', ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hbound : |(N : ℝ) * (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) - 1|
      ≤ (N : ℝ) - 1 := by
    rw [hdiff]
    calc |∑ n ∈ Finset.Icc 1 N,
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Icc 1 N,
            |((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 - (if n = 1 then (1 : ℝ) else 0)) := by
          apply Finset.sum_le_sum
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          obtain ⟨h0, h1⟩ := OMA.aux_frac N n hn1
          have hmu : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
          rw [abs_mul, abs_of_nonneg h0]
          calc |((ArithmeticFunction.moebius n : ℤ) : ℝ)| * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))
              ≤ 1 * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hmu h0
            _ ≤ 1 - (if n = 1 then (1 : ℝ) else 0) := by
                rw [one_mul]
                exact h1
      _ = (N : ℝ) - 1 := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp [hN]
  have h1 := abs_le.mp hbound
  rw [abs_le]
  constructor
  · have h3 : (N : ℝ) * (-1) ≤
        (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) := by
      linarith [h1.1]
    exact le_of_mul_le_mul_left h3 hNpos
  · have h3 : (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))
        ≤ (N : ℝ) * 1 := by
      linarith [h1.2]
    exact le_of_mul_le_mul_left h3 hNpos

theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  have hA := OMA.aux_A N hN
  exact ⟨hA, OMA.aux_B N hN hA⟩
