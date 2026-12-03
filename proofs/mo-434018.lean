import OMAStatements.S_mo_434018
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := rfl
  have part1 : ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
    have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (R := ℤ) ArithmeticFunction.moebius N
    rw [ArithmeticFunction.moebius_mul_coe_zeta] at h
    rw [hIcc, ← h]
    simp only [ArithmeticFunction.one_apply]
    rw [Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_Ioc.2 ⟨Nat.one_pos, hN⟩)]
  refine ⟨part1, ?_⟩
  set S := ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ) with hS
  set r : ℕ → ℝ := fun n => (N : ℝ) / n - ((N / n : ℕ) : ℝ) with hr
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hkey : (N : ℝ) * S - 1 = ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * r n := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
      have := congrArg (Int.cast : ℤ → ℝ) part1
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] at this
      exact this
    rw [← h1, hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.1 hn).1
      exact_mod_cast this
    simp only [hr]
    field_simp
  have hbound : ∀ n ∈ Finset.Icc 1 N,
      |((moebius n : ℤ) : ℝ) * r n| ≤ if n = N then 0 else 1 := by
    intro n hn
    have hn1 := (Finset.mem_Icc.1 hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hr0 : 0 ≤ r n := by
      simp only [hr]
      rw [sub_nonneg, le_div_iff₀ hn0]
      exact_mod_cast Nat.div_mul_le_self N n
    have hr1 : r n < 1 := by
      simp only [hr]
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hn0]
      have := Nat.lt_div_mul_add (a := N) (b := n) hn1
      have h' : (N : ℝ) < ((N / n : ℕ) : ℝ) * n + n := by exact_mod_cast this
      linarith
    have hmu : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := n)
      exact_mod_cast this
    rw [abs_mul, abs_of_nonneg hr0]
    split_ifs with h
    · subst h
      have : r n = 0 := by
        simp only [hr]
        rw [Nat.div_self hn1, div_self hn0.ne']
        simp
      rw [this, mul_zero]
    · nlinarith [abs_nonneg ((moebius n : ℤ) : ℝ)]
  have hsum : ∑ n ∈ Finset.Icc 1 N, (if n = N then (0 : ℝ) else 1) = (N : ℝ) - 1 := by
    have e : ∀ n ∈ Finset.Icc 1 N, (if n = N then (0 : ℝ) else 1) = 1 - if n = N then 1 else 0 := by
      intro n _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_Icc.2 ⟨hN, le_rfl⟩)]
    simp
  have habs : |(N : ℝ) * S - 1| ≤ (N : ℝ) - 1 := by
    rw [hkey]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← hsum]
    exact Finset.sum_le_sum hbound
  rw [abs_le] at habs ⊢
  constructor
  · by_contra h
    push Not at h
    nlinarith
  · by_contra h
    push Not at h
    nlinarith
