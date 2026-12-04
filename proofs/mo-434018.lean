import OMAStatements.S_mo_434018
import Mathlib

-- Proof against a statement another account has sent (pull request 137277); not merged yet.

open ArithmeticFunction

lemma OMA.mo434018_div (m : ℕ) : ∑ d ∈ m.divisors, (moebius d : ℤ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m) (moebius_mul_coe_zeta)
  simp only [coe_mul_zeta_apply, one_apply] at h
  exact h

lemma OMA.mo434018_a (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI]
  have step1 : ∀ n ∈ Finset.Ioc 0 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ)
      = ∑ m ∈ Finset.Ioc 0 N, if n ∣ m then (moebius n : ℤ) else 0 := by
    intro n _
    rw [← Nat.Ioc_filter_dvd_card_eq_div N n, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  have step2 : ∀ m ∈ Finset.Ioc 0 N, (∑ n ∈ Finset.Ioc 0 N, if n ∣ m then (moebius n : ℤ) else 0)
      = if m = 1 then 1 else 0 := by
    intro m hm
    rw [← Finset.sum_filter, ← OMA.mo434018_div m]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors] at hm ⊢
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩
      have := Nat.le_of_dvd (by omega) h
      have : 0 < n := Nat.pos_of_dvd_of_pos h (by omega)
      exact ⟨⟨this, by omega⟩, h⟩
  rw [Finset.sum_congr rfl step2, Finset.sum_ite_eq']
  simp only [Finset.mem_Ioc]
  rw [if_pos ⟨by norm_num, hN⟩]

theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  refine ⟨OMA.mo434018_a N hN, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set S := ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ) with hS
  set r : ℕ → ℝ := fun n => (N : ℝ) / n - ((N / n : ℕ) : ℝ) with hr
  have ha : ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (OMA.mo434018_a N hN)
    push_cast at this
    exact this
  have hNS : (N : ℝ) * S - 1 = ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * r n := by
    rw [hS, Finset.mul_sum, ← ha, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    simp only [hr]
    have : (n : ℝ) ≠ 0 := by
      have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hbound : ∀ n ∈ Finset.Icc 1 N, |((moebius n : ℤ) : ℝ) * r n| ≤ 1 - (if n = 1 then 1 else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    by_cases h1 : n = 1
    · subst h1; simp [hr]
    · rw [if_neg h1, sub_zero, abs_mul]
      have hmu : |((moebius n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hr0 : 0 ≤ r n := by
        simp only [hr, sub_nonneg]
        exact Nat.cast_div_le
      have hr1 : r n < 1 := by
        simp only [hr]
        have hlt : N < N / n * n + n := Nat.lt_div_mul_add (by omega)
        have hlt' : (N : ℝ) < ((N / n : ℕ) : ℝ) * n + n := by exact_mod_cast hlt
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hnpos]
        linarith
      rw [abs_of_nonneg hr0]
      calc |((moebius n : ℤ) : ℝ)| * r n ≤ 1 * 1 :=
            mul_le_mul hmu hr1.le hr0 zero_le_one
        _ = 1 := one_mul 1
  have hsum : ∑ n ∈ Finset.Icc 1 N, (1 - (if n = 1 then (1 : ℝ) else 0)) = (N : ℝ) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [hN]
  have habs : |(N : ℝ) * S - 1| ≤ (N : ℝ) - 1 := by
    rw [hNS, ← hsum]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hbound)
  have h2 : |(N : ℝ) * S| ≤ N := by
    have := abs_sub_abs_le_abs_sub ((N : ℝ) * S) 1
    rw [abs_one] at this
    linarith
  rw [abs_mul, abs_of_pos hNpos] at h2
  by_contra hcon
  push Not at hcon
  have : (N : ℝ) * 1 < N * |S| := mul_lt_mul_of_pos_left hcon hNpos
  linarith
