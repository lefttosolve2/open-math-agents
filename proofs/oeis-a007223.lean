import OMAStatements.S_oeis_a007223
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open OMA.S_oeis_a007223

lemma catalan_eq_sum_range (n : ℕ) :
    catalan (n + 1) =
      ∑ k ∈ Finset.range (n + 1), catalan k * catalan (n - k) := by
  rw [catalan_succ]
  exact Fin.sum_univ_eq_sum_range
    (fun k => catalan k * catalan (n - k)) (n + 1)

lemma sum_Icc_one_eq_sum_range (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih,
        Finset.sum_range_succ]

lemma catalan_convolution_succ (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, catalan k * catalan (n + 1 - k)) +
      2 * catalan (n + 1) = catalan (n + 2) := by
  rw [catalan_eq_sum_range (n + 1), Finset.sum_range_succ,
    Finset.sum_range_succ', sum_Icc_one_eq_sum_range]
  simp only [catalan_zero, Nat.sub_zero, Nat.sub_self, one_mul, mul_one]
  ring

lemma catalan_convolution (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ Finset.Icc 1 (n - 1),
      (catalan k : ℚ) * (catalan (n - k) : ℚ)) =
      (catalan (n + 1) : ℚ) - 2 * (catalan n : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have h := catalan_convolution_succ m
  have hQ :
      (∑ k ∈ Finset.Icc 1 m,
        (catalan k : ℚ) * (catalan (m + 1 - k) : ℚ)) +
        2 * (catalan (m + 1) : ℚ) = (catalan (m + 2) : ℚ) := by
    exact_mod_cast h
  linarith

lemma choose_mid_eq_mul_catalan (m : ℕ) :
    Nat.choose (2 * m) (m + 1) = m * catalan m := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < m + 1 by omega)
  calc
    Nat.choose (2 * m) (m + 1) * (m + 1) = Nat.choose (2 * m) m * m := by
      simpa [Nat.two_mul] using Nat.choose_succ_right_eq (2 * m) m
    _ = ((m + 1) * catalan m) * m := by
      rw [succ_mul_catalan_eq_centralBinom]
      rfl
    _ = (m * catalan m) * (m + 1) := by ring

lemma choose_shift_mul (n : ℕ) (hn : 0 < n) :
    (n + 2) * Nat.choose (2 * n) (n + 2) =
      n * (n - 1) * catalan n := by
  have h := Nat.choose_succ_right_eq (2 * n) (n + 1)
  rw [show n + 1 + 1 = n + 2 by omega,
    show 2 * n - (n + 1) = n - 1 by omega,
    choose_mid_eq_mul_catalan] at h
  calc
    (n + 2) * Nat.choose (2 * n) (n + 2) =
        Nat.choose (2 * n) (n + 2) * (n + 2) := by ring
    _ = (n * catalan n) * (n - 1) := h
    _ = n * (n - 1) * catalan n := by ring

lemma catalan_succ_mul (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n + 1 by omega)
  calc
    (n + 1) * ((n + 2) * catalan (n + 1)) =
        (n + 1) * Nat.centralBinom (n + 1) := by
      rw [show n + 2 = (n + 1) + 1 by omega,
        succ_mul_catalan_eq_centralBinom]
    _ = 2 * (2 * n + 1) * Nat.centralBinom n :=
      Nat.succ_mul_centralBinom_succ n
    _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by
      rw [succ_mul_catalan_eq_centralBinom]
    _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by ring

lemma choose_div_eq_catalan (n : ℕ) (hn : 0 < n) :
    (Nat.choose (2 * n) (n + 2) : ℚ) / n =
      ((catalan (n + 1) : ℚ) - 2 * (catalan n : ℚ)) / 2 := by
  have h1 := choose_shift_mul n hn
  have h2 := catalan_succ_mul n
  have h1Q :
      ((n : ℚ) + 2) * (Nat.choose (2 * n) (n + 2) : ℚ) =
        (n : ℚ) * ((n - 1 : ℕ) : ℚ) * (catalan n : ℚ) := by
    exact_mod_cast h1
  have h2Q :
      ((n : ℚ) + 2) * (catalan (n + 1) : ℚ) =
        2 * (2 * (n : ℚ) + 1) * (catalan n : ℚ) := by
    exact_mod_cast h2
  rw [Nat.cast_sub hn] at h1Q
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hn2Q : (n : ℚ) + 2 ≠ 0 := by positivity
  have hkey :
      2 * (Nat.choose (2 * n) (n + 2) : ℚ) =
        (n : ℚ) * ((catalan (n + 1) : ℚ) - 2 * (catalan n : ℚ)) := by
    apply mul_left_cancel₀ hn2Q
    linear_combination 2 * h1Q - (n : ℚ) * h2Q
  field_simp [hnQ]
  linear_combination hkey

lemma choose_mid_div_eq_catalan (m : ℕ) (hm : 0 < m) :
    (Nat.choose (2 * m) (m + 1) : ℚ) / (2 * m) =
      (catalan m : ℚ) / 2 := by
  have h := choose_mid_eq_mul_catalan m
  have hQ :
      (Nat.choose (2 * m) (m + 1) : ℚ) =
        (m : ℚ) * (catalan m : ℚ) := by
    exact_mod_cast h
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  rw [hQ]
  field_simp [hmQ]

lemma gcd_add_two (n : ℕ) : Nat.gcd (n + 2) n = Nat.gcd 2 n := by
  simp

theorem a007223_solution : ∀ n : ℕ, 1 ≤ n → a007223 n = catalanConj n := by
  intro n hn
  have hn : 0 < n := hn
  have hconv := catalan_convolution n hn
  by_cases heven : 2 ∣ n
  · obtain ⟨m, rfl⟩ := heven
    have hm : 0 < m := by omega
    have hgcd : Nat.gcd (2 * m + 2) (2 * m) = 2 := by
      rw [gcd_add_two]
      exact Nat.gcd_eq_left_iff_dvd.mpr ⟨m, rfl⟩
    rw [a007223, hgcd]
    have hdiv : Nat.divisors 2 = {1, 2} := by
      exact Nat.prime_two.divisors
    rw [hdiv, Finset.sum_insert (by simp : (1 : ℕ) ∉ {2}), Finset.sum_singleton]
    simp only [Nat.totient_one, Nat.totient_two, Nat.cast_one, one_mul, Nat.div_one]
    have hdiv2a : 2 * (2 * m) / 2 = 2 * m := by omega
    have hdiv2b : (2 * m + 2) / 2 = m + 1 := by omega
    rw [hdiv2a, hdiv2b]
    rw [catalanConj, ite_eq_left ⟨m, rfl⟩]
    rw [show 2 * m / 2 = m by omega]
    rw [hconv]
    have h1 := choose_div_eq_catalan (2 * m) (by omega)
    have h2 := choose_mid_div_eq_catalan m hm
    push_cast at h1 h2 ⊢
    rw [add_div]
    linarith
  · have hgcd : Nat.gcd (n + 2) n = 1 := by
      rw [gcd_add_two]
      exact Nat.coprime_iff_gcd_eq_one.mp
        (Nat.prime_two.coprime_iff_not_dvd.mpr heven)
    rw [a007223, hgcd]
    simp only [Nat.divisors_one, Finset.sum_singleton, Nat.totient_one,
      Nat.cast_one, one_mul, Nat.div_one]
    rw [catalanConj, ite_eq_right heven, hconv]
    have h1 := choose_div_eq_catalan n hn
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a007223.main := by
  exact a007223_solution
