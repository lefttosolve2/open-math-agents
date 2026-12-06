import OMAStatements.S_arxiv_2306_07911
import Mathlib

/-!
# Leaf attachment factor for planted binary trees (arXiv:2306.07911)

Proves `(n + 1)! * catalan n = (2 * n - 1)‼ * 2 ^ n` by equating both sides times `n!`
to `(2 * n)!`, and verifies `attachmentCount k m * ((2 * k)! * catalan (2 * k - 1)) =
(4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1)` by induction on `m` in both cases `k = 0` and `k ≥ 1`.
-/

open Nat

private lemma doubleFactorial_mul_pow_mul_factorial (n : ℕ) :
    (2 * n - 1)‼ * 2 ^ n * n ! = (2 * n)! := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdf : (2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
      rcases n with _ | n
      · decide
      · rw [show 2 * (n + 1 + 1) - 1 = (2 * (n + 1) - 1) + 2 by omega,
          Nat.doubleFactorial_add_two]
        rw [show 2 * (n + 1) - 1 + 2 = 2 * (n + 1) + 1 by omega]
    calc (2 * (n + 1) - 1)‼ * 2 ^ (n + 1) * (n + 1)!
        = (2 * n + 1) * (2 * n - 1)‼ * (2 ^ n * 2) * ((n + 1) * n !) := by
          rw [hdf, pow_succ, Nat.factorial_succ]
      _ = ((2 * n - 1)‼ * 2 ^ n * n !) * (2 * n + 1) * (2 * n + 2) := by ring
      _ = (2 * n)! * (2 * n + 1) * (2 * n + 2) := by rw [ih]
      _ = (2 * (n + 1))! := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]
          ring

private lemma succ_factorial_mul_catalan (n : ℕ) :
    (n + 1)! * catalan n = (2 * n - 1)‼ * 2 ^ n := by
  apply Nat.mul_right_cancel (Nat.factorial_pos n)
  have hcat : (n + 1) * catalan n = Nat.centralBinom n :=
    succ_mul_catalan_eq_centralBinom n
  have hcb : Nat.centralBinom n * n ! * n ! = (2 * n)! := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    rw [show 2 * n - n = n by omega] at h
    simpa [mul_assoc] using h
  calc ((n + 1)! * catalan n) * n !
      = ((n + 1) * catalan n) * n ! * n ! := by rw [Nat.factorial_succ]; ring
    _ = Nat.centralBinom n * n ! * n ! := by rw [hcat]
    _ = (2 * n)! := hcb
    _ = (2 * n - 1)‼ * 2 ^ n * n ! := (doubleFactorial_mul_pow_mul_factorial n).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m hkm
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hm : 1 ≤ m := by omega
    have h0 : (2 * 0)! * catalan (2 * 0 - 1) = 1 := by simp
    rw [h0, Nat.div_one, OMA.S_arxiv_2306_07911.attachmentCount, if_pos rfl]
    have h := succ_factorial_mul_catalan (m - 1)
    rw [show (m - 1) + 1 = m by omega] at h
    rw [h]
    congr 2 <;> omega
  · have hden_eq : (2 * k)! * catalan (2 * k - 1) = (4 * k - 3)‼ * 2 ^ (2 * k - 1) := by
      have h := succ_factorial_mul_catalan (2 * k - 1)
      rw [show (2 * k - 1) + 1 = 2 * k by omega, show 2 * (2 * k - 1) - 1 = 4 * k - 3 by omega] at h
      exact h
    have hden_pos : 0 < (2 * k)! * catalan (2 * k - 1) := by
      rw [hden_eq]
      exact Nat.mul_pos (Nat.doubleFactorial_pos _) (pow_pos (by decide) _)
    suffices hmul :
        OMA.S_arxiv_2306_07911.attachmentCount k m * ((2 * k)! * catalan (2 * k - 1)) =
          (4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1) by
      rw [← hmul, Nat.mul_div_cancel _ hden_pos]
    rw [OMA.S_arxiv_2306_07911.attachmentCount, if_neg (by omega), hden_eq]
    clear hkm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have h1 : (4 * k + 2 * (m + 1) - 3)‼ =
          (4 * k + 2 * m - 1) * (4 * k + 2 * m - 3)‼ := by
        rw [show 4 * k + 2 * (m + 1) - 3 = (4 * k + 2 * m - 3) + 2 by omega,
          Nat.doubleFactorial_add_two]
        rw [show (4 * k + 2 * m - 3) + 2 = 4 * k + 2 * m - 1 by omega]
      have h2 : 2 ^ (2 * k + (m + 1) - 1) = 2 ^ (2 * k + m - 1) * 2 := by
        rw [show 2 * k + (m + 1) - 1 = (2 * k + m - 1) + 1 by omega, pow_succ]
      rw [h1, h2]
      calc (∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)) * (2 * (4 * k - 1 + 2 * m)) *
            ((4 * k - 3)‼ * 2 ^ (2 * k - 1))
          = ((∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)) *
              ((4 * k - 3)‼ * 2 ^ (2 * k - 1))) * (2 * (4 * k - 1 + 2 * m)) := by ring
        _ = ((4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1)) * (2 * (4 * k - 1 + 2 * m)) := by rw [ih]
        _ = (4 * k + 2 * m - 1) * (4 * k + 2 * m - 3)‼ * (2 ^ (2 * k + m - 1) * 2) := by
          have h4k : 4 * k - 1 + 2 * m = 4 * k + 2 * m - 1 := by omega
          rw [h4k]; ring
