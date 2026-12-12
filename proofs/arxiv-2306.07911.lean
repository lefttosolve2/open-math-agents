import OMAStatements.S_arxiv_2306_07911
import Mathlib

open Nat

private lemma gs (n : ℕ) : (n + 1)! * centralBinom (n + 1) = 2 * (2 * n + 1) * (n ! * centralBinom n) := by
  rw [factorial_succ, mul_right_comm, succ_mul_centralBinom_succ]; ring

private lemma A (n : ℕ) : n ! * centralBinom n = (2 * n - 1)‼ * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gs, ih, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, doubleFactorial_add_one, pow_succ]; ring

private lemma D (n : ℕ) : (n + 1)! * catalan n = n ! * centralBinom n := by
  rw [← succ_mul_catalan_eq_centralBinom, factorial_succ]; ring

private lemma P (j m c n : ℕ) (hc : c = 2 * j + 1) (hn : n = j + m) :
    n ! * centralBinom n = (∏ i ∈ Finset.range m, 2 * (c + 2 * i)) * (j ! * centralBinom j) := by
  subst hc hn
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, gs, ih, Finset.prod_range_succ]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m h
  have hA := A (2 * k + m - 1)
  rw [show 2 * (2 * k + m - 1) - 1 = 4 * k + 2 * m - 3 by omega] at hA
  rw [← hA]
  rcases k.eq_zero_or_pos with rfl | hk
  · cases m with
    | zero => omega
    | succ m => simpa [OMA.S_arxiv_2306_07911.attachmentCount] using D m
  · have hD := D (2 * k - 1)
    rw [show 2 * k - 1 + 1 = 2 * k by omega] at hD
    rw [hD, P (2 * k - 1) m (4 * k - 1) _ (by omega) (by omega)]
    simp only [OMA.S_arxiv_2306_07911.attachmentCount, if_neg hk.ne']
    exact (Nat.mul_div_cancel _ (Nat.mul_pos (factorial_pos _) (centralBinom_pos _))).symm
