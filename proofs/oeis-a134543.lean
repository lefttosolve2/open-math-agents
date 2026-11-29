import OMAStatements.S_oeis_a134543

/-!
# Proof of OEIS A134543 Conjecture

We prove that for every fixed `j : ℕ`, the `(j + 1)`-st term from the right of row `n` of
A134543, namely `T n (n - j)`, tends to the triangular number `(j + 1) * (j + 2) / 2` as `n → ∞`.

In fact, the sequence is eventually constant: for all `n ≥ 2 * j + 1` and every `i ∈ [n - j, n]`,
we have `i ≤ n < 2 * i`, so `n / i = 1` and `mertens (n / i) = mertens 1 = 1`. Reindexing
`i = (n - j) + r` for `0 ≤ r ≤ j` yields `T n (n - j) = ∑ r = 0..j, (r + 1) = (j + 1)(j + 2)/2`.
-/

open OMA.S_oeis_a134543

private lemma mertens_one : mertens 1 = 1 := by
  simp [mertens]

private lemma sum_range_add_one (j : ℕ) :
    (∑ r ∈ Finset.range (j + 1), ((r : ℝ) + 1)) = ((j : ℝ) + 1) * ((j : ℝ) + 2) / 2 := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a134543.main := by
  intro j
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * j + 1)] with n hn
  symm
  have hT : T n (n - j) = ∑ r ∈ Finset.range (j + 1), ((r : ℤ) + 1) := by
    rw [T]
    have h1 : ∀ i ∈ Finset.Icc (n - j) n,
        ((i : ℤ) + 1 - ↑(n - j)) * mertens (n / i) = (i : ℤ) + 1 - ↑(n - j) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hdiv : n / i = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hdiv, mertens_one, mul_one]
    have hIcc : Finset.Icc (n - j) n = Finset.Ico (n - j) (n + 1) := by
      ext x; simp
    rw [Finset.sum_congr rfl h1, hIcc, Finset.sum_Ico_eq_sum_range]
    have hlen : n + 1 - (n - j) = j + 1 := by omega
    rw [hlen]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast
    ring
  rw [hT]
  push_cast
  exact sum_range_add_one j
