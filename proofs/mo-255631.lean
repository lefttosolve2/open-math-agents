import OMAStatements.S_mo_255631

/-!
# mo-255631: two Ramanujan-summation expressions agree for polynomials

`B_n(0) = B_n` (`Polynomial.bernoulli_eval_zero`), `B_1 = -1/2` and `B_n = 0` for odd `n > 1`. Splitting
the left sum (extended to `2N` terms, the extra ones vanish since `f^{(m)} = 0` for `m > deg f`)
into even and odd indices, the even part is the single term `-f(0)/2` and the odd part is the
right-hand sum.
-/

-- Problem: MathOverflow 255631 (Ramanujan summation, polynomial case)
-- Credit: @SulkBash

open Finset Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_255631.main := by
  intro f N hN
  set g : ℕ → ℝ := fun m => ((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ) *
    (((Polynomial.bernoulli (m + 1)).eval 0 : ℚ) : ℝ) with hg
  have hzero : ∀ m, N ≤ m → g m = 0 := by
    intro m hm
    simp only [hg, Polynomial.iterate_derivative_eq_zero (show f.natDegree < m by omega),
      Polynomial.eval_zero, zero_div, zero_mul]
  have hext : ∑ m ∈ range N, g m = ∑ m ∈ range (2 * N), g m := by
    rw [← Finset.sum_range_add_sum_Ico _ (show N ≤ 2 * N by omega),
      Finset.sum_eq_zero (fun m hm => hzero m (Finset.mem_Ico.mp hm).1), add_zero]
  have hsplit : ∀ K, ∑ m ∈ range (2 * K), g m =
      ∑ j ∈ range K, g (2 * j) + ∑ j ∈ range K, g (2 * j + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have heven : ∑ j ∈ range N, g (2 * j) = -(f.eval 0 / 2) := by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp only [hg, Polynomial.bernoulli_eval_zero, mul_zero, zero_add, Function.iterate_zero,
        id, _root_.bernoulli_one]
      norm_num
      ring
    · intro j _
      simp only [hg]
      rw [Polynomial.bernoulli_eval_zero,
        bernoulli_eq_zero_of_odd ⟨j + 1, by ring⟩ (by omega)]
      simp
  have hodd : ∀ j, g (2 * j + 1) = ((bernoulli (2 * j + 2) : ℚ) : ℝ) /
      ((2 * j + 2).factorial : ℝ) * ((Polynomial.derivative)^[2 * j + 1] f).eval 0 := by
    intro j
    simp only [hg, Polynomial.bernoulli_eval_zero]
    ring
  show -∑ m ∈ range N, g m = _
  rw [hext, hsplit, heven]
  simp only [hodd]
  ring
