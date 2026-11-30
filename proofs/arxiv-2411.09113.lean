import OMAStatements.S_arxiv_2411_09113

open OMA.S_arxiv_2411_09113

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_09113.main := by
  intro a b c ha hb hc hmono h k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hsum : ∑ j ∈ Finset.range k, a j ≤ k * (b k + c * k) := by
      have : ∑ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k, (b k + c * k) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have h1 := ih j hjk
        have h2 : b j ≤ b k := hmono hjk.le
        have h3 : (j : ℝ) ≤ k := by exact_mod_cast hjk.le
        nlinarith
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      exact this
    have hk := h k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hbk := hb k
    have hak := ha k
    have hsq : a k ^ 2 ≤ (b k + c * k) ^ 2 := by
      have : c * ∑ j ∈ Finset.range k, a j ≤ c * (k * (b k + c * k)) :=
        mul_le_mul_of_nonneg_left hsum hc
      nlinarith [mul_nonneg hc hk0, mul_nonneg (mul_nonneg hc hk0) hbk]
    have hpos : 0 ≤ b k + c * k := by positivity
    nlinarith
