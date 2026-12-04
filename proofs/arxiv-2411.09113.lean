import OMAStatements.S_arxiv_2411_09113

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_09113.main := by
  intro a b c ha hb hc hm hrec k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hs : ∑ j ∈ range k, a j ≤ (k:ℝ) * (b k+c*k) := by
      calc
        _ ≤ ∑ _ ∈ range k, (b k+c*k) := by
          apply sum_le_sum
          intro j hj
          have hj' := mem_range.mp hj
          exact (ih j hj').trans (add_le_add (hm hj'.le)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hj'.le) hc))
        _ = _ := by simp [mul_add]
    have h1 := hrec k
    have h2 := mul_le_mul_of_nonneg_left hs hc
    have h3 := mul_nonneg hc (mul_nonneg (Nat.cast_nonneg k) (hb k))
    have h4 : 0 ≤ b k+c*k := add_nonneg (hb k) (mul_nonneg hc (Nat.cast_nonneg k))
    by_contra! h
    have hsq := mul_self_lt_mul_self h4 h
    nlinarith
