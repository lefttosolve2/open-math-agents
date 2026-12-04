import OMAStatements.S_arxiv_2609_19540

open OMA.S_arxiv_2609_19540

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19540.main := by
  intro A _ ρ payoff C hC hpos hbudget hpay n
  induction n with
  | zero => exact hpay
  | succ n ih =>
    intro path
    rw [pathTotal]
    refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hpos path i) (ih _).1), ?_⟩
    calc
      _ ≤ ∑ i : A, ρ path i * C :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _).2 (hpos path i)
      _ = (∑ i : A, ρ path i) * C := (Finset.sum_mul ..).symm
      _ ≤ 1 * C := mul_le_mul_of_nonneg_right (hbudget path) hC
      _ = C := one_mul _
