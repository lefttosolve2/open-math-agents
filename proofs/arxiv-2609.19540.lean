import OMAStatements.S_arxiv_2609_19540
-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19540.main := by
  intro A _ ρ payoff C hC hρ0 hρ1 hpay n
  induction n with
  | zero => exact fun path => hpay path
  | succ n ih =>
    intro path
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hρ0 path i) (ih (path ++ [i])).1, ?_⟩
    calc ∑ i : A, ρ path i * OMA.S_arxiv_2609_19540.pathTotal ρ payoff n (path ++ [i])
        ≤ ∑ i : A, ρ path i * C := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih (path ++ [i])).2 (hρ0 path i)
      _ = (∑ i : A, ρ path i) * C := (Finset.sum_mul Finset.univ (ρ path) C).symm
      _ ≤ 1 * C := mul_le_mul_of_nonneg_right (hρ1 path) hC
      _ = C := one_mul C
