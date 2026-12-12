import OMAStatements.S_oeis_a179894

-- Two-step expansion as in @rickmanelius (#13772), using one induction on the shifted convolution.
open OMA.S_oeis_a179894 PowerSeries Finset.Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a179894.main := by
  rintro (_|_|m) h
  · omega
  · simp [a,F,G,coeff_mul,u,v]
  simp only [a,F,G,coeff_mul,coeff_mk,Nat.add_sub_cancel]
  suffices (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m+1), u p.1 * v p.2) =
      (if m%2=0 then 5*(m/2)+2 else 4*(m/2)+3) by
    split_ifs at * <;> omega
  clear h
  induction m using Nat.twoStepInduction with
  | zero | one => rfl
  | more m ih _ =>
    rw [sum_antidiagonal_succ,sum_antidiagonal_succ]
    simp only [show ∀ j, u (j+1+1) = u j from by intro j; unfold u; split_ifs <;> omega]
    rw [ih]
    simp only [u,v,if_true]
    split_ifs <;> first | omega | contradiction
