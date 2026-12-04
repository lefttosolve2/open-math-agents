import OMAStatements.S_mse_3131506

theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  constructor
  · intro n a b ha hb hsum
    have ha₂ := ha.two_le
    have hb₂ := hb.two_le
    rcases le_total a b with h | h
    · refine ⟨b,hb,by omega,by omega,?_⟩
      intro hn
      exact lt_of_le_of_ne (by omega) (fun e => hn (e.symm ▸ hb))
    · refine ⟨a,ha,by omega,by omega,?_⟩
      intro hn
      exact lt_of_le_of_ne (by omega) (fun e => hn (e.symm ▸ ha))
  · intro n p q r hn hp hp' hr hr' hprime hgap
    have hqr : q ≤ r := by
      by_contra! h
      exact hgap r (hp'.trans hr) h hprime
    calc
      q*n^2 ≤ r*n^2 := Nat.mul_le_mul_right _ hqr
      _ < (n+2)^2*n^2 := Nat.mul_lt_mul_of_pos_right hr' (pow_pos hn _)
      _ = n^2*(n+2)^2 := Nat.mul_comm _ _
      _ ≤ p*(n+2)^2 := Nat.mul_le_mul_right _ hp