import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3.H3 := by
  intro n p i _hip hin hmod
  have hsub : n - i = p * (n / p) := by
    have hrepr : n = p * (n / p) + (n % p) := (Nat.div_add_mod n p).symm
    calc
      n - i = p * (n / p) + (n % p) - i := by conv_lhs => rw [hrepr]
      _ = p * (n / p) + i - i := by rw [hmod]
      _ = p * (n / p) := Nat.add_sub_cancel _ _
  exact ⟨n / p, hsub⟩
