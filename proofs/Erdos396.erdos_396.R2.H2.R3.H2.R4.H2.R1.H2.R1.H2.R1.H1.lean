import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1.H2.R1.H2.R1.H1
-- Credit: @qwe75983
--
-- `p ∣ n - i` writes `n - i = p * c`; with `i ≤ n` we get `n = p * c + i`, and since `i < p`
-- the residue of `n` modulo `p` is `i` (`Nat.mul_add_mod_self_left` + `Nat.mod_eq_of_lt`).

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p i hip hin hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hn : n = p * c + i := by rw [← hc, Nat.sub_add_cancel hin]
  rw [hn, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hip]
