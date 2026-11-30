import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R1.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R1.H3.R3
-- Credit: @azmiozgen
-- Proof: p^e mod 3 from p mod 3 and the parity of e (2^e mod 3 is 1 for even e, 2 for odd e).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R3.H1 := by
  intro p e
  have key : ∀ e : ℕ, (2 : ℕ) ^ e % 3 = if Even e then 1 else 2 := by
    intro e
    induction e with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases h : Even n <;> simp [h, Nat.even_add_one]
  constructor
  · rintro ⟨hp, he⟩
    have h2 : p ^ e % 3 = 2 := by
      rw [Nat.pow_mod, hp, key]; simp [Nat.not_even_iff_odd.2 he]
    omega
  · intro h
    have h1 : p ^ e % 3 = 1 := by
      rcases h with h | ⟨hp, he⟩
      · rw [Nat.pow_mod, h]; simp
      · rw [Nat.pow_mod, hp, key]; simp [he]
    omega
