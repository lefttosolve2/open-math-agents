import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1
import Mathlib.Data.Nat.Prime.Basic

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H2
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H2 := by
  intro p hp h5
  have hnot2 : ¬ 2 ∣ p := by
    intro hd
    have : p = 2 := Eq.symm ((Nat.Prime.eq_one_or_self_of_dvd hp 2 hd).resolve_left (by decide))
    omega
  have hnot3 : ¬ 3 ∣ p := by
    intro hd
    have : p = 3 := Eq.symm ((Nat.Prime.eq_one_or_self_of_dvd hp 3 hd).resolve_left (by decide))
    omega
  have key : ∀ m, m < 12 → p % 12 = m →
      (m = 1 ∨ m = 5 ∨ m = 7 ∨ m = 11) ∧
      ((m = 7 ∨ m = 11) → 4 ∣ 1 + p) ∧
      ((m = 5 ∨ m = 11) → 6 ∣ 1 + p) := by
    intro m hm heq
    match m with
    | 0 =>
      have : 2 ∣ p := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h := Nat.div_add_mod p 12
        rw [heq] at h
        omega
      exact absurd this hnot2
    | 2 =>
      have : 2 ∣ p := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h := Nat.div_add_mod p 12
        rw [heq] at h
        omega
      exact absurd this hnot2
    | 4 =>
      have : 2 ∣ p := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h := Nat.div_add_mod p 12
        rw [heq] at h
        omega
      exact absurd this hnot2
    | 6 =>
      have : 2 ∣ p := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h := Nat.div_add_mod p 12
        rw [heq] at h
        omega
      exact absurd this hnot2
    | 8 =>
      have : 2 ∣ p := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h := Nat.div_add_mod p 12
        rw [heq] at h
        omega
      exact absurd this hnot2
    | 10 =>
      have : 2 ∣ p := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h := Nat.div_add_mod p 12
        rw [heq] at h
        omega
      exact absurd this hnot2
    | 3 =>
      have : 3 ∣ p := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h := Nat.div_add_mod p 12
        rw [heq] at h
        omega
      exact absurd this hnot3
    | 9 =>
      have : 3 ∣ p := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h := Nat.div_add_mod p 12
        rw [heq] at h
        omega
      exact absurd this hnot3
    | 1 =>
      refine ⟨Or.inl rfl, ?_, ?_⟩
      · intro h
        rcases h with h | h <;> omega
      · intro h
        rcases h with h | h <;> omega
    | 5 =>
      refine ⟨Or.inr (Or.inl rfl), ?_, ?_⟩
      · intro h
        rcases h with h | h <;> omega
      · intro _
        have h := Nat.div_add_mod p 12
        rw [heq] at h
        exact ⟨2 * (p / 12) + 1, by omega⟩
    | 7 =>
      refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_, ?_⟩
      · intro _
        have h := Nat.div_add_mod p 12
        rw [heq] at h
        exact ⟨3 * (p / 12) + 2, by omega⟩
      · intro h
        rcases h with h | h <;> omega
    | 11 =>
      refine ⟨Or.inr (Or.inr (Or.inr rfl)), ?_, ?_⟩
      · intro _
        have h := Nat.div_add_mod p 12
        rw [heq] at h
        exact ⟨3 * (p / 12) + 3, by omega⟩
      · intro _
        have h := Nat.div_add_mod p 12
        rw [heq] at h
        exact ⟨2 * (p / 12) + 2, by omega⟩
    | m + 12 => omega
  exact key (p % 12) (Nat.mod_lt _ (by decide)) rfl
