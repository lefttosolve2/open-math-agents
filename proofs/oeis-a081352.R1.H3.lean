import OMAReductions.R_oeis_a081352_R1

open OMA.S_oeis_a081352

theorem OMA.solution : OMA.R_oeis_a081352_R1.H3 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have e3 : m + 4 - 3 = m + 1 := by omega
  have e2 : m + 4 - 2 = m + 2 := by omega
  have e1 : m + 4 - 1 = m + 3 := by omega
  unfold threshold
  rw [e3, e2, e1]
  split_ifs with h
  · have ho : Odd (m + 1) := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_one_pow]
    push_cast
    ring
  · have he : Even (m + 1) := Nat.even_iff.mpr (by omega)
    rw [he.neg_one_pow]
    push_cast
    ring
