import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n h1 h2
  interval_cases n
  · exact Or.inl ⟨2, 1, Nat.prime_two.prime, by omega, by norm_num⟩
  · exact Or.inl ⟨3, 1, Nat.prime_three.prime, by omega, by norm_num⟩
  · exact Or.inl ⟨2, 2, Nat.prime_two.prime, by omega, by norm_num⟩
  · exact Or.inl ⟨5, 1, (by norm_num : Nat.Prime 5).prime, by omega, by norm_num⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨7, 1, (by norm_num : Nat.Prime 7).prime, by omega, by norm_num⟩
  · exact Or.inl ⟨2, 3, Nat.prime_two.prime, by omega, by norm_num⟩
  · exact Or.inl ⟨3, 2, Nat.prime_three.prime, by omega, by norm_num⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨11, 1, (by norm_num : Nat.Prime 11).prime, by omega, by norm_num⟩
