import OMAStatements.S_mo_219550
import Mathlib

private lemma not_three_dvd {n : ℕ} (hp : n.Prime) (hn : 3 < n) : ¬ 3 ∣ n := by
  intro h
  rcases (Nat.dvd_prime hp).mp h with h | h <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  constructor
  · intro d he h₅ h₇
    obtain ⟨k, hk⟩ := he
    have ha := not_three_dvd h₅ (by omega)
    have hb := not_three_dvd h₇ (by omega)
    grind
  · decide
