import OMAStatements.S_mo_331984
import Mathlib

namespace OMA.R_mo_331984_R1

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ 160 → (∃ n : ℕ, 1 ≤ n ∧ n ≤ m ^ 2 - m ∧ (m + n).totient ∣ n)

def H2 : Prop :=
  ∀ m : ℕ, 160 < m → (∃ n : ℕ, 1 ≤ n ∧ n ≤ m ^ 2 - m ∧ (m + n).totient ∣ n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_331984.main := by
  intro h1 h2 m hm
  by_cases hb : m ≤ 160
  · exact h1 m hm hb
  · exact h2 m (by omega)

end OMA.R_mo_331984_R1
