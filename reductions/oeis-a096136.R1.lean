import OMAStatements.S_oeis_a096136
import Mathlib

namespace OMA.R_oeis_a096136_R1

open OMA.S_oeis_a096136

/-- Small cases n = 1, 2, 3 have an explicit witness permutation. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
    ∃ l : List ℕ, l.Perm (List.range' (tri (n - 1) + 1) n) ∧ n ∣ cat l

/-- For every n ≥ 4, some permutation of T(n-1)+1..T(n) concatenates to a multiple of n. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n →
    ∃ l : List ℕ, l.Perm (List.range' (tri (n - 1) + 1) n) ∧ n ∣ cat l

theorem small : H1 := by
  intro n h1 h3
  interval_cases n
  · exact ⟨[1], by decide, by simp [cat]⟩
  · exact ⟨[3, 2], by decide, by norm_num [cat]⟩
  · exact ⟨[4, 5, 6], by decide, by norm_num [cat]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096136.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a096136_R1
