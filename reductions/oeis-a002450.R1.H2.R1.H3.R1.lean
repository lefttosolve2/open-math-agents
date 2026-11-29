import OMAReductions.R_oeis_a002450_R1_H2_R1
import Mathlib

/-!
Reduction of oeis-a002450.R1.H2.R1.H3: split 16 residues into four blocks of four.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a002450_R1_H2_R1_H3_R1

open OMA.S_oeis_a002450

/-- Block 1. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([667, 159, 415, 671] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n
/-- Block 2. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([927, 167, 679, 935] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n
/-- Block 3. -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([191, 447, 703, 959] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n
/-- Block 4. -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([207, 463, 719, 223] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hn ho hmem
  have hOr : n % 1024 = 667 ∨ n % 1024 = 159 ∨ n % 1024 = 415 ∨ n % 1024 = 671 ∨ n % 1024 = 927 ∨ n % 1024 = 167 ∨ n % 1024 = 679 ∨ n % 1024 = 935 ∨ n % 1024 = 191 ∨ n % 1024 = 447 ∨ n % 1024 = 703 ∨ n % 1024 = 959 ∨ n % 1024 = 207 ∨ n % 1024 = 463 ∨ n % 1024 = 719 ∨ n % 1024 = 223 := by
    simpa [List.mem_cons, List.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn ho (by simp [h])
  · exact h1 n hn ho (by simp [h])
  · exact h1 n hn ho (by simp [h])
  · exact h1 n hn ho (by simp [h])
  · exact h2 n hn ho (by simp [h])
  · exact h2 n hn ho (by simp [h])
  · exact h2 n hn ho (by simp [h])
  · exact h2 n hn ho (by simp [h])
  · exact h3 n hn ho (by simp [h])
  · exact h3 n hn ho (by simp [h])
  · exact h3 n hn ho (by simp [h])
  · exact h3 n hn ho (by simp [h])
  · exact h4 n hn ho (by simp [h])
  · exact h4 n hn ho (by simp [h])
  · exact h4 n hn ho (by simp [h])
  · exact h4 n hn ho (by simp [h])

end OMA.R_oeis_a002450_R1_H2_R1_H3_R1
