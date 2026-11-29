import OMAReductions.R_oeis_a002450_R1_H2_R1
import Mathlib

/-!
Reduction of oeis-a002450.R1.H2.R1.H2: split 16 residues into four blocks of four.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a002450_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

/-- Block 1. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([91, 603, 859, 103] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n
/-- Block 2. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([359, 615, 871, 111] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n
/-- Block 3. -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([623, 879, 127, 383] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n
/-- Block 4. -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([639, 895, 155, 411] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn ho hmem
  have hOr : n % 1024 = 91 ∨ n % 1024 = 603 ∨ n % 1024 = 859 ∨ n % 1024 = 103 ∨ n % 1024 = 359 ∨ n % 1024 = 615 ∨ n % 1024 = 871 ∨ n % 1024 = 111 ∨ n % 1024 = 623 ∨ n % 1024 = 879 ∨ n % 1024 = 127 ∨ n % 1024 = 383 ∨ n % 1024 = 639 ∨ n % 1024 = 895 ∨ n % 1024 = 155 ∨ n % 1024 = 411 := by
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

end OMA.R_oeis_a002450_R1_H2_R1_H2_R1
