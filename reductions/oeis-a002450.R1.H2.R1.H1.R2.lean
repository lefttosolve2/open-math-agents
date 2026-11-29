import OMAReductions.R_oeis_a002450_R1_H2_R1
import Mathlib

/-!
Reduction R2 of oeis-a002450.R1.H2.R1.H1: alternate 4-block split of the 16 residues
(parallel to the existing deeper mod-16384 R1).
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R2

open OMA.S_oeis_a002450

/-- Block 1. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([27, 283, 539, 795] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n
/-- Block 2. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([31, 543, 799, 47] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n
/-- Block 3. -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([303, 559, 63, 319] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n
/-- Block 4. -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([831, 71, 327, 839] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n hn ho hmem
  have hOr : n % 1024 = 27 ∨ n % 1024 = 283 ∨ n % 1024 = 539 ∨ n % 1024 = 795 ∨ n % 1024 = 31 ∨ n % 1024 = 543 ∨ n % 1024 = 799 ∨ n % 1024 = 47 ∨ n % 1024 = 303 ∨ n % 1024 = 559 ∨ n % 1024 = 63 ∨ n % 1024 = 319 ∨ n % 1024 = 831 ∨ n % 1024 = 71 ∨ n % 1024 = 327 ∨ n % 1024 = 839 := by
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

end OMA.R_oeis_a002450_R1_H2_R1_H1_R2
