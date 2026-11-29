import OMAReductions.R_oeis_a083863_R1
import Mathlib

/-!
Reduction of oeis-a083863.R1.H2: split Finset residues mod 729 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a083863_R1_H2_R1

/-- Block 1: residues 5 … 239 (mod 729). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({5, 113, 212, 239} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)
/-- Block 2: residues 248 … 356 (mod 729). -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({248, 275, 293, 356} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)
/-- Block 3: residues 401 … 482 (mod 729). -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({401, 410, 455, 482} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)
/-- Block 4: residues 518 … 653 (mod 729). -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({518, 536, 644, 653} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a083863_R1.H2 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 729 = 5 ∨ n % 729 = 113 ∨ n % 729 = 212 ∨ n % 729 = 239 ∨ n % 729 = 248 ∨ n % 729 = 275 ∨ n % 729 = 293 ∨ n % 729 = 356 ∨ n % 729 = 401 ∨ n % 729 = 410 ∨ n % 729 = 455 ∨ n % 729 = 482 ∨ n % 729 = 518 ∨ n % 729 = 536 ∨ n % 729 = 644 ∨ n % 729 = 653 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])

end OMA.R_oeis_a083863_R1_H2_R1
