import OMAReductions.R_oeis_a083863_R1
import Mathlib

/-!
Reduction of oeis-a083863.R1.H3: split Finset residues mod 729 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a083863_R1_H3_R1

/-- Block 1: residues 43 … 115 (mod 729). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({43, 61, 70, 115} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)
/-- Block 2: residues 142 … 277 (mod 729). -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({142, 151, 205, 277} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)
/-- Block 3: residues 313 … 529 (mod 729). -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({313, 448, 520, 529} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)
/-- Block 4: residues 547 … 637 (mod 729). -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({547, 601, 628, 637} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a083863_R1.H3 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 729 = 43 ∨ n % 729 = 61 ∨ n % 729 = 70 ∨ n % 729 = 115 ∨ n % 729 = 142 ∨ n % 729 = 151 ∨ n % 729 = 205 ∨ n % 729 = 277 ∨ n % 729 = 313 ∨ n % 729 = 448 ∨ n % 729 = 520 ∨ n % 729 = 529 ∨ n % 729 = 547 ∨ n % 729 = 601 ∨ n % 729 = 628 ∨ n % 729 = 637 := by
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

end OMA.R_oeis_a083863_R1_H3_R1
