import OMAReductions.R_oeis_a083863_R1
import Mathlib

/-!
Reduction of oeis-a083863.R1.H1: split Finset residues mod 729 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a083863_R1_H1_R1

/-- Block 1: residues 4 … 148 (mod 729). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({4, 40, 85, 148} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)
/-- Block 2: residues 229 … 283 (mod 729). -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({229, 247, 274, 283} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)
/-- Block 3: residues 328 … 436 (mod 729). -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({328, 364, 391, 436} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)
/-- Block 4: residues 517 … 715 (mod 729). -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({517, 607, 679, 715} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a083863_R1.H1 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 729 = 4 ∨ n % 729 = 40 ∨ n % 729 = 85 ∨ n % 729 = 148 ∨ n % 729 = 229 ∨ n % 729 = 247 ∨ n % 729 = 274 ∨ n % 729 = 283 ∨ n % 729 = 328 ∨ n % 729 = 364 ∨ n % 729 = 391 ∨ n % 729 = 436 ∨ n % 729 = 517 ∨ n % 729 = 607 ∨ n % 729 = 679 ∨ n % 729 = 715 := by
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

end OMA.R_oeis_a083863_R1_H1_R1
