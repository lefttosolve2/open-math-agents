import OMAReductions.R_oeis_a083863_R1
import Mathlib

/-!
Reduction of oeis-a083863.R1.H4: split Finset residues mod 729 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a083863_R1_H4_R1

/-- Block 1: residues 17 … 116 (mod 729). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({17, 35, 89, 116} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)
/-- Block 2: residues 170 … 332 (mod 729). -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({170, 260, 278, 332} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)
/-- Block 3: residues 395 … 476 (mod 729). -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({395, 413, 422, 476} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)
/-- Block 4: residues 602 … 719 (mod 729). -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({602, 638, 665, 719} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a083863_R1.H4 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 729 = 17 ∨ n % 729 = 35 ∨ n % 729 = 89 ∨ n % 729 = 116 ∨ n % 729 = 170 ∨ n % 729 = 260 ∨ n % 729 = 278 ∨ n % 729 = 332 ∨ n % 729 = 395 ∨ n % 729 = 413 ∨ n % 729 = 422 ∨ n % 729 = 476 ∨ n % 729 = 602 ∨ n % 729 = 638 ∨ n % 729 = 665 ∨ n % 729 = 719 := by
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

end OMA.R_oeis_a083863_R1_H4_R1
