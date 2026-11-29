import OMAReductions.R_oeis_a087664_R1_H2_R1
import Mathlib

/-!
Reduction of oeis-a087664.R1.H2.R1.H2: split List residues mod 1024 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087664_R1_H2_R1_H2_R1

open OMA.S_oeis_a087664

/-- Block 1: residues 237 … 287 (mod 1024). -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([237, 261, 269, 271, 285, 287] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 2: residues 293 … 331 (mod 1024). -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([293, 295, 301, 311, 325, 331] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 3: residues 335 … 397 (mod 1024). -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([335, 345, 357, 389, 391, 397] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 4: residues 399 … 469 (mod 1024). -/
def H4 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([399, 421, 429, 431, 459, 469] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087664_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 1024 = 237 ∨ n % 1024 = 261 ∨ n % 1024 = 269 ∨ n % 1024 = 271 ∨ n % 1024 = 285 ∨ n % 1024 = 287 ∨ n % 1024 = 293 ∨ n % 1024 = 295 ∨ n % 1024 = 301 ∨ n % 1024 = 311 ∨ n % 1024 = 325 ∨ n % 1024 = 331 ∨ n % 1024 = 335 ∨ n % 1024 = 345 ∨ n % 1024 = 357 ∨ n % 1024 = 389 ∨ n % 1024 = 391 ∨ n % 1024 = 397 ∨ n % 1024 = 399 ∨ n % 1024 = 421 ∨ n % 1024 = 429 ∨ n % 1024 = 431 ∨ n % 1024 = 459 ∨ n % 1024 = 469 := by
    simpa [List.mem_cons, List.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])

end OMA.R_oeis_a087664_R1_H2_R1_H2_R1
