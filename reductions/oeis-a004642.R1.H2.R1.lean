import OMAReductions.R_oeis_a004642_R1
import Mathlib

/-!
Reduction of oeis-a004642.R1.H2: split 64 residues mod 1458 into four blocks of sixteen.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a004642_R1_H2_R1

/-- Residues 15 … 393 (mod 1458). -/
def H1 : Prop := ∀ n : ℕ, 15 < n →
  n % 1458 ∈ [15, 45, 101, 135, 143, 153, 155, 159, 263, 267, 269, 299, 305, 315, 317, 393] → 0 ∈ Nat.digits 3 (2 ^ n)

/-- Residues 405 … 753 (mod 1458). -/
def H2 : Prop := ∀ n : ℕ, 15 < n →
  n % 1458 ∈ [405, 431, 459, 461, 501, 531, 575, 587, 645, 663, 717, 729, 731, 737, 749, 753] → 0 ∈ Nat.digits 3 (2 ^ n)

/-- Residues 755 … 1125 (mod 1458). -/
def H3 : Prop := ∀ n : ℕ, 15 < n →
  n % 1458 ∈ [755, 785, 801, 809, 855, 893, 915, 917, 945, 947, 969, 971, 1061, 1107, 1115, 1125] → 0 ∈ Nat.digits 3 (2 ^ n)

/-- Residues 1127 … 1457 (mod 1458). -/
def H4 : Prop := ∀ n : ℕ, 15 < n →
  n % 1458 ∈ [1127, 1149, 1203, 1215, 1217, 1223, 1277, 1289, 1295, 1341, 1365, 1377, 1379, 1401, 1455, 1457] → 0 ∈ Nat.digits 3 (2 ^ n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a004642_R1.H2 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 1458 = 15 ∨ n % 1458 = 45 ∨ n % 1458 = 101 ∨ n % 1458 = 135 ∨ n % 1458 = 143 ∨ n % 1458 = 153 ∨ n % 1458 = 155 ∨ n % 1458 = 159 ∨ n % 1458 = 263 ∨ n % 1458 = 267 ∨ n % 1458 = 269 ∨ n % 1458 = 299 ∨ n % 1458 = 305 ∨ n % 1458 = 315 ∨ n % 1458 = 317 ∨ n % 1458 = 393 ∨ n % 1458 = 405 ∨ n % 1458 = 431 ∨ n % 1458 = 459 ∨ n % 1458 = 461 ∨ n % 1458 = 501 ∨ n % 1458 = 531 ∨ n % 1458 = 575 ∨ n % 1458 = 587 ∨ n % 1458 = 645 ∨ n % 1458 = 663 ∨ n % 1458 = 717 ∨ n % 1458 = 729 ∨ n % 1458 = 731 ∨ n % 1458 = 737 ∨ n % 1458 = 749 ∨ n % 1458 = 753 ∨ n % 1458 = 755 ∨ n % 1458 = 785 ∨ n % 1458 = 801 ∨ n % 1458 = 809 ∨ n % 1458 = 855 ∨ n % 1458 = 893 ∨ n % 1458 = 915 ∨ n % 1458 = 917 ∨ n % 1458 = 945 ∨ n % 1458 = 947 ∨ n % 1458 = 969 ∨ n % 1458 = 971 ∨ n % 1458 = 1061 ∨ n % 1458 = 1107 ∨ n % 1458 = 1115 ∨ n % 1458 = 1125 ∨ n % 1458 = 1127 ∨ n % 1458 = 1149 ∨ n % 1458 = 1203 ∨ n % 1458 = 1215 ∨ n % 1458 = 1217 ∨ n % 1458 = 1223 ∨ n % 1458 = 1277 ∨ n % 1458 = 1289 ∨ n % 1458 = 1295 ∨ n % 1458 = 1341 ∨ n % 1458 = 1365 ∨ n % 1458 = 1377 ∨ n % 1458 = 1379 ∨ n % 1458 = 1401 ∨ n % 1458 = 1455 ∨ n % 1458 = 1457 := by
    simpa [List.mem_cons, List.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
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
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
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
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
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
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])

end OMA.R_oeis_a004642_R1_H2_R1
