import OMAReductions.R_oeis_a247867_R1
import Mathlib

/-!
The twin primes k ≤ 1000 are listed below (in two halves); for each of them with 5 ≤ k an
explicit prime p with k ^ 3 ≤ p ^ 2 ≤ k ^ 2 * (k + 2) is given.
-/

namespace A247867Small

theorem twin_list : ∀ k : ℕ, k ≤ 1000 → k.Prime → (k + 2).Prime →
    k ∈ ([3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269] : List ℕ) ∨
    k ∈ ([281, 311, 347, 419, 431, 461, 521, 569, 599, 617, 641, 659, 809, 821, 827, 857, 881] : List ℕ) := by
  decide +kernel

end A247867Small

theorem OMA.solution : OMA.R_oeis_a247867_R1.H1 := by
  intro k hk h1 h2 h5
  have hmem := A247867Small.twin_list k hk h1 h2
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5501, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6469, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8581, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11897, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15329, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16921, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26153, by norm_num, by norm_num, by norm_num⟩
