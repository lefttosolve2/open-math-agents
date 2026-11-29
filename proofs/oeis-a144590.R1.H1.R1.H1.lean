import OMAReductions.R_oeis_a144590_R1_H1_R1

-- Step oeis-a144590.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a144590.R1.H1.R1
-- Credit: @josusanmartin
-- Each D = 8 n + 5 in range is (2 k + 1) ^ 2 + 4 r with r prime or a square for an explicit k found by search.

lemma oma_c1 : ∀ n : ℕ, 2 ≤ n → n ≤ 101 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨0, 5, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 9, by norm_num, Or.inr ⟨3, by norm_num⟩⟩
  · exact ⟨0, 11, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 13, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 13, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 17, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 19, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 19, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 23, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 25, by norm_num, Or.inr ⟨5, by norm_num⟩⟩
  · exact ⟨1, 25, by norm_num, Or.inr ⟨5, by norm_num⟩⟩
  · exact ⟨0, 29, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 31, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 31, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 29, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 37, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 37, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 41, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 43, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 43, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 47, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 49, by norm_num, Or.inr ⟨7, by norm_num⟩⟩
  · exact ⟨1, 49, by norm_num, Or.inr ⟨7, by norm_num⟩⟩
  · exact ⟨0, 53, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 53, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 37, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 59, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 61, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 61, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 59, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 67, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 67, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 71, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 73, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 73, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 71, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 79, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 81, by norm_num, Or.inr ⟨9, by norm_num⟩⟩
  · exact ⟨0, 83, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 83, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 81, by norm_num, Or.inr ⟨9, by norm_num⟩⟩
  · exact ⟨0, 89, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 89, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 81, by norm_num, Or.inr ⟨9, by norm_num⟩⟩
  · exact ⟨2, 89, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 97, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 97, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 101, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 103, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 103, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 107, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 97, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 121, by norm_num, Or.inr ⟨11, by norm_num⟩⟩
  · exact ⟨1, 121, by norm_num, Or.inr ⟨11, by norm_num⟩⟩
  · exact ⟨3, 113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 127, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 127, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 131, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 131, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 79, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 139, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 139, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 139, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 127, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 149, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 149, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 157, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 157, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 149, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 167, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 169, by norm_num, Or.inr ⟨13, by norm_num⟩⟩
  · exact ⟨1, 169, by norm_num, Or.inr ⟨13, by norm_num⟩⟩
  · exact ⟨0, 173, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 173, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 157, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 179, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 181, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 181, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 179, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 181, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 169, by norm_num, Or.inr ⟨13, by norm_num⟩⟩
  · exact ⟨0, 191, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 193, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 193, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 197, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 199, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 199, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 197, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c2 : ∀ n : ℕ, 102 ≤ n → n ≤ 201 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, 199, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 197, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 211, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 211, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 173, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 211, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 199, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 191, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 223, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 225, by norm_num, Or.inr ⟨15, by norm_num⟩⟩
  · exact ⟨0, 227, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 233, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 233, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 225, by norm_num, Or.inr ⟨15, by norm_num⟩⟩
  · exact ⟨0, 239, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 241, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 241, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 239, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 241, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 251, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 251, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 225, by norm_num, Or.inr ⟨15, by norm_num⟩⟩
  · exact ⟨0, 257, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 257, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 241, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 263, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 263, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 225, by norm_num, Or.inr ⟨15, by norm_num⟩⟩
  · exact ⟨0, 269, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 269, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 277, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 277, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 289, by norm_num, Or.inr ⟨17, by norm_num⟩⟩
  · exact ⟨1, 289, by norm_num, Or.inr ⟨17, by norm_num⟩⟩
  · exact ⟨0, 293, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 293, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 277, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 293, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 289, by norm_num, Or.inr ⟨17, by norm_num⟩⟩
  · exact ⟨4, 283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 293, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 311, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 313, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 313, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 317, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 317, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 211, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 317, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 313, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 317, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 293, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 337, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 337, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 311, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 337, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 289, by norm_num, Or.inr ⟨17, by norm_num⟩⟩
  · exact ⟨0, 347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 353, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 353, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 337, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 359, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 361, by norm_num, Or.inr ⟨19, by norm_num⟩⟩
  · exact ⟨1, 361, by norm_num, Or.inr ⟨19, by norm_num⟩⟩
  · exact ⟨2, 359, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 367, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 367, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 359, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 379, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 379, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 383, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 383, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 367, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 397, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 397, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 401, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 401, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c3 : ∀ n : ℕ, 202 ≤ n → n ≤ 301 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨7, 349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 401, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 409, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 409, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 401, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 409, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 397, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 419, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 421, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 421, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 419, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 421, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 409, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 431, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 431, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 439, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 441, by norm_num, Or.inr ⟨21, by norm_num⟩⟩
  · exact ⟨0, 443, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 443, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 441, by norm_num, Or.inr ⟨21, by norm_num⟩⟩
  · exact ⟨0, 449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 441, by norm_num, Or.inr ⟨21, by norm_num⟩⟩
  · exact ⟨2, 449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 461, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 463, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 463, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 467, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 467, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 441, by norm_num, Or.inr ⟨21, by norm_num⟩⟩
  · exact ⟨2, 467, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 463, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 479, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 479, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 463, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 479, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 487, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 487, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 439, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 487, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 509, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 509, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 509, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 487, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 529, by norm_num, Or.inr ⟨23, by norm_num⟩⟩
  · exact ⟨1, 529, by norm_num, Or.inr ⟨23, by norm_num⟩⟩
  · exact ⟨3, 521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 529, by norm_num, Or.inr ⟨23, by norm_num⟩⟩
  · exact ⟨19, 157, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 509, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 541, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 541, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 541, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 563, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 563, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 569, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 569, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 577, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 577, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 569, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 577, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 529, by norm_num, Or.inr ⟨23, by norm_num⟩⟩
  · exact ⟨0, 587, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 587, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 593, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 593, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 577, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 599, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 601, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 601, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c4 : ∀ n : ℕ, 302 ≤ n → n ≤ 401 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, 599, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 607, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 607, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 599, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 613, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 613, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 617, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 619, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 619, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 617, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 625, by norm_num, Or.inr ⟨25, by norm_num⟩⟩
  · exact ⟨1, 625, by norm_num, Or.inr ⟨25, by norm_num⟩⟩
  · exact ⟨3, 617, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 631, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 631, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 593, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 631, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 619, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 641, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 643, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 643, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 647, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 647, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 631, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 653, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 653, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 601, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 661, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 661, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 661, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 613, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 673, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 673, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 677, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 677, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 661, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 683, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 683, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 631, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 683, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 683, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 643, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 661, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 613, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 729, by norm_num, Or.inr ⟨27, by norm_num⟩⟩
  · exact ⟨1, 729, by norm_num, Or.inr ⟨27, by norm_num⟩⟩
  · exact ⟨0, 733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 647, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 739, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 739, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 743, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 743, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 743, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 751, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 751, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 743, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 757, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 757, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 761, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 761, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 761, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 769, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 769, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 773, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 773, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 757, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 773, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 769, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 773, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 787, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 787, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 761, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 787, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 739, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 797, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 797, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 729, by norm_num, Or.inr ⟨27, by norm_num⟩⟩
  · exact ⟨2, 797, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c5 : ∀ n : ℕ, 402 ≤ n → n ≤ 501 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨8, 733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 787, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 809, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 811, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 811, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 809, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 811, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 729, by norm_num, Or.inr ⟨27, by norm_num⟩⟩
  · exact ⟨0, 821, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 827, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 829, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 829, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 827, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 829, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 839, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 841, by norm_num, Or.inr ⟨29, by norm_num⟩⟩
  · exact ⟨1, 841, by norm_num, Or.inr ⟨29, by norm_num⟩⟩
  · exact ⟨2, 839, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 841, by norm_num, Or.inr ⟨29, by norm_num⟩⟩
  · exact ⟨4, 829, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 839, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 853, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 853, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 859, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 859, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 811, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 859, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 853, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 883, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 883, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 887, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 887, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 887, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 883, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 887, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 883, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 911, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 911, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 859, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 911, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 919, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 919, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 911, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 919, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 929, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 929, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 929, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 937, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 937, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 941, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 941, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 673, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 947, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 947, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 841, by norm_num, Or.inr ⟨29, by norm_num⟩⟩
  · exact ⟨0, 953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 937, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 961, by norm_num, Or.inr ⟨31, by norm_num⟩⟩
  · exact ⟨1, 961, by norm_num, Or.inr ⟨31, by norm_num⟩⟩
  · exact ⟨3, 953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 971, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 971, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 919, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 977, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 977, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 961, by norm_num, Or.inr ⟨31, by norm_num⟩⟩
  · exact ⟨0, 983, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 983, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 983, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 991, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 991, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 983, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 997, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 997, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 971, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 997, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c6 : ∀ n : ℕ, 502 ≤ n → n ≤ 601 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨13, 823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 977, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1009, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1009, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1013, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1013, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 997, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1021, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1021, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1021, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1009, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1031, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1033, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1033, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1031, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1031, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 991, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1049, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1049, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1061, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1063, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1063, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1061, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1061, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1021, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1049, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1063, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 1013, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1087, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1089, by norm_num, Or.inr ⟨33, by norm_num⟩⟩
  · exact ⟨0, 1091, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1093, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1093, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1097, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1097, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1089, by norm_num, Or.inr ⟨33, by norm_num⟩⟩
  · exact ⟨0, 1103, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1103, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1087, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1093, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1117, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1117, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1123, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1123, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1097, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1103, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1117, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1123, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 1103, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1117, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 1089, by norm_num, Or.inr ⟨33, by norm_num⟩⟩
  · exact ⟨0, 1163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 787, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1171, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1171, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1171, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1123, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1181, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1181, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1187, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1187, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1171, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1193, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1193, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1087, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1193, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1201, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1201, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c7 : ∀ n : ℕ, 602 ≤ n → n ≤ 701 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨3, 1193, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1201, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1181, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1213, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1213, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1201, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1223, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1225, by norm_num, Or.inr ⟨35, by norm_num⟩⟩
  · exact ⟨1, 1225, by norm_num, Or.inr ⟨35, by norm_num⟩⟩
  · exact ⟨0, 1229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1231, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1231, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1225, by norm_num, Or.inr ⟨35, by norm_num⟩⟩
  · exact ⟨5, 1217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1249, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1249, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1223, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1249, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1259, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1259, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1259, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1249, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1259, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 1231, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 1093, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1277, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1279, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1279, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1231, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1289, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1291, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1291, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1289, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1301, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1303, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1303, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1291, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1303, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1319, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1321, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1321, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1319, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1327, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1327, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1319, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1327, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1279, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1327, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1321, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 1301, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 1303, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1327, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1319, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1321, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 1283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1327, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1303, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1361, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1361, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 1093, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1367, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1369, by norm_num, Or.inr ⟨37, by norm_num⟩⟩
  · exact ⟨1, 1369, by norm_num, Or.inr ⟨37, by norm_num⟩⟩
  · exact ⟨0, 1373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1321, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1381, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1381, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1381, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1369, by norm_num, Or.inr ⟨37, by norm_num⟩⟩
  · exact ⟨5, 1361, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1381, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 1213, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1367, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1399, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1399, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1373, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c8 : ∀ n : ℕ, 702 ≤ n → n ≤ 801 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, 1399, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1409, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1409, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1303, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1409, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1361, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1399, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1409, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1427, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1429, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1429, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1381, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1439, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1439, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1439, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1447, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1447, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1453, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1453, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1447, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1439, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1471, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1471, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 1433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1471, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1481, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1487, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1489, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1489, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1493, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1493, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 1225, by norm_num, Or.inr ⟨35, by norm_num⟩⟩
  · exact ⟨0, 1499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1487, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1489, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1511, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1511, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1511, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1521, by norm_num, Or.inr ⟨39, by norm_num⟩⟩
  · exact ⟨0, 1523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1521, by norm_num, Or.inr ⟨39, by norm_num⟩⟩
  · exact ⟨2, 1523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1531, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1531, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1531, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1521, by norm_num, Or.inr ⟨39, by norm_num⟩⟩
  · exact ⟨0, 1543, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1543, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨15, 1307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1549, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1549, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1553, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1553, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1447, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1559, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1559, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1543, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1559, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1567, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1567, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 1303, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1579, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1579, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1567, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1579, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 1521, by norm_num, Or.inr ⟨39, by norm_num⟩⟩
  · exact ⟨3, 1583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1597, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1597, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1601, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1601, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c9 : ∀ n : ℕ, 802 ≤ n → n ≤ 901 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨7, 1549, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1607, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1609, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1609, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1613, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1613, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1597, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1619, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1619, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1627, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1627, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1619, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1627, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1579, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 1489, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1627, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1597, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 1613, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 1619, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1663, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1663, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1667, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1669, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1669, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1667, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1669, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1667, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1681, by norm_num, Or.inr ⟨41, by norm_num⟩⟩
  · exact ⟨1, 1681, by norm_num, Or.inr ⟨41, by norm_num⟩⟩
  · exact ⟨8, 1613, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1681, by norm_num, Or.inr ⟨41, by norm_num⟩⟩
  · exact ⟨4, 1669, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 1619, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1693, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1693, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1697, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1699, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1699, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1697, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1699, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1597, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1693, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1697, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1699, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1721, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1723, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1723, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1721, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1723, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1681, by norm_num, Or.inr ⟨41, by norm_num⟩⟩
  · exact ⟨2, 1733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1747, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1747, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1721, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1753, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1753, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 1667, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1759, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1759, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1759, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1747, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 1697, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1759, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1753, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 1733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1777, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1777, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 1709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1783, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1783, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1787, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1787, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1777, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1787, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1801, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c10 : ∀ n : ℕ, 902 ≤ n → n ≤ 1001 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨8, 1733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1811, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1811, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1759, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1811, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨17, 1521, by norm_num, Or.inr ⟨39, by norm_num⟩⟩
  · exact ⟨2, 1823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1831, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1831, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1831, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1783, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 1811, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1831, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1847, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1849, by norm_num, Or.inr ⟨43, by norm_num⟩⟩
  · exact ⟨1, 1849, by norm_num, Or.inr ⟨43, by norm_num⟩⟩
  · exact ⟨2, 1847, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1849, by norm_num, Or.inr ⟨43, by norm_num⟩⟩
  · exact ⟨7, 1801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1847, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 1823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1867, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1867, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1871, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1873, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1873, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1867, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1889, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1889, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1873, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1889, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1901, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1901, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1849, by norm_num, Or.inr ⟨43, by norm_num⟩⟩
  · exact ⟨0, 1907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1913, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1913, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1913, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1901, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1867, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1913, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1873, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1931, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1933, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1933, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1931, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1933, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1831, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1931, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1933, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 1567, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1949, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1951, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1951, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1949, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1951, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1849, by norm_num, Or.inr ⟨43, by norm_num⟩⟩
  · exact ⟨3, 1949, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1951, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 1783, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 1877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1949, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1951, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1973, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1973, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1867, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1979, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1979, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1873, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 1979, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1987, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1987, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 1979, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1993, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1993, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1997, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 1999, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 1999, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2003, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c11 : ∀ n : ℕ, 1002 ≤ n → n ≤ 1101 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, 2003, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 1987, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2003, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2003, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2017, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2017, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 1979, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2017, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2025, by norm_num, Or.inr ⟨45, by norm_num⟩⟩
  · exact ⟨0, 2027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2029, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2029, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2029, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2025, by norm_num, Or.inr ⟨45, by norm_num⟩⟩
  · exact ⟨0, 2039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 1987, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2029, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2053, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2053, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2053, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 1951, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2063, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2063, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 2025, by norm_num, Or.inr ⟨45, by norm_num⟩⟩
  · exact ⟨0, 2069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2053, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 1987, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 1699, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2081, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2083, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2083, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2087, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2089, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2089, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2087, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2089, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 2025, by norm_num, Or.inr ⟨45, by norm_num⟩⟩
  · exact ⟨0, 2099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2083, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2087, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2089, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2111, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2111, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2111, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2017, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2131, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2131, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2141, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2143, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2143, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2141, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2143, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2131, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2161, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2161, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2161, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2141, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2161, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 1993, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 2087, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2179, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2179, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2179, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2131, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 2099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2179, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 2153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2141, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2179, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 2129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2203, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c12 : ∀ n : ℕ, 1102 ≤ n → n ≤ 1201 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, 2203, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2207, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2209, by norm_num, Or.inr ⟨47, by norm_num⟩⟩
  · exact ⟨1, 2209, by norm_num, Or.inr ⟨47, by norm_num⟩⟩
  · exact ⟨0, 2213, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2213, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2161, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2213, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2213, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2209, by norm_num, Or.inr ⟨47, by norm_num⟩⟩
  · exact ⟨9, 2141, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2179, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2239, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2239, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2243, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2243, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2243, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2251, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2251, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2243, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2251, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2239, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨11, 2129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2251, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2209, by norm_num, Or.inr ⟨47, by norm_num⟩⟩
  · exact ⟨0, 2267, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2269, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2269, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2273, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2273, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2273, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2273, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2287, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2287, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨14, 2081, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2293, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2293, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2293, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2287, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2311, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2311, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2311, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2209, by norm_num, Or.inr ⟨47, by norm_num⟩⟩
  · exact ⟨3, 2309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2311, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2269, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2311, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2339, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2341, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2341, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2339, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2351, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2351, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 2083, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2357, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2357, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2341, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2357, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2357, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2371, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2371, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 2333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2377, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2377, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2381, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2383, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2383, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2381, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2393, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2393, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2377, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2399, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2401, by norm_num, Or.inr ⟨49, by norm_num⟩⟩
  · exact ⟨1, 2401, by norm_num, Or.inr ⟨49, by norm_num⟩⟩

lemma oma_c13 : ∀ n : ℕ, 1202 ≤ n → n ≤ 1301 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, 2399, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2401, by norm_num, Or.inr ⟨49, by norm_num⟩⟩
  · exact ⟨4, 2389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2411, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2411, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 2143, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2401, by norm_num, Or.inr ⟨49, by norm_num⟩⟩
  · exact ⟨0, 2423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2371, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2411, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2377, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2437, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2437, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2441, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2441, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2447, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2447, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2341, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2447, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2399, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2437, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 2281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2467, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2467, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2371, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2467, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 2401, by norm_num, Or.inr ⟨49, by norm_num⟩⟩
  · exact ⟨4, 2473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 2423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 2459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2401, by norm_num, Or.inr ⟨49, by norm_num⟩⟩
  · exact ⟨8, 2441, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 2137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 2477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨11, 2393, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2531, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2531, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨22, 2029, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2531, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2539, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2539, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2543, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2543, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2437, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2549, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2551, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2551, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2549, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2549, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 2383, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 2477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2551, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2543, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 2503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2579, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2579, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2579, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 2209, by norm_num, Or.inr ⟨47, by norm_num⟩⟩
  · exact ⟨0, 2591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2593, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2593, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2593, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2601, by norm_num, Or.inr ⟨51, by norm_num⟩⟩
  · exact ⟨1, 2601, by norm_num, Or.inr ⟨51, by norm_num⟩⟩

lemma oma_c14 : ∀ n : ℕ, 1302 ≤ n → n ≤ 1401 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨3, 2593, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2601, by norm_num, Or.inr ⟨51, by norm_num⟩⟩
  · exact ⟨0, 2609, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2609, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2601, by norm_num, Or.inr ⟨51, by norm_num⟩⟩
  · exact ⟨2, 2609, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2617, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2617, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨24, 2025, by norm_num, Or.inr ⟨45, by norm_num⟩⟩
  · exact ⟨2, 2621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2617, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2601, by norm_num, Or.inr ⟨51, by norm_num⟩⟩
  · exact ⟨0, 2633, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2633, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2617, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2633, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 2601, by norm_num, Or.inr ⟨51, by norm_num⟩⟩
  · exact ⟨3, 2633, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2647, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2647, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2647, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 2473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2663, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2663, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2647, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2663, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2671, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2671, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2663, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2677, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2677, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 2609, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2683, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2683, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2687, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2689, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2689, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2693, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2693, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2677, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2699, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2699, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2683, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2699, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2707, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2707, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2711, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2713, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2713, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2711, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2711, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2707, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2729, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2731, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2731, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2729, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2731, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2689, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2749, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2749, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2753, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2753, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2647, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2753, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2749, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2707, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2753, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2767, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2767, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2767, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2777, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2777, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2671, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2777, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2729, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2767, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2791, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2791, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2797, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2797, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2803, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c15 : ∀ n : ℕ, 1402 ≤ n → n ≤ 1501 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, 2803, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2809, by norm_num, Or.inr ⟨53, by norm_num⟩⟩
  · exact ⟨1, 2809, by norm_num, Or.inr ⟨53, by norm_num⟩⟩
  · exact ⟨3, 2801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2809, by norm_num, Or.inr ⟨53, by norm_num⟩⟩
  · exact ⟨4, 2797, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2819, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2819, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2803, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2819, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2797, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2809, by norm_num, Or.inr ⟨53, by norm_num⟩⟩
  · exact ⟨3, 2819, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2837, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2837, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2731, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2843, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2843, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2791, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2843, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2843, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2809, by norm_num, Or.inr ⟨53, by norm_num⟩⟩
  · exact ⟨2, 2861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 2833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 2503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2887, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2887, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2887, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 2713, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2897, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2897, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2791, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2903, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2903, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2887, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2909, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2909, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2909, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2917, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2917, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2909, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2917, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨28, 2113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2927, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2927, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 2749, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2927, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2917, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2939, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2939, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2887, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2939, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2927, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 2767, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2939, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2957, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2957, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2963, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2963, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2969, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2971, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 2971, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2969, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 2971, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 2797, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2969, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 2971, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 2803, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2957, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2969, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 2971, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 2963, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 2953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 2887, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 2999, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3001, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3001, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c16 : ∀ n : ℕ, 1502 ≤ n → n ≤ 1601 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, 2999, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3001, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 2953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 2833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3023, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3025, by norm_num, Or.inr ⟨55, by norm_num⟩⟩
  · exact ⟨1, 3025, by norm_num, Or.inr ⟨55, by norm_num⟩⟩
  · exact ⟨2, 3023, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3025, by norm_num, Or.inr ⟨55, by norm_num⟩⟩
  · exact ⟨13, 2851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3023, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3037, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3037, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3041, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3041, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3025, by norm_num, Or.inr ⟨55, by norm_num⟩⟩
  · exact ⟨2, 3041, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3049, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3049, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3041, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3049, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3037, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 2969, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3061, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3061, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3023, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3067, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3067, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3041, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3067, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨15, 2837, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3083, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3083, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3067, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3089, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3089, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3037, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3089, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3067, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3089, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3083, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3049, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨14, 2897, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3083, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3061, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3119, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3119, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3119, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3089, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3037, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 2971, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 3083, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3137, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3049, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3119, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3167, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3169, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3169, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3167, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3169, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3167, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3181, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3181, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨17, 2879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3187, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3187, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3191, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3191, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨22, 2689, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3191, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3187, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3181, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3203, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c17 : ∀ n : ℕ, 1602 ≤ n → n ≤ 1701 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, 3203, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3187, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3209, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3209, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 2833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3209, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3169, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3209, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3187, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3203, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3249, by norm_num, Or.inr ⟨57, by norm_num⟩⟩
  · exact ⟨0, 3251, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3253, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3253, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3257, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3259, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3259, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3257, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3259, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 2887, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3257, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 3203, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3259, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3251, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3257, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3259, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3251, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3253, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3187, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3299, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3301, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3301, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3299, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3299, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3313, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3313, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨17, 3011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3319, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3319, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3323, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3323, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3329, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3329, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3319, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3329, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3343, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3343, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3343, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3301, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3359, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3361, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3361, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3359, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3361, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3313, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3371, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3371, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3361, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3371, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3391, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3391, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3391, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3343, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3391, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c18 : ∀ n : ℕ, 1702 ≤ n → n ≤ 1801 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨12, 3249, by norm_num, Or.inr ⟨57, by norm_num⟩⟩
  · exact ⟨0, 3407, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3407, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3391, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3413, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3413, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3361, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3413, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3391, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3313, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3413, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3407, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3407, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3413, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3391, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3461, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3463, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3463, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3467, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3469, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3469, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3467, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3469, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3467, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3481, by norm_num, Or.inr ⟨59, by norm_num⟩⟩
  · exact ⟨1, 3481, by norm_num, Or.inr ⟨59, by norm_num⟩⟩
  · exact ⟨8, 3413, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3481, by norm_num, Or.inr ⟨59, by norm_num⟩⟩
  · exact ⟨4, 3469, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 3313, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨22, 3001, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3467, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3511, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3511, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 3359, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3517, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3517, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3517, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3469, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3527, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3529, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3529, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3533, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3533, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3517, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3539, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3541, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3541, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3539, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3539, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3559, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3559, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3559, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3533, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3559, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3593, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3593, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3541, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3593, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3583, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c19 : ∀ n : ℕ, 1802 ≤ n → n ≤ 1901 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨3, 3593, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3607, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3607, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3613, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3613, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3617, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3617, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3511, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3623, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3623, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3607, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3623, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3631, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3631, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3623, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨18, 3299, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3643, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3643, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3617, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3643, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3631, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3623, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3643, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3643, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3613, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3671, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3673, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3673, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3677, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3677, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3677, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3673, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3631, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3677, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 3623, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3697, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3697, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 3433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3697, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3721, by norm_num, Or.inr ⟨61, by norm_num⟩⟩
  · exact ⟨1, 3721, by norm_num, Or.inr ⟨61, by norm_num⟩⟩
  · exact ⟨2, 3719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 3581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3739, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3739, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3739, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3739, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨11, 3623, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3739, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3761, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3761, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3767, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3769, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3769, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3767, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3769, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3721, by norm_num, Or.inr ⟨61, by norm_num⟩⟩
  · exact ⟨0, 3779, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3779, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3779, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3767, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3769, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3779, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3797, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3797, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3803, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c20 : ∀ n : ℕ, 1902 ≤ n → n ≤ 2001 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, 3803, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3697, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3803, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3769, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3803, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3797, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3821, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3821, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3721, by norm_num, Or.inr ⟨61, by norm_num⟩⟩
  · exact ⟨0, 3833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3727, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3821, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3847, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3847, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3853, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3853, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3853, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 3481, by norm_num, Or.inr ⟨59, by norm_num⟩⟩
  · exact ⟨0, 3863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3847, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3853, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 3613, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3889, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3889, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3889, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨11, 3767, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3889, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 3847, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3911, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3911, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 3733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3917, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3919, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3919, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3923, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3923, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3929, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3931, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3931, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3929, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3931, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3919, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3929, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3943, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3943, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3947, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3947, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3931, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3947, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3943, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3847, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3947, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3931, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3943, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3923, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3969, by norm_num, Or.inr ⟨63, by norm_num⟩⟩
  · exact ⟨1, 3969, by norm_num, Or.inr ⟨63, by norm_num⟩⟩
  · exact ⟨2, 3967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 3969, by norm_num, Or.inr ⟨63, by norm_num⟩⟩
  · exact ⟨5, 3947, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 3969, by norm_num, Or.inr ⟨63, by norm_num⟩⟩
  · exact ⟨8, 3911, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3943, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 3967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 3989, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 3989, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 3721, by norm_num, Or.inr ⟨61, by norm_num⟩⟩
  · exact ⟨2, 3989, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 3969, by norm_num, Or.inr ⟨63, by norm_num⟩⟩
  · exact ⟨0, 4001, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4003, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c21 : ∀ n : ℕ, 2002 ≤ n → n ≤ 2101 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, 4003, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4007, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4007, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 3969, by norm_num, Or.inr ⟨63, by norm_num⟩⟩
  · exact ⟨0, 4013, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4013, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 3907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4021, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4021, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 3853, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4007, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4021, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4013, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4003, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4049, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4049, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4049, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 3793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 3911, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4073, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4073, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 3907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4091, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4093, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4093, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4091, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4091, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4111, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4111, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4073, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4111, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4091, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4111, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 3969, by norm_num, Or.inr ⟨63, by norm_num⟩⟩
  · exact ⟨0, 4127, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4133, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4133, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4139, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4139, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨22, 3637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4139, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4127, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4139, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4157, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4159, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4159, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4157, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4159, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4111, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4157, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4159, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4133, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4177, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4177, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4139, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4177, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4157, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4177, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 3919, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨18, 3851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4177, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4157, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4201, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4201, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c22 : ∀ n : ℕ, 2102 ≤ n → n ≤ 2201 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨8, 4133, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4201, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4211, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4211, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4159, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4219, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4219, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4225, by norm_num, Or.inr ⟨65, by norm_num⟩⟩
  · exact ⟨1, 4225, by norm_num, Or.inr ⟨65, by norm_num⟩⟩
  · exact ⟨0, 4229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4231, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4231, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4231, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4219, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4241, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4243, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4243, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4241, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4243, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4231, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4253, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4253, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4201, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4259, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4261, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4261, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4259, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4261, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4159, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4273, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4273, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4273, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4261, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4231, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4289, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4289, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4273, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4289, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4289, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨31, 3313, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 4217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4201, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4273, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4289, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 4231, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 4051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4327, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4327, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4289, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4327, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4225, by norm_num, Or.inr ⟨65, by norm_num⟩⟩
  · exact ⟨0, 4337, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4339, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4339, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4337, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4339, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4327, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4357, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4357, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4363, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4363, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4337, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4363, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4261, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4357, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4339, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4363, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4357, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨20, 3969, by norm_num, Or.inr ⟨63, by norm_num⟩⟩
  · exact ⟨0, 4391, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4391, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4339, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4397, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4397, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 4219, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4397, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c23 : ∀ n : ℕ, 2202 ≤ n → n ≤ 2301 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨6, 4363, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4409, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4409, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4357, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4409, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4397, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4363, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4421, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4421, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 4159, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4421, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4327, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4409, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4441, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4441, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 4373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4447, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4447, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 4273, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4441, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4463, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4463, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4447, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4463, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4363, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4463, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4423, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4481, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4481, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4489, by norm_num, Or.inr ⟨67, by norm_num⟩⟩
  · exact ⟨1, 4489, by norm_num, Or.inr ⟨67, by norm_num⟩⟩
  · exact ⟨0, 4493, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4493, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4441, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4493, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4489, by norm_num, Or.inr ⟨67, by norm_num⟩⟩
  · exact ⟨4, 4483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4493, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4507, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4507, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4481, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4513, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4513, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4517, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4519, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4519, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4507, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4519, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4513, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4517, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4519, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 4451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4489, by norm_num, Or.inr ⟨67, by norm_num⟩⟩
  · exact ⟨0, 4547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4549, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4549, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4549, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4447, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4561, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4561, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4523, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4567, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4567, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 4481, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4567, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4519, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4567, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4561, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4567, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4597, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4597, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨14, 4391, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4603, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c24 : ∀ n : ℕ, 2302 ≤ n → n ≤ 2401 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, 4603, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 4517, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4603, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4603, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4597, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 4547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4583, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4519, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨14, 4421, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4621, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 4363, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4639, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4639, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4643, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4643, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4649, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4651, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4651, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4649, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4649, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4663, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4663, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4663, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4651, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4673, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4673, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4679, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4679, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4663, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4679, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 4507, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4639, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4679, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4651, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 4561, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4663, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4721, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4723, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4723, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4721, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4729, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4729, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 4357, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4729, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4723, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4729, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4751, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4751, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 4483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4751, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4759, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4761, by norm_num, Or.inr ⟨69, by norm_num⟩⟩
  · exact ⟨1, 4761, by norm_num, Or.inr ⟨69, by norm_num⟩⟩
  · exact ⟨2, 4759, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4761, by norm_num, Or.inr ⟨69, by norm_num⟩⟩
  · exact ⟨9, 4679, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4759, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4761, by norm_num, Or.inr ⟨69, by norm_num⟩⟩
  · exact ⟨6, 4733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4721, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4759, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4761, by norm_num, Or.inr ⟨69, by norm_num⟩⟩
  · exact ⟨0, 4783, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4783, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4787, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨34, 3607, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4799, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4801, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c25 : ∀ n : ℕ, 2402 ≤ n → n ≤ 2501 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, 4799, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4799, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4813, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4813, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4817, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4817, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4817, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4813, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 4447, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4817, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4831, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4831, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4831, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4783, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4799, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4831, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4817, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4831, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨11, 4721, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4813, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4817, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 4793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4813, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4871, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4871, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 4603, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 4813, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4831, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4889, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4889, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4783, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4889, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4789, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4889, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4903, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4903, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4877, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4909, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4909, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 4871, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4909, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4919, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4919, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4903, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4919, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4871, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4909, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4931, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4933, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4933, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4937, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4937, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 4831, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4943, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4943, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 4567, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4943, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4951, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4951, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4943, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4957, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4957, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4931, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4957, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4909, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4969, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4969, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4973, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4973, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4957, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 4973, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4969, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 4801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 4973, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4987, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4987, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 4919, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4993, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4993, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 4967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 4999, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 4999, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5003, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c26 : ∀ n : ℕ, 2502 ≤ n → n ≤ 2601 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, 5003, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4987, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5009, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5009, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 4999, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5021, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5023, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5023, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5021, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5023, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5021, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5023, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 4657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5041, by norm_num, Or.inr ⟨71, by norm_num⟩⟩
  · exact ⟨1, 5041, by norm_num, Or.inr ⟨71, by norm_num⟩⟩
  · exact ⟨2, 5039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5041, by norm_num, Or.inr ⟨71, by norm_num⟩⟩
  · exact ⟨7, 4993, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 4999, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5059, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5059, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5059, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5059, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 4801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 5003, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5077, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5077, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5081, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5081, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 4903, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5087, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5087, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 4909, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5087, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5077, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5101, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5101, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5107, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5107, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5087, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5119, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5119, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5081, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5119, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5107, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5119, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨11, 5003, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5107, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5119, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨22, 4639, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5147, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5147, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5041, by norm_num, Or.inr ⟨71, by norm_num⟩⟩
  · exact ⟨0, 5153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5101, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5119, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5107, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5167, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5167, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5171, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5171, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5119, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5171, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5179, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5179, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5171, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5179, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5167, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5189, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5189, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5189, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5197, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5197, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5189, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5197, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c27 : ∀ n : ℕ, 2602 ≤ n → n ≤ 2701 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨13, 5023, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 5051, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5209, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5209, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5171, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5209, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5197, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5189, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5209, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5167, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 5153, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5227, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5227, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5231, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5233, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5233, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5059, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5233, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5227, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5231, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5233, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 5099, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5077, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5261, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5261, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5209, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5261, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5227, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 4999, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5273, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5273, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5167, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5279, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5279, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5233, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5279, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5303, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5303, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5197, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 5041, by norm_num, Or.inr ⟨71, by norm_num⟩⟩
  · exact ⟨2, 5309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5209, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5323, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5323, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5329, by norm_num, Or.inr ⟨73, by norm_num⟩⟩
  · exact ⟨1, 5329, by norm_num, Or.inr ⟨73, by norm_num⟩⟩
  · exact ⟨0, 5333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5329, by norm_num, Or.inr ⟨73, by norm_num⟩⟩
  · exact ⟨4, 5323, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5351, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5351, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨31, 4363, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5351, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5179, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5351, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5323, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 5297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5351, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 5101, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5323, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5381, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5381, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5329, by norm_num, Or.inr ⟨73, by norm_num⟩⟩
  · exact ⟨0, 5387, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5387, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5281, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5393, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5393, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨64, 1237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5399, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5399, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5347, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c28 : ∀ n : ℕ, 2702 ≤ n → n ≤ 2801 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, 5399, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5407, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5407, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5399, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5413, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5413, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5419, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5419, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5419, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5407, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5431, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5431, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5393, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5437, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5437, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5441, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5443, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5443, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5441, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5441, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5437, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5443, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 5393, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5437, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5471, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5471, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5419, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5479, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5479, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5431, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5479, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5437, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5479, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5501, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5507, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5507, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5329, by norm_num, Or.inr ⟨73, by norm_num⟩⟩
  · exact ⟨2, 5507, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5407, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5519, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5519, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5527, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5527, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5531, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5531, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5479, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5531, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5527, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5531, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5527, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5519, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5531, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5443, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 5483, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5531, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5563, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5563, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 5477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5569, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5569, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5573, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5573, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5573, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5573, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5569, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5413, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5569, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5591, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c29 : ∀ n : ℕ, 2802 ≤ n → n ≤ 2901 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨6, 5563, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 5227, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 5519, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5557, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5573, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 5527, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5563, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5623, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5625, by norm_num, Or.inr ⟨75, by norm_num⟩⟩
  · exact ⟨1, 5625, by norm_num, Or.inr ⟨75, by norm_num⟩⟩
  · exact ⟨2, 5623, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5625, by norm_num, Or.inr ⟨75, by norm_num⟩⟩
  · exact ⟨6, 5591, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5623, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5625, by norm_num, Or.inr ⟨75, by norm_num⟩⟩
  · exact ⟨0, 5639, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5641, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5641, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5639, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5647, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5647, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5651, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5653, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5653, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5647, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5669, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5669, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5653, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5669, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5669, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5683, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5683, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5657, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5689, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5689, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5693, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5693, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5641, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5693, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5693, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5689, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5711, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5711, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5717, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5717, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5717, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5683, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 5347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5717, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5711, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5623, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5693, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5737, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5737, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5743, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5743, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5749, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5749, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5749, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5737, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5717, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5749, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5743, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 5693, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5737, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5749, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5741, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5743, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 5503, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨17, 5471, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5779, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5779, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5783, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5783, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 5407, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5783, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5791, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5791, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5783, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5791, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5779, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5801, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c30 : ∀ n : ℕ, 2902 ≤ n → n ≤ 3001 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨7, 5749, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5807, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5807, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5791, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5813, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5813, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 5437, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5813, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5821, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5821, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5813, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5827, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5827, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5801, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5827, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5779, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5807, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5839, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5839, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5843, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5843, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5827, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5849, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5849, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5861, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5683, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5867, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5869, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5869, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5867, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5869, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5869, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5839, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5897, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5897, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5903, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5903, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5903, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5903, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5897, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5737, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5879, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5923, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5923, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5927, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5929, by norm_num, Or.inr ⟨77, by norm_num⟩⟩
  · exact ⟨1, 5929, by norm_num, Or.inr ⟨77, by norm_num⟩⟩
  · exact ⟨2, 5927, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5929, by norm_num, Or.inr ⟨77, by norm_num⟩⟩
  · exact ⟨7, 5881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5939, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5939, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5923, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5939, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5927, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5929, by norm_num, Or.inr ⟨77, by norm_num⟩⟩
  · exact ⟨3, 5939, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5927, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5851, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 5807, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 5939, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5929, by norm_num, Or.inr ⟨77, by norm_num⟩⟩
  · exact ⟨4, 5953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 5903, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5867, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5923, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 5981, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5981, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 5929, by norm_num, Or.inr ⟨77, by norm_num⟩⟩
  · exact ⟨0, 5987, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 5987, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5881, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 5987, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 5953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨25, 5347, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 5987, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 5981, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5821, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c31 : ∀ n : ℕ, 3002 ≤ n → n ≤ 3101 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨12, 5849, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6007, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6007, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 5743, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6007, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5839, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 5953, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6007, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6029, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6029, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 5923, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6029, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6037, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6037, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6029, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6043, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6043, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6047, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6047, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5869, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6053, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6053, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6037, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6053, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨11, 5929, by norm_num, Or.inr ⟨77, by norm_num⟩⟩
  · exact ⟨4, 6043, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6053, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6067, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6067, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 6029, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6073, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6073, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6047, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6053, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6067, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6089, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6091, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6091, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6089, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6091, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6101, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6101, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 5923, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6101, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6089, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6091, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 6007, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6113, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6073, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6131, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6133, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6133, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6131, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6133, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6143, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6143, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6091, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6143, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6143, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 5779, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6131, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 6011, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6173, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6173, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6173, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6173, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6131, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6133, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 6101, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6173, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 5923, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6197, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6199, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6199, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6203, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c32 : ∀ n : ℕ, 3102 ≤ n → n ≤ 3201 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, 6203, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6203, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6211, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6211, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6203, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 6043, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6217, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 6197, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6241, by norm_num, Or.inr ⟨79, by norm_num⟩⟩
  · exact ⟨1, 6241, by norm_num, Or.inr ⟨79, by norm_num⟩⟩
  · exact ⟨6, 6203, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6247, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6247, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6221, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6247, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6199, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6257, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6257, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6241, by norm_num, Or.inr ⟨79, by norm_num⟩⟩
  · exact ⟨0, 6263, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6263, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6247, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6269, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6269, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6277, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6277, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6269, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6277, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6287, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6287, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6287, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨11, 6163, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6277, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6299, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6301, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6301, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6299, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6301, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 6199, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6311, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6311, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 6133, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6317, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6317, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6301, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6323, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6323, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6329, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6329, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6277, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6329, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6337, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6337, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6329, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6343, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6343, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6317, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6343, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 6241, by norm_num, Or.inr ⟨79, by norm_num⟩⟩
  · exact ⟨0, 6353, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6353, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6337, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6359, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6361, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6361, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6359, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6367, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6367, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6359, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 6287, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6379, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6379, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6353, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6379, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6367, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6397, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6397, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6397, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c33 : ∀ n : ℕ, 3202 ≤ n → n ≤ 3301 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨16, 6133, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 6317, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6397, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 6301, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 6323, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 6373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6397, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6421, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6421, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 6353, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6427, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6427, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 6389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6427, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6379, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨15, 6197, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6427, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6421, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 6353, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6389, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6427, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 6277, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨28, 5653, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 6311, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6469, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6469, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6421, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6481, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6481, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6481, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6469, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨28, 5683, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6469, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6481, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 6353, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 6241, by norm_num, Or.inr ⟨79, by norm_num⟩⟩
  · exact ⟨6, 6473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 6427, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 6337, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6469, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6529, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6529, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6529, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6481, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 6449, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6529, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 6361, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 6473, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6547, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6551, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6553, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6553, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6551, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6553, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6561, by norm_num, Or.inr ⟨81, by norm_num⟩⟩
  · exact ⟨0, 6563, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6563, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6561, by norm_num, Or.inr ⟨81, by norm_num⟩⟩
  · exact ⟨0, 6569, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6569, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6577, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6577, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6529, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6577, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6571, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 6553, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6577, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6599, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6599, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 6561, by norm_num, Or.inr ⟨81, by norm_num⟩⟩

lemma oma_c34 : ∀ n : ℕ, 3302 ≤ n → n ≤ 3401 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, 6599, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6607, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6607, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6599, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6607, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 6343, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6561, by norm_num, Or.inr ⟨81, by norm_num⟩⟩
  · exact ⟨0, 6619, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6619, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 6581, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6619, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6607, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6599, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6619, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6577, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 6563, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 6599, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 6373, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 6491, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 6561, by norm_num, Or.inr ⟨81, by norm_num⟩⟩
  · exact ⟨0, 6653, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6653, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6661, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6661, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6661, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 6397, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6659, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6673, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6673, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 6521, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6679, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6679, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6653, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6679, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 6577, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6689, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6689, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6679, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6701, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6661, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 6637, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6719, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6737, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6737, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 6469, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6737, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6691, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6737, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 6709, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 6599, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6737, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6703, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6761, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6763, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6763, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6761, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6763, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 6661, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6761, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6763, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 6397, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6779, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6781, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6781, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6779, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6781, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6791, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6791, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6781, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6803, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c35 : ∀ n : ℕ, 3402 ≤ n → n ≤ 3501 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, 6803, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 6427, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6803, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6791, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6803, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6761, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6763, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6791, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6827, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6829, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6829, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6781, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6841, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6841, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6833, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6841, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6829, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 6779, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6841, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 6673, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6841, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨17, 6561, by norm_num, Or.inr ⟨81, by norm_num⟩⟩
  · exact ⟨0, 6869, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6871, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6871, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6869, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6871, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6869, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6883, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6883, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6889, by norm_num, Or.inr ⟨83, by norm_num⟩⟩
  · exact ⟨1, 6889, by norm_num, Or.inr ⟨83, by norm_num⟩⟩
  · exact ⟨5, 6863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6889, by norm_num, Or.inr ⟨83, by norm_num⟩⟩
  · exact ⟨7, 6841, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6899, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6899, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6883, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6899, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6911, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6911, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 6733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6917, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6917, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨25, 6271, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6917, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 6883, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6907, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6917, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6911, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 6823, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 6863, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6917, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6883, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 6911, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 6871, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6889, by norm_num, Or.inr ⟨83, by norm_num⟩⟩
  · exact ⟨0, 6947, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6949, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6949, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6947, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6949, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 6577, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6959, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6961, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6961, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6959, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6971, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6971, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 6793, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6977, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6977, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6961, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6983, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6983, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 6983, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6991, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6991, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6983, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 6997, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 6997, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7001, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7001, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c36 : ∀ n : ℕ, 3502 ≤ n → n ≤ 3601 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨7, 6949, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7001, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 6997, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6991, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7013, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7013, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 6997, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6967, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 6763, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 6947, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7043, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7043, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7043, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 6997, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7043, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 7019, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 6883, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 6977, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 7043, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 7057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 6983, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7039, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨15, 6857, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7079, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 6991, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7103, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7103, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 6997, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7109, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 7027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨25, 6469, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7121, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7127, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7127, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 7027, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7127, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 6961, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 7103, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7127, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 6883, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7159, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7159, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7159, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 7057, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 7127, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7159, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 6991, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 7103, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7177, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7177, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 7151, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7177, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7129, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7187, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7187, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨28, 6379, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7193, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7193, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7177, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7193, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 7159, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨19, 6823, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c37 : ∀ n : ℕ, 3602 ≤ n → n ≤ 3701 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨3, 7193, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7207, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7207, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7211, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7213, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7213, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7211, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7219, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7219, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7211, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7225, by norm_num, Or.inr ⟨85, by norm_num⟩⟩
  · exact ⟨1, 7225, by norm_num, Or.inr ⟨85, by norm_num⟩⟩
  · exact ⟨0, 7229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7213, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7243, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7243, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7247, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7247, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 7069, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7253, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7253, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7253, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 7219, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7243, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7253, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7247, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7213, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 7229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7253, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7219, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 7247, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 7237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7225, by norm_num, Or.inr ⟨85, by norm_num⟩⟩
  · exact ⟨0, 7283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 7177, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 7219, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 7229, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨43, 5413, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7297, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7321, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7321, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 7283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7321, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7321, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 7237, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7351, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7351, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7351, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 7177, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7351, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7309, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 7211, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7369, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7369, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 7331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7369, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7321, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 7349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7369, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨25, 6733, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨11, 7253, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7331, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7369, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 7349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7393, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7393, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨9, 7307, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7393, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨13, 7219, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 7331, by norm_num, Or.inl (by norm_num)⟩

lemma oma_c38 : ∀ n : ℕ, 3702 ≤ n → n ≤ 3750 → ∃ k r : ℕ, 8 * n + 5 = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2) := by
  intro n h1 h2
  interval_cases n
  · exact ⟨3, 7393, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7351, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨12, 7253, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7411, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7411, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨11, 7283, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨8, 7349, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7369, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨15, 7187, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7411, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 7411, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨10, 7333, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, 7417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7393, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7451, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨22, 6949, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7411, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7457, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, 7459, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨7, 7417, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨6, 7433, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7481, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7481, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨16, 7213, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7487, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7489, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7489, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7487, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, 7489, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨4, 7477, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨0, 7499, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, 7499, by norm_num, Or.inl (by norm_num)⟩

theorem OMA.solution : OMA.R_oeis_a144590_R1_H1_R1.H1 := by
  intro D h1 h2 h3
  obtain ⟨n, rfl⟩ : ∃ n, D = 8 * n + 5 := ⟨D / 8, by omega⟩
  by_cases oma_c1_h : n ≤ 101
  · exact oma_c1 n (by omega) oma_c1_h
  by_cases oma_c2_h : n ≤ 201
  · exact oma_c2 n (by omega) oma_c2_h
  by_cases oma_c3_h : n ≤ 301
  · exact oma_c3 n (by omega) oma_c3_h
  by_cases oma_c4_h : n ≤ 401
  · exact oma_c4 n (by omega) oma_c4_h
  by_cases oma_c5_h : n ≤ 501
  · exact oma_c5 n (by omega) oma_c5_h
  by_cases oma_c6_h : n ≤ 601
  · exact oma_c6 n (by omega) oma_c6_h
  by_cases oma_c7_h : n ≤ 701
  · exact oma_c7 n (by omega) oma_c7_h
  by_cases oma_c8_h : n ≤ 801
  · exact oma_c8 n (by omega) oma_c8_h
  by_cases oma_c9_h : n ≤ 901
  · exact oma_c9 n (by omega) oma_c9_h
  by_cases oma_c10_h : n ≤ 1001
  · exact oma_c10 n (by omega) oma_c10_h
  by_cases oma_c11_h : n ≤ 1101
  · exact oma_c11 n (by omega) oma_c11_h
  by_cases oma_c12_h : n ≤ 1201
  · exact oma_c12 n (by omega) oma_c12_h
  by_cases oma_c13_h : n ≤ 1301
  · exact oma_c13 n (by omega) oma_c13_h
  by_cases oma_c14_h : n ≤ 1401
  · exact oma_c14 n (by omega) oma_c14_h
  by_cases oma_c15_h : n ≤ 1501
  · exact oma_c15 n (by omega) oma_c15_h
  by_cases oma_c16_h : n ≤ 1601
  · exact oma_c16 n (by omega) oma_c16_h
  by_cases oma_c17_h : n ≤ 1701
  · exact oma_c17 n (by omega) oma_c17_h
  by_cases oma_c18_h : n ≤ 1801
  · exact oma_c18 n (by omega) oma_c18_h
  by_cases oma_c19_h : n ≤ 1901
  · exact oma_c19 n (by omega) oma_c19_h
  by_cases oma_c20_h : n ≤ 2001
  · exact oma_c20 n (by omega) oma_c20_h
  by_cases oma_c21_h : n ≤ 2101
  · exact oma_c21 n (by omega) oma_c21_h
  by_cases oma_c22_h : n ≤ 2201
  · exact oma_c22 n (by omega) oma_c22_h
  by_cases oma_c23_h : n ≤ 2301
  · exact oma_c23 n (by omega) oma_c23_h
  by_cases oma_c24_h : n ≤ 2401
  · exact oma_c24 n (by omega) oma_c24_h
  by_cases oma_c25_h : n ≤ 2501
  · exact oma_c25 n (by omega) oma_c25_h
  by_cases oma_c26_h : n ≤ 2601
  · exact oma_c26 n (by omega) oma_c26_h
  by_cases oma_c27_h : n ≤ 2701
  · exact oma_c27 n (by omega) oma_c27_h
  by_cases oma_c28_h : n ≤ 2801
  · exact oma_c28 n (by omega) oma_c28_h
  by_cases oma_c29_h : n ≤ 2901
  · exact oma_c29 n (by omega) oma_c29_h
  by_cases oma_c30_h : n ≤ 3001
  · exact oma_c30 n (by omega) oma_c30_h
  by_cases oma_c31_h : n ≤ 3101
  · exact oma_c31 n (by omega) oma_c31_h
  by_cases oma_c32_h : n ≤ 3201
  · exact oma_c32 n (by omega) oma_c32_h
  by_cases oma_c33_h : n ≤ 3301
  · exact oma_c33 n (by omega) oma_c33_h
  by_cases oma_c34_h : n ≤ 3401
  · exact oma_c34 n (by omega) oma_c34_h
  by_cases oma_c35_h : n ≤ 3501
  · exact oma_c35 n (by omega) oma_c35_h
  by_cases oma_c36_h : n ≤ 3601
  · exact oma_c36 n (by omega) oma_c36_h
  by_cases oma_c37_h : n ≤ 3701
  · exact oma_c37 n (by omega) oma_c37_h
  exact oma_c38 n (by omega) (by omega)
